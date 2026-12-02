package leo.modules.output.LPoutput

import leo.datastructures.{Literal, Signature}
import leo.modules.HOLSignature.{HOLDifference, HOLGreater, HOLGreaterEq, HOLLessEq}
import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.output.LPoutput.OldLpDatastructures.lpDatastructures._

/**
  * Representations of the simplification rules
  *
  * @author Melanie Taprogge
  */

//todo: encode proofs properly

object SimplificationEncoding {

  private val arithmeticSimpRuleHeads: Set[Signature.Key] = Set(
    HOLDifference.key,
    HOLLessEq.key,
    HOLGreater.key,
    HOLGreaterEq.key
  )

  private def literalContainsArithmeticSimpHead(lit: Literal): Boolean =
    lit.left.symbols.distinct.exists(arithmeticSimpRuleHeads) ||
      lit.right.symbols.distinct.exists(arithmeticSimpRuleHeads)

  def simplificationNeedsArithmeticTactic(before: Seq[Literal], after: Seq[Literal]): Boolean =
    (before.iterator ++ after.iterator).exists(literalContainsArithmeticSimpHead)

  val allSimpRulesTermName = lpConstantTerm("applyAllSimplifications")
  val allSimpRulesWithArithmeticTermName = lpConstantTerm("applyAllSimplificationsWithArithmatic")
  val allSimpRulesOnceTermName = lpConstantTerm("applyAllSimplificationsOnce")
  val allSimpRulesWithArithmeticOnceTermName = lpConstantTerm("applyAllSimplificationsWithArithmaticOnce")
  val etaExpTermName = lpConstantTerm("eta_exp")

//  val allSimpRuleApplicationStep = lpEval(allSimpRulesTermName)
//  val allSimpWithArithmeticRuleApplicationStep = lpEval(allSimpRulesWithArithmeticTermName)

  val allSimpRuleOnceApplicationStep = lpEval(allSimpRulesOnceTermName)
  val allSimpWithArithmeticOnceRuleApplicationStep = lpEval(allSimpRulesWithArithmeticOnceTermName)

  // tactic involving simplification and eta expansion

  val rwEtaTac = lpRewrite(None,etaExpTermName,true)

  private val closeSimpGoalTac = {
    val hypothesis = lpUntypedVar(lpConstantTerm("openSimpGoal"))
    lpRefine(lpLambdaTerm(Seq(hypothesis), hypothesis))
  }

  // Try identity closure only after simplification and eta expansion. On a
  // quantified goal, an earlier lambda refinement can leave typing constraints
  // instead of failing, preventing orelse from reaching the eta alternative.
  // Keep closure inside repeat so it cannot act on an enclosing proof goal
  // after another alternative has already finished the local implication.
  def constructSimpTac(tacticName: lpEval) =
    lpRepeat(lpOrElse(tacticName,
      lpOrElse(lpTacSimplify(true), lpOrElse(rwEtaTac, closeSimpGoalTac))))

  val allSimpRuleTactic = constructSimpTac(allSimpRuleOnceApplicationStep)
  val allSimpRuleWithArithmaticTactic = constructSimpTac(allSimpWithArithmeticOnceRuleApplicationStep)
  
  
  /** New-AST form of constructSimpTac, with the same fallback and closure order. */
  def simplificationTactic(useArithmeticTactic: Boolean): LpProofScript = {
    import LpProofScript._
    val tacticName = if (useArithmeticTactic) allSimpRulesWithArithmeticOnceTermName.name
      else allSimpRulesOnceTermName.name
    val tactic = LpTerm.Const[Level.Meta](SymRef.LP(QName.local(tacticName)))
    val eta = LpTerm.Const[Level.Meta](SymRef.LP(QName.local(etaExpTermName.name)))
    val hypothesis = Name("openSimpGoal")
    val identity = LpTerm.Lam[Level.Obj]((hypothesis, None), LpTerm.Var[Level.Obj](hypothesis, None))
    Repeat(OrElse(Eval(tactic), OrElse(Simplify(onlyBeta = true),
      OrElse(Rewrite(None, eta, Side.Left), Refine(LpTerm.Obj(identity))))))
  }

  // Idempotence and Contradiction for ∧ and ∨

  // 6
  /** Rule (x : τ T): π ((x ∨ x) = x) */
  case object lpSimp_or_idem extends lpNameRef {
   override def name: lpConstantTerm = lpConstantTerm("∨_idem")
  }

  // Disjunction/Conjunction with ⊤ / ⊥

  // 14
  /** Rule (x : τ T): π ((x ∨ ⊥) = x) */
  case object lpSimp_orBot extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("∨⊥")
  }

  /** Rule (x : τ T): π ((⊥ ∨ x) = x) */
  case object lpSimp_botOr extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("⊥∨")
  }

  // Negation of ⊤ and ⊥

  // 18
  /** Rule π (¬ ⊤ = ⊥) */
  case object lpSimp_negTop extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("¬⊤")
  }

  //Equalities

  // 20
  /** Rule (T : Set) (x : τ T): (π ((x = x) = ⊤)) */
  case object lpSimp_eq_idem extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("=_refl")
    def instanciate(ty: lpOlType, term: Option[lpOlTerm]): lpFunctionApp = {
      val args = if (term.isDefined) Seq(ty, term.get) else Seq(ty)
      lpFunctionApp(name, args)
    }
  }

  // 21
  /** Rule (T : Set) (x : τ T): π (¬ (x = x) = ⊥) */
  case object lpSimp_negEq_idem extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("¬=_irrefl")

    def instanciate(ty: lpOlType, term: Option[lpOlTerm]):lpFunctionApp ={
      val args = if (term.isDefined) Seq(ty, term.get) else Seq(ty)
      lpFunctionApp(name, args)}
  }

  // 22
  /** Rule (x : τ o): π ((x = ⊤) = x) */
  case object lpSimp_eqTop extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("=⊤")
    def origLit(x0: lpOlTerm): (lpOlTerm, lpOlTerm, lpOlTerm) = (lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype.lift2Poly, x0, lpOlTop), x0, lpOlTop)
  }

  // 23
  /** Rule (x : τ o): π ((⊤ = x) = x) */
  case object lpSimp_topEq extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("⊤=")
  }

  // 24
  /** Rule (x : τ o): π (¬(x = ⊤) = ¬ x) */
  case object lpSimp_negEqTop extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("¬=⊤")

    def origLit(x0: lpOlTerm): (lpOlTerm, lpOlTerm, lpOlTerm) = (lpOlUnaryConnectiveTerm(lpNot, lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype.lift2Poly, x0, lpOlTop)), x0, lpOlTop)

  }

  // 26
  /** Rule (x : τ o): π ((x = ⊥) = ¬ x) */
  case object lpSimp_eqBot extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("=⊥")
    
  }

  // 27
  /** Rule (x : τ o): π ((⊥ = x) = ¬ x) */
  case object lpSimp_botEq extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("⊥=")
    
  }

  // 28
  /** Rule (x : τ o): π (¬ (x = ⊥) = x) */
  case object lpSimp_negEqBot extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("¬=⊥")
    
  }

  //Equalities with negations

  // 30
  /** Rule (x : τ o): π ((¬ x = ⊤) = ¬ x) */
  case object lpSimp_notEqTop extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("neg=⊤")

    def origLit(x0: lpOlTerm): (lpOlTerm, lpOlTerm, lpOlTerm) = (lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype.lift2Poly, lpOlUnaryConnectiveTerm(lpNot, x0), lpOlTop), lpOlUnaryConnectiveTerm(lpNot, x0), lpOlTop)

  }

  // 32
  /** Rule (x : τ o): π (¬(¬ x = ⊤) = x) */
  case object lpSimp_negNotEqTop extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("¬neg=⊤")

    def origLit(x0: lpOlTerm): (lpOlTerm, lpOlTerm, lpOlTerm) = (lpOlUnaryConnectiveTerm(lpNot, lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype.lift2Poly, lpOlUnaryConnectiveTerm(lpNot, x0), lpOlTop)), lpOlUnaryConnectiveTerm(lpNot, x0), lpOlTop)
  }

  // 36
  /** Rule (x : τ o):π (¬(¬ x = ⊥) = ¬ x) */
  case object lpSimp_negNotEqBot extends lpNameRef {
    // π (¬(¬ x = ⊥) = ¬ x)
    override def name: lpConstantTerm = lpConstantTerm("¬neg=⊥")
    
  }

  // Simplifications reflecting Classical Principles

  // 52
  case object lpSimp_dne extends lpNameRef {
    // x: (π (x = (¬ ¬ x)))
    override def name: lpConstantTerm = lpConstantTerm("¬¬ₑ_eq")
    
    def instanciate(a: lpOlTerm): lpFunctionApp = {
      lpFunctionApp(name, Seq(a))
    }
  }
}
