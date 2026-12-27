package leo.modules.output.LPoutput

import leo.Out
import leo.datastructures.{Clause, ClauseProxy, Literal}
import leo.modules.output.LPoutput.EncodeResult.{Encoded, NotEncodable}
import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.output.LPoutput.NewLpDatastructures.LpProofScript._
import leo.modules.output.LPoutput.NewModularEncoding.AssumeStep.encClauseVariableIntroduction
import leo.modules.output.LPoutput.NewModularEncoding.ProofTermUtil.proofName
import leo.modules.output.LPoutput.SimplificationEncoding.{simplificationNeedsArithmeticTactic, simplificationTactic}
import leo.modules.orderedUserSignature

object DefExpSimpEncoding {
  /** Ordinary exports verify expansion by conversion; GDV retains explicit equality rewriting.
    * Both paths preserve the separate optional simplification bridge.
    */
  def encode(child: ClauseProxy,
             parent: ClauseProxy,
             parentProof: LpTerm[Level.Obj],
             sig: LpSig,
             transparentDefinitions: Boolean = true,
             useTypedIntroduction: Boolean = false): EncodeResult = {
    val keysWithDefn = if (transparentDefinitions) List.empty else {
      val allSymbols = orderedUserSignature(Clause.symbols(parent.cl).distinct)(sig.orig)
      val keys = allSymbols.filter(key => sig.orig(key).hasNonSelfReferentialDefn).toList
      if (keys.length > 20) {
        Out.lp_debug_info(s"Skipping DefExp with more than 20 definitions (${keys.length})")
        return NotEncodable("Skipping DefExp with more than 20 definitions")
      }
      keys
    }

    val reducedTerm = child.furtherInfo.addInfoDefExp match {
      case Some(term) => term
      case None => return NotEncodable("DefExpand: missing expanded literal in the proof metadata")
    }
    val typeVars = TypeVariableContext.forClause(child.cl)
    val variableMap = ClauseEncoding.clauseVars2LP(child.cl.implicitlyBound)._2
    val encChild = ClauseEncoding.clause2LP(child.cl, variableMap, typeVars = typeVars)
    val encExpanded = ClauseEncoding.lit2Lp(reducedTerm, variableMap,
      replaceUnknownVars = true, typeVars = typeVars).term
    val needsSimplification = encExpanded != encChild.term
    // Conversion preserves type binders directly. The existing simplifier does
    // not generally reconstruct transformations inside explicitly quantified formulas.
    if (needsSimplification && (Literal.symbols(reducedTerm).contains(leo.modules.HOLSignature.TyForall.key) ||
        child.cl.symbols.contains(leo.modules.HOLSignature.TyForall.key)))
      return NotEncodable("DefExpand: simplification involving explicit type quantification pending")
    val instantiatedParent = SubstitutionEncoding.instantiateClauseProof(
      parent.cl, child.cl, variableMap, parentProof, typeContext = Some(typeVars))

    val (expansionSteps, expandedProof) = if (keysWithDefn.nonEmpty) {
      val encParent = nAry.disjunction(ClauseEncoding.lits2Lp(parent.cl.lits, variableMap,
        replaceUnknownVars = true, typeVars = typeVars).map(_.term))
      val name = Name("defExpStep")
      val assumption = Name("h")
      val rewrites: Seq[LpProofScript] = keysWithDefn.map { key =>
        Rewrite(None, LpTerm.Const[Level.Meta](SymRef.LP(nameDefn(key, sig))))
      }
      val unfold = Repeat(rewrites.reduceRight((first, second) => OrElse(first, second)))
      val body = Seq(unfold, Assume(Seq(assumption)), Refine(LpTerm.Obj(proofName(assumption))))
      (Seq(implication(name, encParent, encExpanded, body)),
        lpTermBuilder.app(proofName(name), Seq(instantiatedParent)))
    } else (Seq.empty[LpProofScript], instantiatedParent)

    val (simplificationSteps, resultProof) = if (needsSimplification) {
      val name = Name("SimpApp")
      val arithmetic = simplificationNeedsArithmeticTactic(Seq(reducedTerm), child.cl.lits)
      (Seq(implication(name, encExpanded, encChild.term, Seq(simplificationTactic(arithmetic)))),
        lpTermBuilder.app(proofName(name), Seq(expandedProof)))
    } else (Seq.empty[LpProofScript], expandedProof)

    Encoded(encClauseVariableIntroduction(encChild, useTypedIntroduction, sig) ++
      expansionSteps ++ simplificationSteps :+ Refine(LpTerm.Obj(resultProof)))
  }

  private def implication(name: Name,
                          before: LpTerm[Level.Obj],
                          after: LpTerm[Level.Obj],
                          body: Seq[LpProofScript]): Have =
    Have(name, LpType.Prf(LogicConst.Imp(before, after)), body.map(Left(_)))
}
