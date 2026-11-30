package leo.modules.output.LPoutput

import leo.datastructures.{AddInfoPara, Clause, ClauseProxy, Literal, Position, Subst, Term}
import leo.modules.HOLSignature.{Exists, Forall, TyForall}
import leo.modules.output.LPoutput.EncodeResult.{Encoded, NotEncodable}
import leo.modules.output.LPoutput.LpLibs.ND.Inst._
import leo.modules.output.LPoutput.LpTacticUtil.PatternBuilder
import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.output.LPoutput.NewLpDatastructures.LpProofScript.{Assume, Comment, Have, Refine, Rewrite, RewritePattern, Side}
import leo.modules.output.LPoutput.NewLpDatastructures.LpTerm.Obj
import leo.modules.output.LPoutput.NewModularEncoding.AssumeStep.encClauseVariableIntroduction
import leo.modules.output.LPoutput.NewModularEncoding.{EqualityProofSteps, ProofTermUtil}

object ParamodulationEncoding {
  private final case class Context(info: AddInfoPara,
                                    encChild: lpClauseInst,
                                    withLits: Seq[lpLiteralInst],
                                    intoLits: Seq[lpLiteralInst],
                                    withProof: LpTerm[Level.Obj],
                                    intoProof: LpTerm[Level.Obj],
                                    childIntoIndex: Int,
                                    targetPattern: RewritePattern) {
    def withLiteral: lpLiteralInst = withLits(info.withIndex)
    def intoLiteral: lpLiteralInst = intoLits(info.intoIndex)
    def constraint: lpLiteralInst = encChild.lits.last
    def positiveConstraint: LpTerm[Level.Obj] = constraint.unsignedTerm.get
    def childTerms: Seq[LpTerm[Level.Obj]] = encChild.lits.map(_.term)
  }

  /** Keep the prepared rewrite premise together with its proof reference.
    * targetLits follows the target's representation during preparation;
    * rewriteScripts collects the commands later placed under the equality
    * assumption (and, for a longer with-clause, the selected-literal assumption).
    */
  private final class ParamodulationSteps(context: Context) {
    var withLits: Seq[lpLiteralInst] = context.withLits
    var withProof: LpTerm[Level.Obj] = context.withProof
    var scripts: Vector[LpProofScript] = Vector.empty
    var targetLits: Seq[lpLiteralInst] = context.encChild.lits
    var rewriteScripts: Vector[LpProofScript] = Vector.empty
    def otherWithTerms: Seq[LpTerm[Level.Obj]] =
      withLits.patch(context.info.withIndex, Nil, 1).map(_.term)
  }

  /**
    * encodeParamod — Outline of the generated proof
    *
    * Notation:
    *   - withClause / withLit: premise and selected literal used for rewriting.
    *   - intoClause / intoLit: premise and selected literal that is rewritten.
    *   - UF: the positive equality u = v underlying the new unification
    *     constraint; the child contains ¬UF.
    *
    * Steps:
    * 0) Introduce the child's type and term parameters. Translate premise-only
    *    types at ι consistently in local expressions and parent applications.
    *
    * 1) Ensure the rewrite literal is equational. If withLit is a positive
    *    proposition P, prove a separate premise with P replaced by P = ⊤.
    *
    * 2) Construct the two branches of the classical split on UF:
    *    A) UF holds: assume its proof as uniConsEq.
    *       - For a unary withClause, use its instantiated proof directly.
    *       - For a longer withClause, split on its selected literal:
    *         A1) withLit holds: assume withLit and perform (i)–(iii).
    *         A2) The remaining disjunction holds: introduce it directly into
    *             the child's prefix; no rewriting is necessary in this case.
    *       Both the unary case and A1 use the same rewrite sequence:
    *         (i) Restore the target literal's equational form when required,
    *             and flip its sides if its orientation differs from the parent.
    *        (ii) Work backwards from the child: rewrite the selected subterm
    *             first using withLit and then using the equality UF.
    *       (iii) Close using the instantiated intoClause proof and disjunction
    *             introduction, retaining the other with-literals and ¬UF.
    *    B) UF does not hold: assume ¬UF and introduce that negative
    *       constraint directly into the child clause.
    *
    * 3) Apply disjunction elimination to excluded middle on UF, using the
    *    named branch proofs ParaEqual and ParaUnequal.
    *
    * Notes:
    *   - Actual initial type substitution remains guarded in initContext.
    *   - Rewriting below binders is deferred. Reject such positions before
    *     calling the shared PatternBuilder; whole-binder replacement is allowed.
    */
  def encodeParamod(child: ClauseProxy,
                    parents: Seq[ClauseProxy],
                    parentProofs: Seq[LpTerm[Level.Obj]],
                    sig: LpSig,
                    useTypedIntroduction: Boolean = false): EncodeResult = {
    initContext(child, parents, parentProofs) match {
      case Left(reason) => NotEncodable(reason)
      case Right(context) =>
        val steps = new ParamodulationSteps(context)
        encodeWithLiteralPreparation(context, steps)
        // Construct the shared rewrite sequence before inserting it beneath
        // the branch assumptions. These are proof commands, not executed rewrites.
        encodeTargetPreparation(context, steps)
        val rewriteProof = if (steps.withLits.length == 1) steps.withProof else proofName("withLit")
        encodeRewriteWithPremise(context, steps, rewriteProof)
        encodeRewriteWithConstraint(context, steps)
        encodeBranchConclusion(context, steps)
        val equalityBody = if (steps.withLits.length == 1) steps.rewriteScripts
          else encodeWithClauseSplit(context, steps)
        encodeEqualityBranch(context, steps, equalityBody)
        encodeInequalityBranch(context, steps)
        val finish = eliminateDisjunction(excludedMiddle(context.positiveConstraint),
          proofName("ParaEqual"), proofName("ParaUnequal"))
        Encoded(encClauseVariableIntroduction(context.encChild, useTypedIntroduction, sig) ++
          steps.scripts :+ Refine(Obj(finish)))
    }
  }

  private def initContext(child: ClauseProxy,
                           parents: Seq[ClauseProxy],
                           parentProofs: Seq[LpTerm[Level.Obj]]): Either[String, Context] = {
    if (parents.length != 2 || parentProofs.length != 2)
      return Left("PARA: expected two ordered proof parents")
    val info = child.furtherInfo.para match {
      case Some(recorded) => recorded
      case None => return Left("PARA: reconstruction metadata not recorded")
    }
    val withParent = parents.head.cl
    val intoParent = parents(1).cl
    // Preserve the producer's orientation flags during this pure renaming.
    // shiftPast uses ordinary substitution, which deliberately drops them.
    val shiftedInto = Clause(intoParent.lits.map(_.applyRenamingSubstitution(
      Subst.shift(Clause.maxImplicitlyBound(withParent)), Subst.shift(Clause.maxTypeVar(withParent)))))
    // Literal equality ignores side orientation, but positions and rewrite
    // directions depend on it. Keep the existing renaming-only replay guard.
    def sameLiterals(left: Seq[Literal], right: Seq[Literal]): Boolean =
      left.length == right.length && left.zip(right).forall { case (l, r) =>
        l.left == r.left && l.right == r.right && l.polarity == r.polarity &&
          l.equational == r.equational && l.oriented == r.oriented
      }
    if (info.typeSubstNeeded || !sameLiterals(withParent.lits, info.withClause.lits) ||
      !sameLiterals(shiftedInto.lits, info.intoClause.lits))
      return Left("PARA: Premise instantiation beyond variable renaming not encoded")
    if (!withParent.lits.isDefinedAt(info.withIndex))
      return Left(s"withLit index ${info.withIndex} out of range (${withParent.lits.length - 1})")
    if (!shiftedInto.lits.isDefinedAt(info.intoIndex))
      return Left(s"intoLit index ${info.intoIndex} out of range (${shiftedInto.lits.length - 1})")
    val childIntoIndex = withParent.lits.length - 1 + info.intoIndex
    if (!child.cl.lits.isDefinedAt(childIntoIndex))
      return Left(s"intoLit in child index $childIntoIndex out of range (${child.cl.lits.length - 1})")

    val typeVars = TypeVariableContext.forClause(child.cl)
    val sharedVars = ClauseEncoding.clauseVars2LP(child.cl.implicitlyBound)._2
    val encChild = ClauseEncoding.clause2LP(child.cl, sharedVars, typeVars = typeVars)
    if (encChild.lits.isEmpty || encChild.lits.last.polarity || encChild.lits.last.unsignedTerm.isEmpty)
      return Left("PARA: final unification literal should be negated")
    val withLits = ClauseEncoding.lits2Lp(withParent.lits, sharedVars,
      replaceUnknownVars = true, typeVars = typeVars)
    val intoLits = ClauseEncoding.lits2Lp(shiftedInto.lits, sharedVars,
      replaceUnknownVars = true, typeVars = typeVars)
    val intoLiteral = shiftedInto.lits(info.intoIndex)
    val selectedSide = Literal.selectSide(intoLiteral, info.intoSide)
    for {
      _ <- validatePositionBoundary(selectedSide, info.intoPosition)
      position <- PatternBuilder.leoPosition2LpPattern(selectedSide, info.intoPosition, typeVars = typeVars)
    } yield {
      // Native indices refer to the parent term structure. The surrounding
      // literal in the child is made equational/flipped below when necessary.
      val inside_pattern = if (intoLiteral.equational) {
        val equalityType = TypeEncoding.type2LP(intoLiteral.left.ty, typeVars)
        if (info.intoSide == Literal.leftSide)
          LogicConst.Eq(equalityType, position.pattern, LpTerm.Wildcard[Level.Obj]())
        else LogicConst.Eq(equalityType, LpTerm.Wildcard[Level.Obj](), position.pattern)
      } else position.pattern
      val signed = if (intoLiteral.polarity) inside_pattern else LogicConst.Not(inside_pattern)
      val target = PatternBuilder.generateClausePattern(childIntoIndex, encChild.lits.length, signed)
      // Renaming preserves declaration order. Applying the original into proof
      // with the shifted clause's parameter description supplies exactly those
      // renamed arguments; no second shift is applied during proof application.
      val withProof = SubstitutionEncoding.instantiateClauseProof(withParent, child.cl,
        sharedVars, parentProofs.head, typeContext = Some(typeVars))
      val intoProof = SubstitutionEncoding.instantiateClauseProof(shiftedInto, child.cl,
        sharedVars, parentProofs(1), typeContext = Some(typeVars))
      Context(info, encChild, withLits, intoLits, withProof, intoProof, childIntoIndex, target)
    }
  }

  /** Keep binder rewriting outside the current polymorphism work. The pattern
    * builder can descend below object binders, but replay also needs consistent
    * eta forms in its goals and rewrite equalities. That extension is deferred.
    */
  private def validatePositionBoundary(term: Term, position: Position): Either[String, Unit] = {
    import leo.datastructures.Term._
    if (position == Position.root) Right(())
    else term match {
      case _ :::> _ | TypeLambda(_) | Forall(_) | Exists(_) | TyForall(_) =>
        Left("Rewriting under binders not possible")
      case head ∙ args =>
        if (position.posHead == 0) validatePositionBoundary(head, position.tail)
        else args.lift(position.posHead - 1) match {
          case Some(Left(argument)) => validatePositionBoundary(argument, position.tail)
          case _ => Left("PARA: invalid or unsupported rewrite position")
        }
      case _ => Left("PARA: invalid or unsupported rewrite position")
    }
  }

  private def encodeWithLiteralPreparation(context: Context, steps: ParamodulationSteps): Unit = {
    if (!context.withLiteral.eq) {
      val prepared = lpLiteralInst.equationalForm(context.withLiteral, desiredPolarity = true)
        .fold(reason => throw new IllegalArgumentException(reason), identity).literal
      val target = context.withLits.updated(context.info.withIndex, prepared)
      val proof = transformLiteral("ParaWithLiteral", target, context.withLits, context.info.withIndex) :+
        Refine(Obj(context.withProof))
      steps.scripts :+= have("equationalWithClause", LpType.Prf(nAry.disjunction(target.map(_.term))), proof)
      steps.withLits = target
      steps.withProof = proofName("equationalWithClause")
    }
  }

  private def encodeEqualityBranch(context: Context,
                                    steps: ParamodulationSteps,
                                    rewriteBody: Seq[LpProofScript]): Unit = {
    val body = Vector[LpProofScript](Assume(Seq(Name("uniConsEq")))) ++ rewriteBody
    steps.scripts :+= have("ParaEqual", LpType.Arrow(LpType.Prf(context.positiveConstraint),
      LpType.Prf(context.encChild.term)), body)
  }

  /** With a longer rewrite premise, only the selected literal requires the
    * simulated rewrite. The remaining disjuncts already occur in the child.
    */
  private def encodeWithClauseSplit(context: Context, steps: ParamodulationSteps): Vector[LpProofScript] = {
    val literal = steps.withLits(context.info.withIndex)
    val selected = Vector[LpProofScript](Assume(Seq(Name("withLit")))) ++
      steps.rewriteScripts
    val otherProof = introduceDisjunction(Seq.empty, steps.otherWithTerms,
      context.childTerms.drop(steps.otherWithTerms.length), proofName("otherLitsWithClause"))
    val other = Vector[LpProofScript](Assume(Seq(Name("otherLitsWithClause"))), Refine(Obj(otherProof)))
    Vector(
      have("ParaSelectedLiteral", LpType.Arrow(LpType.Prf(literal.term), LpType.Prf(context.encChild.term)), selected),
      have("ParaOtherLiterals", LpType.Arrow(LpType.Prf(nAry.disjunction(steps.otherWithTerms)),
        LpType.Prf(context.encChild.term)), other),
      Refine(Obj(eliminateClauseLiteral(context.info.withIndex, steps.withLits.map(_.term), steps.withProof,
        proofName("ParaSelectedLiteral"), proofName("ParaOtherLiterals"))))
    )
  } // todo: revise with nary ND rules for disjunction?

  /** Restore only the target's literal representation. The following two
    * rewrite helpers then undo the actual paramodulation replacement.
    */
  private def encodeTargetPreparation(context: Context, steps: ParamodulationSteps): Unit = {
    val index = context.childIntoIndex
    if (context.intoLiteral.eq && !steps.targetLits(index).eq) {
      val prepared = lpLiteralInst.equationalForm(steps.targetLits(index), steps.targetLits(index).polarity)
        .fold(reason => throw new IllegalArgumentException(reason), identity).literal
      val target = steps.targetLits.updated(index, prepared)
      steps.rewriteScripts ++= transformLiteral("ParaTargetEquation", steps.targetLits, target, index)
      steps.targetLits = target
    }
    if (context.intoLiteral.eq) {
      val source = lpLiteralInst.equationalForm(context.intoLiteral, context.intoLiteral.polarity).toOption.get
      val target = lpLiteralInst.equationalForm(steps.targetLits(index), steps.targetLits(index).polarity).toOption.get
      val flip = if (context.info.intoSide == Literal.leftSide) source.rhs != target.rhs else source.lhs != target.lhs
      if (flip) {
        val flipped = steps.targetLits.updated(index, steps.targetLits(index).flipIfEq)
        steps.rewriteScripts ++= transformLiteral("ParaTargetOrientation", steps.targetLits, flipped, index)
        steps.targetLits = flipped
      }
    }
  }

  private def encodeRewriteWithPremise(context: Context,
                                       steps: ParamodulationSteps,
                                       rewriteProof: LpTerm[Level.Obj]): Unit = {
    steps.rewriteScripts ++= Vector(
      Comment("Rewrite parent with with-literal"),
      Rewrite(Some(context.targetPattern), Obj(rewriteProof),
        if (context.info.withSide == Literal.leftSide) Side.Left else Side.Right)
    )
  }

  private def encodeRewriteWithConstraint(context: Context, steps: ParamodulationSteps): Unit = {
    val withLiteral = lpLiteralInst.equationalForm(steps.withLits(context.info.withIndex), true).toOption.get
    val rewriteTarget = if (context.info.withSide == Literal.leftSide) withLiteral.lhs else withLiteral.rhs
    val constraintLeft = context.positiveConstraint match {
      case LogicConst.Eq(_, lhs, _) => lhs
      case other => other
    }
    steps.rewriteScripts ++= Vector(
      Comment("Rewrite parent with unification constraint"),
      Rewrite(Some(context.targetPattern), Obj(proofName("uniConsEq")),
        if (rewriteTarget != constraintLeft) Side.Left else Side.Right)
    )
  }

  private def encodeBranchConclusion(context: Context, steps: ParamodulationSteps): Unit = {
    val intoWithConstraint = introduceDisjunction(Seq.empty, context.intoLits.map(_.term),
      Seq(context.constraint.term), context.intoProof)
    val result = if (steps.withLits.length == 1) intoWithConstraint
      else introduceDisjunction(steps.otherWithTerms,
        context.intoLits.map(_.term) :+ context.constraint.term, Seq.empty, intoWithConstraint)
    steps.rewriteScripts :+= Refine(Obj(result))
  }

  private def encodeInequalityBranch(context: Context, steps: ParamodulationSteps): Unit = {
    val assumed = proofName("uniLitInEq")
    val result = if (context.encChild.lits.length > 2)
      introduceDisjunction(context.childTerms.init, Seq(context.constraint.term), Seq.empty, assumed)
    else introduceRightDisjunct(assumed)
    steps.scripts :+= have("ParaUnequal", LpType.Arrow(LpType.Prf(context.constraint.term),
      LpType.Prf(context.encChild.term)), Seq(Assume(Seq(Name("uniLitInEq"))), Refine(Obj(result))))
  }

  private def transformLiteral(name: String,
                               target: Seq[lpLiteralInst],
                               intermediate: Seq[lpLiteralInst],
                               index: Int): Vector[LpProofScript] =
    EqualityProofSteps.transformLiteralWithTactic(Name(name), target(index), intermediate(index),
      target.updated(index, intermediate(index)), index).toVector

  private def have(name: String, ty: LpType, scripts: Seq[LpProofScript]): Have =
    Have(Name(name), ty, scripts.map(Left(_)))

  private def proofName(name: String): LpTerm[Level.Obj] = ProofTermUtil.proofName(Name(name))
}
