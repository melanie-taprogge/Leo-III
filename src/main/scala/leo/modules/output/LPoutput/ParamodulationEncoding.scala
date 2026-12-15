package leo.modules.output.LPoutput

import leo.datastructures.{AddInfoPara, Clause, ClauseProxy, Literal, LiteralInfo, Position, Subst, Term}
import leo.modules.HOLSignature.{Exists, Forall, TyForall}
import leo.modules.output.LPoutput.EncodeResult.{Encoded, NotEncodable}
import leo.modules.output.LPoutput.ImplicitTransformationUtil.{LiteralInfo2LiteralTransforamtion, verifySubstitutionLiteralNormalisazion}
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
                                    targetPattern: RewritePattern,
                                    equationalConstraint: lpLiteralInst,
                                    constraintDirection: Side) {
    def withLiteral: lpLiteralInst = withLits(info.withIndex)
    def intoLiteral: lpLiteralInst = intoLits(info.intoIndex)
    def constraint: lpLiteralInst = encChild.lits.last
    def positiveConstraint: LpTerm[Level.Obj] = equationalConstraint.unsignedTerm.get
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
    var intoProof: LpTerm[Level.Obj] = context.intoProof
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
    *     constraint; the child contains ¬UF, possibly Boolean-normalized.
    *
    * Steps:
    * 0) Introduce the child's type and term parameters. Instantiate the original
    *    parents with the recorded initial type substitution, renaming the into
    *    parent's parameters first. Only remaining free type parameters absent
    *    from the child receive ι, consistently in expressions and applications.
    *    Prove the prepared premises using their recorded literal traces.
    *
    * 1) Ensure the rewrite literal is equational. If withLit is a positive
    *    proposition P, prove a separate premise with P replaced by P = ⊤.
    *
    * 2) Reconstruct UF from the recorded operands if the child constraint is
    *    non-equational. Prepare the alignment from that child literal to ¬UF.
    *    Construct the two branches of the classical split on the equality UF:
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
    *    B) UF does not hold: assume ¬UF, restore its equational representation
    *       in the child goal when needed, and close by disjunction introduction.
    *       For example, the child may contain ¬P or P instead of ¬(P = ⊤)
    *       or ¬(P = ⊥), respectively.
    *
    * 3) Apply disjunction elimination to excluded middle on UF, using the
    *    named branch proofs ParaEqual and ParaUnequal.
    *
    * Notes:
    *   - The exceptional post-inference type-substitution branch remains unsupported.
    *   - Rewriting below binders is deferred. Reject such positions before
    *     calling the shared PatternBuilder; whole-binder replacement is allowed.
    */
  def encodeParamod(child: ClauseProxy,
                    parents: Seq[ClauseProxy],
                    parentProofs: Seq[LpTerm[Level.Obj]],
                    sig: LpSig,
                    useTypedIntroduction: Boolean = false): EncodeResult = {
    initContext(child, parents, parentProofs, sig) match {
      case Left(reason) => NotEncodable(reason)
      case Right(context) =>
        val steps = new ParamodulationSteps(context)
        if (context.info.origTypeSubst != Subst.id) {
          encodeParentPreparation("ParaWithTypeInstantiation", context.withLits,
            context.info.withLiteralInfo, steps.withProof).foreach { withStep =>
            steps.scripts :+= withStep
            steps.withProof = proofName(withStep.name.value)
          }
          encodeParentPreparation("ParaIntoTypeInstantiation", context.intoLits,
            context.info.intoLiteralInfo, steps.intoProof).foreach { intoStep =>
            steps.scripts :+= intoStep
            steps.intoProof = proofName(intoStep.name.value)
          }
        }
        encodeWithLiteralPreparation(context, steps)
        val constraintPreparation = encodeConstraintPreparation(context)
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
        encodeInequalityBranch(context, steps, constraintPreparation)
        val finish = eliminateDisjunction(excludedMiddle(context.positiveConstraint),
          proofName("ParaEqual"), proofName("ParaUnequal"))
        Encoded(encClauseVariableIntroduction(context.encChild, useTypedIntroduction, sig) ++
          steps.scripts :+ Refine(Obj(finish)))
    }
  }

  private def initContext(child: ClauseProxy,
                           parents: Seq[ClauseProxy],
                           parentProofs: Seq[LpTerm[Level.Obj]],
                           sig: LpSig): Either[String, Context] = {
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
    // The producer's late substitution branch is exceptional and remains
    // unsupported. The ordinary initial substitution is reconstructed below.
    if (info.typeSubstNeeded)
      return Left("PARA: post-inference type substitution not encoded")
    val validation = for {
      _ <- validatePreparedParent(withParent, info.withClause, info.withLiteralInfo,
        info.origTypeSubst, "with")
      _ <- validatePreparedParent(shiftedInto, info.intoClause, info.intoLiteralInfo,
        info.origTypeSubst, "into")
    } yield ()
    validation match {
      case Left(reason) => return Left(reason)
      case Right(_) => ()
    }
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
    if (encChild.lits.isEmpty)
      return Left("PARA: final unification literal not recorded")
    val withLits = ClauseEncoding.lits2Lp(info.withClause.lits, sharedVars,
      replaceUnknownVars = true, typeVars = typeVars)
    val intoLits = ClauseEncoding.lits2Lp(info.intoClause.lits, sharedVars,
      replaceUnknownVars = true, typeVars = typeVars)
    val intoLiteral = info.intoClause.lits(info.intoIndex)
    val selectedSide = Literal.selectSide(intoLiteral, info.intoSide)
    for {
      _ <- validatePositionBoundary(selectedSide, info.intoPosition)
      constraint <- reconstructConstraint(info, child.cl.lits.last, encChild.lits.last,
        sharedVars, typeVars, sig)
      (equationalConstraint, constraintDirection) = constraint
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
      // Apply the raw substitution to SOURCE parameter types. In particular,
      // shiftedInto describes the renamed original declaration, not the already
      // specialized info.intoClause. This preserves declaration order and avoids
      // applying either the producer's shift or its type substitution twice.
      val withProof = SubstitutionEncoding.instantiateClauseProof(withParent, child.cl,
        sharedVars, parentProofs.head, typeSubst = info.origTypeSubst, typeContext = Some(typeVars))
      val intoProof = SubstitutionEncoding.instantiateClauseProof(shiftedInto, child.cl,
        sharedVars, parentProofs(1), typeSubst = info.origTypeSubst, typeContext = Some(typeVars))
      Context(info, encChild, withLits, intoLits, withProof, intoProof, childIntoIndex, target,
        equationalConstraint, constraintDirection)
    }
  }

  /** Keep an equality for the case split and rewriting, even when Leo has
    * represented its negative literal as a proposition. The selected with-side
    * and intoSubterm already use the prepared parents' shared, specialized scope;
    * no new metadata or second substitution is needed to recover the operands.
    */
  private def reconstructConstraint(info: AddInfoPara,
                                      recorded: Literal,
                                      encoded: lpLiteralInst,
                                      sharedVars: Map[Int, String],
                                      typeVars: TypeVariableContext,
                                      sig: LpSig): Either[String, (lpLiteralInst, Side)] = {
    val source = Literal.selectSide(info.withClause.lits(info.withIndex), info.withSide).etaExpand
    val target = info.intoSubterm.etaExpand
    if (source.ty != target.ty)
      return Left("PARA: recorded unification operands have different types")
    if (encoded.eq) {
      // Compare native terms before LP translation can assign different binder names.
      if (encoded.polarity) Left("PARA: equational unification literal should be negated")
      else if (recorded.left == source && recorded.right == target) Right((encoded, Side.Right))
      else if (recorded.left == target && recorded.right == source) Right((encoded, Side.Left))
      else Left("PARA: unification constraint does not match the recorded operands")
    } else {
      // Repeat the producer's literal construction only to validate the recorded
      // child. Encoding that result would lose the equality again at top/bottom.
      val expected = Literal.mkNegOrdered(source, target)(sig.orig)._1
      if (expected.left != recorded.left || expected.right != recorded.right ||
        expected.polarity != recorded.polarity || expected.equational != recorded.equational)
        Left("PARA: normalized unification constraint does not match the recorded operands")
      else Right((lpLiteralInst.equality(TypeEncoding.type2LP(source.ty, typeVars),
        TermEncoding.term2LP(source, sharedVars, replaceUnknownVars = true, typeVars = typeVars),
        TermEncoding.term2LP(target, sharedVars, replaceUnknownVars = true, typeVars = typeVars),
        polarity = false), Side.Right))
    }
  }

  /** Prepare the negative branch's goal alignment separately from its logical
    * construction. The branch assumes ¬UF; only the final literal's representation
    * changes, so the existing disjunction introduction can then use that proof.
    */
  private def encodeConstraintPreparation(context: Context): Vector[LpProofScript] = {
    if (context.constraint == context.equationalConstraint) Vector.empty
    else {
      val index = context.encChild.lits.length - 1
      transformLiteral("ParaConstraintNormalization", context.encChild.lits,
        context.encChild.lits.updated(index, context.equationalConstraint), index)
    }
  }

  /** Reconstruct the producer's one ordinary substitution pass, including
    * Boolean normalization but no extra ordering or eta-expansion pass. Compare
    * literal sides explicitly: native Literal equality ignores their order.
    */
  private def validatePreparedParent(source: Clause,
                                      prepared: Clause,
                                      literalInfo: Seq[LiteralInfo],
                                      typeSubst: Subst,
                                      label: String): Either[String, Unit] = {
    if (prepared.lits.length != source.lits.length)
      return Left(s"PARA: recorded $label premise has inconsistent literal positions")
    val reconstructed = source.lits.map(_.substituteAndTrack(Subst.id, typeSubst))
    val sameLiterals = reconstructed.map(_._1).zip(prepared.lits).forall { case (left, right) =>
      left.left == right.left && left.right == right.right && left.polarity == right.polarity &&
        left.equational == right.equational && left.oriented == right.oriented
    }
    if (!sameLiterals)
      Left(s"PARA: recorded $label premise does not match the source type specialization")
    else if (typeSubst == Subst.id && literalInfo.nonEmpty)
      Left(s"PARA: unexpected $label preparation trace for identity type substitution")
    else if (typeSubst != Subst.id && literalInfo != reconstructed.map(_._2))
      Left(s"PARA: missing or inconsistent $label type-specialization trace")
    else Right(())
  }

  /** The parent application already supplies the required type instances.
    * The recorded target literals are specialized too: do not substitute them
    * again. This local proof justifies the Boolean literal normalization that
    * rebuilding the substituted parent may have performed. Without those
    * rewrites, reuse the parent application directly; type specialization alone
    * does not need a separate proof step.
    */
  private def encodeParentPreparation(name: String,
                                       target: Seq[lpLiteralInst],
                                       literalInfo: Seq[LiteralInfo],
                                       parentProof: LpTerm[Level.Obj]): Option[Have] = {
    val transformations = LiteralInfo2LiteralTransforamtion(literalInfo, 0)
    val rewrites = verifySubstitutionLiteralNormalisazion(transformations,
      target.map(_.polarity), target.length)
    if (rewrites.isEmpty) None
    else Some(have(name, LpType.Prf(nAry.disjunction(target.map(_.term))), rewrites :+ Refine(Obj(parentProof))))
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
        Refine(Obj(steps.withProof))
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
    steps.rewriteScripts ++= Vector(
      Comment("Rewrite parent with unification constraint"),
      Rewrite(Some(context.targetPattern), Obj(proofName("uniConsEq")),
        context.constraintDirection)
    )
  }

  private def encodeBranchConclusion(context: Context, steps: ParamodulationSteps): Unit = {
    val intoWithConstraint = introduceDisjunction(Seq.empty, context.intoLits.map(_.term),
      Seq(context.constraint.term), steps.intoProof)
    val result = if (steps.withLits.length == 1) intoWithConstraint
      else introduceDisjunction(steps.otherWithTerms,
        context.intoLits.map(_.term) :+ context.constraint.term, Seq.empty, intoWithConstraint)
    steps.rewriteScripts :+= Refine(Obj(result))
  }

  private def encodeInequalityBranch(context: Context,
                                      steps: ParamodulationSteps,
                                      preparation: Seq[LpProofScript]): Unit = {
    val assumed = proofName("uniLitInEq")
    val result = if (context.encChild.lits.length > 2)
      introduceDisjunction(context.childTerms.init, Seq(context.equationalConstraint.term), Seq.empty, assumed)
    else introduceRightDisjunct(assumed)
    val body = Seq(Assume(Seq(Name("uniLitInEq")))) ++ preparation :+ Refine(Obj(result))
    steps.scripts :+= have("ParaUnequal", LpType.Arrow(LpType.Prf(context.equationalConstraint.term),
      LpType.Prf(context.encChild.term)), body)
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
