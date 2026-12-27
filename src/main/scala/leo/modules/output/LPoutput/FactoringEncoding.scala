package leo.modules.output.LPoutput

import leo.datastructures.{AddInfoEqFac, ClauseProxy, Literal, Subst}
import leo.modules.output.LPoutput.EncodeResult.{Encoded, NotEncodable}
import leo.modules.output.LPoutput.ImplicitTransformationUtil.{LiteralInfo2LiteralTransforamtion, verifySubstitutionLiteralNormalisazion}
import leo.modules.output.LPoutput.LpLibs.FactoringRules
import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.output.LPoutput.NewLpDatastructures.LpProofScript.{Assume, Have, Refine}
import leo.modules.output.LPoutput.NewLpDatastructures.LpTerm.Obj
import leo.modules.output.LPoutput.NewLpDatastructures.lpLiteralInst.EquationalForm
import leo.modules.output.LPoutput.NewModularEncoding.AssumeStep.encClauseVariableIntroduction
import leo.modules.output.LPoutput.NewModularEncoding.{EqualityProofSteps, ProofTermUtil}

object FactoringEncoding {
  /** Fixed inputs shared by the intermediate proof constructions. The prepared
    * literals use the side pairing recorded in Leo's two constraints.
    */
  private final case class FactoringContext(child: ClauseProxy,
                                             parent: ClauseProxy,
                                             parentProof: LpTerm[Level.Obj],
                                             info: AddInfoEqFac,
                                             typeVars: TypeVariableContext,
                                             sharedVarMap: Map[Int, String],
                                             encChild: lpClauseInst,
                                             parentLits: Seq[lpLiteralInst],
                                             permutation: Seq[Int],
                                             polarity: Boolean,
                                             eqType: OlMonoType,
                                             preparedOther: EquationalForm,
                                             preparedMax: EquationalForm) {
    def preparedLits: Seq[lpLiteralInst] = Seq(preparedOther.literal, preparedMax.literal)
  }

  /** Proof-construction state within WholeEqFactStep. Each forward construction
    * records the literals proved by currentProof. Result alignment rewrites the
    * child goal back to that result before refining with the same proof.
    */
  private final class FactoringSteps(parentLits: Seq[lpLiteralInst]) {
    private val assumption = Name("eqFacParent")
    var currentProof: LpTerm[Level.Obj] = ProofTermUtil.proofName(assumption)
    var currentLits: Seq[lpLiteralInst] = parentLits
    var scripts: Vector[LpProofScript] = Vector(Assume(Seq(assumption)))
  }

  /** Construct the local factoring implication, then apply it to the parent.
    * The helpers below own the individual stages; their order mirrors the
    * library theorem's required premise and Leo's resulting clause.
    */
  def encode(child: ClauseProxy,
             parent: ClauseProxy,
             parentProof: LpTerm[Level.Obj],
             sig: LpSig,
             useTypedIntroduction: Boolean = false): EncodeResult = {
    initContext(child, parent, parentProof, sig) match {
      case Left(reason) => NotEncodable(reason)
      case Right(context) =>
        val steps = new FactoringSteps(context.parentLits)
        encodePermutation(context, steps)
        encodeLiteralPreparation(context, steps)
        encodeFactoringApplication(context, steps)
        encodeResultAlignment(context, steps)
        assembleProof(context, steps, sig, useTypedIntroduction)
    }
  }

  /** Validate the supported occurrence and give all stages one encoding context. */
  private def initContext(child: ClauseProxy,
                           parent: ClauseProxy,
                           parentProof: LpTerm[Level.Obj],
                           sig: LpSig): Either[String, FactoringContext] = {
    val info = child.furtherInfo.addInfoEqFac match {
      case Some(recorded) => recorded
      case None => return Left("EqFact: reconstruction metadata not recorded")
    }
    val otherLit = info.otherLit
    val maxLit = info.maxLit
    val uc1 = info.uc1
    val uc2 = info.uc2
    if (info.wasSimplified)
      return Left("The LP encoding of EqFact including simplification is not implemented yet")
    if (parent.cl.lits.length != 2)
      return Left("The LP encoding of EqFact is not implemented for the application to clauses of length more than two yet")
    if (child.cl.lits.length != 3)
      return Left("EqFact: expected one retained literal followed by two unification constraints")

    val replayParent = info.replayParent
    val otherIndex = info.otherLitIndex
    val maxIndex = info.maxLitIndex
    // Type specialization can make two different source literals identical.
    // Use the producer's positions instead of searching by literal equality.
    if (replayParent.lits.length != parent.cl.lits.length || otherIndex == maxIndex ||
      !replayParent.lits.isDefinedAt(otherIndex) || !replayParent.lits.isDefinedAt(maxIndex) ||
      replayParent.lits(otherIndex) != otherLit || replayParent.lits(maxIndex) != maxLit)
      return Left("EqFact: recorded literal positions do not match the replay parent")
    if (info.origTypeSubst != Subst.id && info.preparation.isEmpty)
      return Left("EqFact: type-specialization preparation trace not recorded")
    if (info.origTypeSubst != Subst.id && info.preparation.length != 2)
      return Left("EqFact: type-specialization trace must retain both preparation passes")
    if (info.preparation.lastOption.exists(stage =>
      stage.clause.lits.map(lit => (lit.left, lit.right, lit.polarity)) !=
        replayParent.lits.map(lit => (lit.left, lit.right, lit.polarity))))
      return Left("EqFact: preparation trace does not end at the recorded replay parent")
    if (info.preparation.exists(stage => stage.clause.lits.length != replayParent.lits.length ||
      stage.literalInfo.length != replayParent.lits.length))
      return Left("EqFact: preparation trace has inconsistent literal positions")

    // The old encoder uses P = top (or its negative form) for a propositional
    // premise. Crossed pairings need a different preparation, so keep them
    // unsupported rather than relying on a tactic to prove a different step.
    if (!otherLit.equational && !maxLit.equational && otherLit.polarity == maxLit.polarity &&
      (Literal.mkNegOrdered(otherLit.left, maxLit.left)(sig.orig)._1 != uc1 ||
        Literal.mkNegOrdered(otherLit.right, maxLit.right)(sig.orig)._1 != uc2))
      return Left("The LP encoding of EqFact requires some unencoded transformation")

    val typeVars = TypeVariableContext.forClause(child.cl)
    val sharedVarMap = ClauseEncoding.clauseVars2LP(child.cl.implicitlyBound)._2
    val encChild = ClauseEncoding.clause2LP(child.cl, sharedVarMap, typeVars = typeVars)
    // Parent parameters absent from the goal receive the same specialization
    // and witnesses in the local implication and in the parent application.
    val parentLits = ClauseEncoding.lits2Lp(replayParent.lits, sharedVarMap,
      replaceUnknownVars = true, typeVars = typeVars)
    val polarity = maxLit.polarity
    val eqType = TypeEncoding.type2LP(maxLit.left.ty, typeVars)
    for {
      initialOther <- lpLiteralInst.equationalForm(parentLits(otherIndex), polarity)
      preparedMax <- lpLiteralInst.equationalForm(parentLits(maxIndex), polarity)
    } yield FactoringContext(child, parent, parentProof, info, typeVars, sharedVarMap,
      encChild, parentLits, Seq(otherIndex, maxIndex), polarity,
      eqType, alignOtherLiteral(initialOther, otherLit, uc1, uc2), preparedMax)
  }

  private def alignOtherLiteral(initial: EquationalForm,
                                 otherLit: Literal,
                                 uc1: Literal,
                                 uc2: Literal): EquationalForm = {
    // The recorded constraints tell us which sides Leo paired. Equality
    // orientation alone does not determine that choice.
    if (otherLit.equational &&
      (otherLit.right == uc1.left || otherLit.right == uc1.right) &&
      (otherLit.left == uc2.left || otherLit.left == uc2.right))
      EquationalForm(initial.literal.flipIfEq, initial.rhs, initial.lhs)
    else initial
  }

  private def encodePermutation(context: FactoringContext, steps: FactoringSteps): Unit = {
    // EqFact expects the retained literal first and the removed literal second.
    val result = encodePermutationSubstep(Name("EqFacPermutation"), context.permutation,
      steps.currentLits, steps.currentProof)
    steps.scripts ++= result.scripts
    steps.currentProof = result.proof
    steps.currentLits = result.literals
  }

  private def encodeLiteralPreparation(context: FactoringContext, steps: FactoringSteps): Unit = {
    // Prove exactly the equational form required by the library theorem. The
    // shared helper normalizes a literal equality, then rewrites only its site.
    val preparation = transformClause("EqFacPrepareLiteral", context.preparedLits, steps.currentLits)
    if (preparation.nonEmpty) {
      val name = Name("EqFacPrepared")
      steps.scripts :+= Have(name, LpType.Prf(nAry.disjunction(context.preparedLits.map(_.term))),
        (preparation :+ Refine(Obj(steps.currentProof))).map(Left(_)))
      steps.currentProof = ProofTermUtil.proofName(name)
    }
    steps.currentLits = context.preparedLits
  }

  private def encodeFactoringApplication(context: FactoringContext, steps: FactoringSteps): Unit = {
    val other = context.preparedOther
    val max = context.preparedMax
    val factoredLits = FactoringRules.result(context.polarity, context.eqType,
      other.lhs, other.rhs, max.lhs, max.rhs)
    val name = Name("EqFact")
    val factoredProof = FactoringRules.apply(context.polarity, context.eqType,
      other.lhs, other.rhs, max.lhs, max.rhs, steps.currentProof)
    steps.scripts :+= Have(name, LpType.Prf(nAry.disjunction(factoredLits.map(_.term))),
      Seq(Left(Refine(Obj(factoredProof)))))
    steps.currentProof = ProofTermUtil.proofName(name)
    steps.currentLits = factoredLits
  }

  private def encodeResultAlignment(context: FactoringContext, steps: FactoringSteps): Unit = {
    // Ordering and Boolean literal normalization can change the representation
    // of the retained literal and either constraint. Match the actual child.
    steps.scripts ++= transformClause("EqFacResultLiteral", context.encChild.lits, steps.currentLits)
    steps.scripts :+= Refine(Obj(steps.currentProof))
  }

  private def assembleProof(context: FactoringContext,
                             steps: FactoringSteps,
                             sig: LpSig,
                             useTypedIntroduction: Boolean): EncodeResult = {
    val wholeName = Name("WholeEqFactStep")
    val wholeType = LpType.Arrow(LpType.Prf(nAry.disjunction(context.parentLits.map(_.term))),
      LpType.Prf(context.encChild.term))
    val wholeStep = Have(wholeName, wholeType, steps.scripts.map(Left(_)))
    val (instantiatedParent, specializationSteps) = encodeParentSpecialization(context)
    val finish = Refine(Obj(lpTermBuilder.app(ProofTermUtil.proofName(wholeName), Seq(instantiatedParent))))
    Encoded(encClauseVariableIntroduction(context.encChild, useTypedIntroduction, sig) ++
      specializationSteps ++ Seq(wholeStep, finish))
  }

  /** Instantiate the original declaration, then justify each producer pass.
    * Source parameter types are specialized by the shared application helper;
    * the prepared clauses already use target types and must not be substituted
    * again. Each have therefore states exactly the recorded intermediate clause.
    */
  private def encodeParentSpecialization(context: FactoringContext): (LpTerm[Level.Obj], Vector[LpProofScript]) = {
    var proof = SubstitutionEncoding.instantiateClauseProof(
      context.parent.cl, context.child.cl, context.sharedVarMap, context.parentProof,
      typeSubst = context.info.origTypeSubst, typeContext = Some(context.typeVars))
    var scripts = Vector.empty[LpProofScript]
    var previousClause = context.parent.cl
    var previousLits = Vector.empty[lpLiteralInst]

    context.info.preparation.zipWithIndex.foreach { case (stage, index) =>
      val target = ClauseEncoding.lits2Lp(stage.clause.lits, context.sharedVarMap,
        replaceUnknownVars = true, typeVars = context.typeVars)
      val effectiveInfo = stage.literalInfo.zip(previousClause.lits).map { case (info, before) =>
        // The eta pass calls mkOrdered even for P, whose implicit right side is
        // true. Its reported P = true normalization must not be replayed on P
        // a second time. Retain actual changes to equational source literals.
        if (!before.equational) info.copy(normalize = None) else info
      }
      val transformations = LiteralInfo2LiteralTransforamtion(effectiveInfo, 0)
      val rewrites = verifySubstitutionLiteralNormalisazion(transformations,
        target.map(_.polarity), target.length)
      // Eta expansion alone can be closed by conversion. Avoid a redundant
      // second have when the translated intermediate clause is already equal.
      if (index == 0 || rewrites.nonEmpty || target != previousLits) {
        val name = Name(if (index == 0) "EqFacTypeInstantiation" else s"EqFacPreparation_$index")
        scripts :+= Have(name, LpType.Prf(nAry.disjunction(target.map(_.term))),
          (rewrites :+ Refine(Obj(proof))).map(Left(_)))
        proof = ProofTermUtil.proofName(name)
      }
      previousClause = stage.clause
      previousLits = target.toVector
    }
    (proof, scripts)
  }

  /** Reconcile a target clause goal with the clause proved by the next refine.
    * The mismatch helper updates the goal after each rewrite, keeping later
    * patterns valid when earlier literals change polarity or equational shape.
    */
  private def transformClause(namePrefix: String,
                               target: Seq[lpLiteralInst],
                               intermediate: Seq[lpLiteralInst]): Vector[LpProofScript] =
    EqualityProofSteps.literalMismatches(target, intermediate).zipWithIndex.flatMap { case (mismatch, index) =>
      EqualityProofSteps.transformLiteralWithTactic(Name(s"${namePrefix}_$index"),
        mismatch.targetLit, mismatch.intermediateLit, mismatch.clauseAfterTransformation, mismatch.litIdx)
    }
}
