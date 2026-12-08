package leo.modules.output.LPoutput

import leo.Out
import leo.datastructures.{Clause, ClauseAnnotation, ClausePosition, ClauseProxy, GeneralizationOccurrence, GeneralizationStep, Literal, MoveQuantStep, MoveTypeQuantStep, Position, QuantExists, QuantPolarity, QuantUniv, Role_Definition, Signature, SkolemStep, Term, Type, isPropSet}
import leo.datastructures.Term.{:::>, TypeLambda}
import leo.modules.HOLSignature.{&, Exists, Forall, Not, TyForall, |||}
import leo.modules.calculus.{CnfConj, CnfSkolem, FullCNF, RenameCNF}
import leo.modules.output.LPoutput.EncodeResult.{Encoded, NotEncodable}
import leo.modules.output.LPoutput.LpLibs.{Clausification, EqRules, LeoTactics, MetaTheorems, ND}
import leo.modules.output.LPoutput.LpTacticUtil.PatternBuilder
import leo.modules.output.LPoutput.NewLpDatastructures.LpProofScript.{Assume, Have, Refine, Reflexivity, Repeat, Rewrite, RewritePattern, Side, Simplify, Try}
import leo.modules.output.LPoutput.NewLpDatastructures.TermEncoding.{term2LP, var2Lp}
import leo.modules.output.LPoutput.NewLpDatastructures.TypeEncoding.{type2LP, tyVar2LP}
import leo.modules.output.LPoutput.NewLpDatastructures.{Arg, ClauseEncoding, HolBaseTypes, Level, Lifting, LogicConst, LpProofScript, LpSig, LpTerm, LpType, Name, OlMonoType, QName, TypeVariableContext, RenderOptions, Renderer, Stmt, SymRef, lpClauseInst, lpTermBuilder, nAry}
import leo.modules.output.LPoutput.NewModularEncoding.AssumeStep.encClauseVariableIntroduction
import leo.modules.output.LPoutput.NewModularEncoding.ProofTermUtil.{applyProofToBinders, proofTermAsTacticArg}

/** Reconstruction entry points for standalone clausification steps.
  *
  * Each entry point receives resolved parent proof terms in source-parent order.
  * Proof bodies use NewLpDatastructures; LPoutput owns their declaration wrappers.
  */
object ClausificationEncoding {
  private object Shared {
    // Add helpers here when they are shared by the clausification encoders.
  }

  /** Validated inputs and translations shared by the Skolemization helpers.
    * The definition proof is the declared pointwise equality, not a proof of
    * the whole-function equality in the source definition node.
    */
  private final case class SkolemContext(step: ClauseProxy,
                                         parent: Clause,
                                         parentProof: LpTerm[Level.Obj],
                                         definitionProof: LpTerm[Level.Obj],
                                         encParent: lpClauseInst,
                                         encChild: lpClauseInst,
                                         variableMap: Map[Int, String],
                                         skolemInfo: SkolemStep,
                                         position: ClausePosition,
                                         variableIntroduction: Seq[LpProofScript],
                                         typeVars: TypeVariableContext)

  /** Inputs to the inverse Skolemization lemma, recovered from the parent.
    * The pattern selects the surrounding subformula; for a negative universal
    * it must include the negation as well as the quantifier.
    */
  private final case class SkolemSite(quantifiedType: OlMonoType,
                                      predicate: LpTerm[Level.Obj],
                                      pattern: RewritePattern)

  /** Validated conjunction selection and the variable context needed by its proof. */
  private final case class CnfConjContext(parent: Clause,
                                          child: Clause,
                                          parentProof: LpTerm[Level.Obj],
                                          encChild: lpClauseInst,
                                          variableMap: Map[Int, String],
                                          clauseIndex: Int,
                                          clauseCount: Int,
                                          variableIntroduction: Seq[LpProofScript])

  /** A generalization with mandatory occurrence evidence and shared translations.
    * Vacuity refers to the immediate after-clause, not the final CNF child.
    */
  private sealed trait CnfGeneralization {
    def occurrence: GeneralizationOccurrence
    def before: lpClauseInst
    def after: lpClauseInst
    def vacuous: Boolean
  }

  private final case class CnfTermGeneralization(info: MoveQuantStep,
                                                occurrence: GeneralizationOccurrence,
                                                before: lpClauseInst,
                                                after: lpClauseInst,
                                                vacuous: Boolean) extends CnfGeneralization

  private final case class CnfTypeGeneralization(info: MoveTypeQuantStep,
                                                occurrence: GeneralizationOccurrence,
                                                before: lpClauseInst,
                                                after: lpClauseInst,
                                                vacuous: Boolean) extends CnfGeneralization

  /** One forward quantifier rewrite, with a selector relative to the formula body.
    * The bridge emitter adds the remaining pending prefix and antecedent context.
    */
  private final case class CnfQuantifierMove(rule: LpTerm[Level.Meta],
                                            pattern: RewritePattern)

  // Keep the rewrite backend available for checking-time comparisons.
  private val usePointwiseCnfGeneralization = true
  // Production default; individual exports can select the tactic backend explicitly.
  private[LPoutput] val useReflectiveCnfBooleanBridges = true

  private val standaloneCnfBridgeNodeThreshold = 1500

  private sealed trait CnfGeneralizationPlan {
    def needsBridge: Boolean
  }

  private final case class CnfRewritePlan(moves: Vector[CnfQuantifierMove]) extends CnfGeneralizationPlan {
    override def needsBridge: Boolean = moves.nonEmpty
  }

  /** The quantified site and the enclosing connectives, ordered inside out. */
  private final case class CnfPointwisePlan(leaf: CnfPointwiseLeaf,
                                            crossings: Vector[CnfPointwiseCrossing]) extends CnfGeneralizationPlan {
    override def needsBridge: Boolean = crossings.nonEmpty || leaf.polarity == QuantExists
  }

  /** The explicit predicate abstraction at the recorded quantifier. */
  private final case class CnfPointwiseLeaf(polarity: QuantPolarity,
                                            quantifiedType: Type,
                                            predicate: Term)

  private sealed trait CnfPointwiseConnective
  private case object CnfPointwiseAnd extends CnfPointwiseConnective
  private case object CnfPointwiseOr extends CnfPointwiseConnective

  /** One enclosing connective, with the selected side and its unchanged sibling. */
  private final case class CnfPointwiseCrossing(connective: CnfPointwiseConnective,
                                                side: Side,
                                                sibling: Term)

  /** Stable source inputs and translations for one residual CNF segment.
    * Generalizations remain in source order; reconstruction visits them backwards.
    */
  private final case class CnfContext(step: ClauseProxy,
                                      parentProof: LpTerm[Level.Obj],
                                      variableMap: Map[Int, String],
                                      encParent: lpClauseInst,
                                      encChild: lpClauseInst,
                                      generalizations: Seq[CnfGeneralization],
                                      typeVars: TypeVariableContext,
                                      occupiedNames: Set[String])

  /** Explicit choices for controlled exports. None at the caller preserves the
    * production threshold policy; benchmark exports supply every choice.
    */
  final case class ReplayOptions(pointwiseGeneralization: Boolean = true,
                                  standaloneGeneralization: Boolean = true,
                                  standaloneBoolean: Boolean = true)

  /** Counts describe the logical bridge, independently of its emitted layout.
    * Pending variables are introduced only by the pointwise/reflection backends.
    */
  final case class BridgeInfo(name: Name, kind: String, ordinaryVariables: Int,
                              pendingVariables: Int, standalone: Boolean) {
    def variableCount: Int = ordinaryVariables + pendingVariables
  }

  private sealed trait CnfReplayStep
  private final case class CnfTactic(script: LpProofScript) extends CnfReplayStep

  /** An implication proof closed over its type and ordinary term parameters.
    * Pending generalized variables stay within the implication itself.
    */
  private final case class CnfBridge(name: Name,
                                     implication: LpTerm[Level.Obj],
                                     proof: LpProofScript.Body,
                                     parameters: Seq[LpTerm.Var[Level.Meta]],
                                     kind: String, pendingVariables: Int) extends CnfReplayStep

  final case class CnfEncoding(scripts: Seq[LpProofScript], auxiliaryLemmas: Seq[Stmt.Definition],
                                bridges: Seq[BridgeInfo])

  private type CnfBinder = Either[LpTerm.Var[Level.Obj], OlMonoType.TyVar]

  /** The current obligation is the clause body quantified over pendingVars, in that order.
    * Introduced ordinary variables are in scope; pending variables stay bound.
    * Binders are translated once in the shared CNF context. Type-opening
    * prefixes can be prepared, but their reconstruction remains guarded.
    */
  private final case class CnfStage(clause: lpClauseInst,
                                    introducedVars: Seq[(Int, Type)],
                                    pendingVars: Seq[CnfBinder],
                                    replay: Vector[CnfReplayStep])

  /** Validate the selected source path and translate parent, child, and recorded
    * immediate states once, using a shared variable map. Missing occurrence
    * evidence is unsupported and must not be classified as a vacuous binder.
    */
  private def initCnfContext(step: ClauseProxy,
                             parentProofs: Seq[LpTerm[Level.Obj]],
                             sig: LpSig,
                             enclosingNames: Set[String]): Either[String, CnfContext] = {
    val parents = step.annotation.parents
    if ((step.annotation.fromRule != FullCNF && step.annotation.fromRule != RenameCNF) ||
        parents.size != 1 || parentProofs.size != 1)
      return Left(s"CNF step ${step.id}: expected a FullCNF or RenameCNF segment with one parent and one resolved proof")

    val info = step.furtherInfo.cnfInfo

    // checks ensuring that step can be encoded
    if (info.renameHappend)
      return Left(s"CNF step ${step.id}: formula renaming is not encoded")
    val moves = info.addInfoQuants.collect { case move: GeneralizationStep => move }
    if (moves.size != info.addInfoQuants.size)
      return Left(s"CNF step ${step.id}: residual segment contains a non-generalization quantifier record")
    if (moves.exists(_.occurrence.isEmpty))
      return Left(s"CNF step ${step.id}: missing generalization occurrence metadata")

    // Flatten before/after pairs in source order. Their literal indices refer
    // to these reconstructed clauses, not to the original parent's literals.
    val occurrences = moves.flatMap(_.occurrence)
    val clauses = Vector(parents.head.cl, step.cl) ++ occurrences.flatMap { occurrence =>
      Vector(occurrence.position.cl, occurrence.after)
    }
    val variables = moves.collect { case move: MoveQuantStep => move.corrChildVar }
    val openedTypes = moves.collect { case move: MoveTypeQuantStep => move.corrChildTypeVar }

    // further checks
    if (variables.exists(_._2.isPolyType))
      return Left(s"CNF step ${step.id}: scheme-valued generalized variables are not encoded")
    if (variables.exists(_._1 <= 0) || variables.map(_._1).distinct.size != variables.size)
      return Left(s"CNF step ${step.id}: expected distinct positive generalized-variable identifiers")
    if (openedTypes.exists(_ <= 0) || openedTypes.distinct.size != openedTypes.size)
      return Left(s"CNF step ${step.id}: expected distinct positive generalized-type identifiers")
    val allVariables = clauses.flatMap(_.implicitlyBound) ++ variables
    if (allVariables.groupBy(_._1).exists { case (_, entries) => entries.map(_._2).distinct.size != 1 })
      return Left(s"CNF step ${step.id}: inconsistent types for a shared clause variable")
    if (occurrences.exists { occurrence =>
      val position = occurrence.position
      !position.cl.lits.isDefinedAt(position.litIdx) ||
        (!position.cl.lits(position.litIdx).equational && position.side == Literal.rightSide)
    })
      return Left(s"CNF step ${step.id}: generalization position does not address a literal side of its before-clause")
    if (moves.zip(occurrences).exists {
      case (move: MoveQuantStep, occurrence) =>
        occurrence.position.cl.implicitlyBound.exists(_._1 == move.corrChildVar._1)
      case _ => false
    })
      return Left(s"CNF step ${step.id}: generalized variable already occurs in its before-clause")
    val typeOpenings = moves.zip(occurrences).collect {
      case (move: MoveTypeQuantStep, occurrence) => (move, occurrence)
    }
    for ((move, occurrence) <- typeOpenings) {
      validateCnfTypeOpening(step.id, move, occurrence) match {
        case Left(reason) => return Left(reason)
        case Right(_) =>
      }
    }

    // Allocate term names first, including vacuous recorded variables, then
    // avoid those names when allocating the separate type-variable namespace.
    val (_, variableMap) = ClauseEncoding.clauseVars2LP(allVariables.distinct.sortBy(_._1).reverse)
    val signatureNames = (sig.termNames.valuesIterator ++ sig.typeNames.valuesIterator).map(_.local.value).toSet
    var occupiedNames = sig.reserved ++ signatureNames ++ variableMap.values ++ enclosingNames
    // Recorded openings stay symbolic even if they disappear from the final
    // child. Other missing parameters retain the established fallback at ι.
    // Retaining a name does not introduce a binder into the final theorem.
    val retainedTypes = (step.cl.typeVars ++ openedTypes).distinct.sorted.map { scope =>
      val name = Name(LpSig.freshIfNeeded(tyVar2LP(scope).value, occupiedNames))
      occupiedNames += name.value
      scope -> OlMonoType.TyVar(name)
    }.toMap
    val typeVars = TypeVariableContext(retainedTypes, replaceUnknown = true)
    val encoded = clauses.map(clause => ClauseEncoding.clause2LP(clause, variableMap, typeVars = typeVars))
    // split the encoded clauses into the original parent and child, and all the intermediate steps
    val (encParent, encChild) = (encoded.head, encoded(1))
    val encSteps = encoded.tail.tail
    val generalizations = moves.zip(occurrences).zipWithIndex.map { case ((move, occurrence), index) =>
      val before = encSteps(2 * index)
      val after = encSteps(1 + 2 * index)
      move match {
        case term: MoveQuantStep =>
          CnfTermGeneralization(term, occurrence, before, after,
            vacuous = !occurrence.after.implicitlyBound.contains(term.corrChildVar))
        case typ: MoveTypeQuantStep =>
          CnfTypeGeneralization(typ, occurrence, before, after,
            vacuous = !occurrence.after.typeVars.contains(typ.corrChildTypeVar))
      }
    }
    val ctx = CnfContext(step, parentProofs.head, variableMap, encParent, encChild, generalizations, typeVars, occupiedNames)
    Out.lp_debug_info(s"CNF step ${step.id}: parent ${parents.head.id} as ${ctx.parentProof}, ${generalizations.size} generalization(s)")
    Out.lp_debug_info(s"CNF shared variable map: ${ctx.variableMap.toSeq.sortBy(_._1)}")
    Out.lp_debug_info(s"CNF translated parent: ${ctx.encParent.term}")
    Out.lp_debug_info(s"CNF translated child: ${ctx.encChild.term}")
    /*
    generalizations.foreach { generalization =>
      Out.lp_debug_info(s"CNF generalization: position ${generalization.occurrence.position.pretty}, vacuous=${generalization.vacuous}")
      Out.lp_debug_info(s"CNF translated before-state: ${generalization.before.term}")
      Out.lp_debug_info(s"CNF translated after-state: ${generalization.after.term}")
    }
     */
    Right(ctx)
  }

  /** Validate one positive type opening in its complete immediate context.
    * As in term-generalization planning, only conjunction/disjunction crossings
    * are supported; the path selects the quantifier, not its abstraction body.
    */
  private def validateCnfTypeOpening(stepId: Long,
                                     move: MoveTypeQuantStep,
                                     occurrence: GeneralizationOccurrence): Either[String, Unit] = {
    val position = occurrence.position
    val before = position.cl
    if (before.lits.size != 1 || position.litIdx != 0 || position.side != Literal.leftSide ||
        !before.lits.head.polarity || before.lits.head.equational)
      return Left(s"CNF step $stepId: type opening requires a recorded single positive formula literal")
    if (before.typeVars.contains(move.corrChildTypeVar))
      return Left(s"CNF step $stepId: generalized type already occurs in its before-clause")

    var selected = before.lits.head.left
    val components = position.pos.seq.iterator
    while (components.hasNext) {
      val component = components.next()
      selected = (selected, component) match {
        case (left & _, 1) => left
        case (_ & right, 2) => right
        case (left ||| _, 1) => left
        case (_ ||| right, 2) => right
        case _ => return Left(s"CNF step $stepId: type-opening position crosses an unsupported context")
      }
    }
    val predicate = selected match {
      case TyForall(abstraction @ TypeLambda(_)) => abstraction
      case _ => return Left(s"CNF step $stepId: type-opening position does not select an explicit type universal")
    }
    val instance = Term.mkTypeApp(predicate, Type.mkVarType(move.corrChildTypeVar)).betaNormalize.etaExpand
    val expected = Clause(Literal(before.lits.head.left.replaceAt(position.pos, instance), true))
    if (occurrence.after != expected)
      Left(s"CNF step $stepId: type-opening after-clause does not match the recorded type instance")
    else Right(())
  }

  /** encCnf — Outline of the encoded proof
    *
    * Let Q(V, F) universally quantify F over the pending variables V.
    * A residual source segment alternates Boolean blocks L -> R with recorded
    * generalizations Before -> After(v). Reconstruct its child backwards:
    *
    * 1. Reorder the child's complete parameter prefix, then introduce ordinary
    *    parameters while leaving the recorded generalization prefix pending.
    * 2. For each recorded generalization, in reverse source order:
    *    a. Prove H : π (Q(V, After) ⇒ Q(V, current)) by normalizing both bodies
    *       under their pending prefixes; refine H _ restores the after-state.
    *    b. For a vacuous binder, restore it by a targeted constant-quantifier
    *       rewrite. A root universal needs only a stage update; otherwise prove
    *       gen : π (Q(W, Before) ⇒ Q(W, ∀v. After)) using the selected
    *       generalization plan, then refine gen _.
    * 3. Undo the remaining Boolean block to recover the parent formula.
    * 4. Refine with the resolved parent proof applied to available parameters.
    */
  def encCnf(step: ClauseProxy,
             parentProofs: Seq[LpTerm[Level.Obj]],
             sig: LpSig,
             useTypedIntroduction: Boolean = false,
             standaloneSubproofThreshold: Option[Int] = None,
             enclosingNames: Set[String] = Set.empty,
             useReflectiveCnfBooleanBridges: Boolean = ClausificationEncoding.useReflectiveCnfBooleanBridges,
             replayOptions: Option[ReplayOptions] = None): Either[String, CnfEncoding] = {
    // Validate and translate the segment, retaining the recorded endpoints.
    val ctx = initCnfContext(step, parentProofs, sig, enclosingNames) match {
      case Right(value) => value
      case Left(reason) =>
        Out.lp_debug_info(reason)
        return Left(reason)
    }

    // Prepare the mixed pending prefix before entering the term-only replay.
    var stage = encCnfVariablePrefix(ctx, sig, useTypedIntroduction) match {
      case Right(value) => value
      case Left(reason) =>
        Out.lp_debug_info(reason)
        return Left(reason)
    }

    if (ctx.generalizations.exists(_.isInstanceOf[CnfTypeGeneralization]))
      return Left(s"CNF step ${step.id}: type generalization reconstruction pending")
    val termGeneralizations = ctx.generalizations.collect { case term: CnfTermGeneralization => term }

    // Undo each trailing Boolean block and its preceding generalization.
    val generalizations = termGeneralizations.reverseIterator
    while (generalizations.hasNext) {
      val generalization = generalizations.next()
      val afterBoolean = encCnfBooleanBlock(ctx, stage, generalization.after, sig, useTypedIntroduction,
        useReflectiveCnfBooleanBridges) match {
        case Right(value) => value
        case Left(reason) =>
          Out.lp_debug_info(reason)
          return Left(reason)
      }
      stage = encCnfGeneralization(ctx, afterBoolean, generalization, sig, useTypedIntroduction,
        replayOptions.fold(usePointwiseCnfGeneralization)(_.pointwiseGeneralization)) match {
        case Right(value) => value
        case Left(reason) =>
          Out.lp_debug_info(reason)
          return Left(reason)
      }
    }

    // Recover the original formula and close with its resolved proof.
    val parentStage = encCnfBooleanBlock(ctx, stage, ctx.encParent, sig, useTypedIntroduction,
      useReflectiveCnfBooleanBridges) match {
      case Right(value) => value
      case Left(reason) =>
        Out.lp_debug_info(reason)
        return Left(reason)
    }
    val closing = encCnfParent(ctx, parentStage) match {
      case Right(value) => value
      case Left(reason) =>
        Out.lp_debug_info(reason)
        return Left(reason)
    }

    // Large bridge statements can make a local context expensive even when
    // few bridges survived replay.
    val standalone = standaloneSubproofThreshold.exists { threshold =>
      val bridges = parentStage.replay.collect { case bridge: CnfBridge => bridge }
      bridges.size >= threshold || cnfBridgeNodeThresholdReached(bridges)
    }
    def emitStandalone(bridge: CnfBridge): Boolean = replayOptions.fold(standalone) { options =>
      if (bridge.kind == "boolean") options.standaloneBoolean else options.standaloneGeneralization
    }
    val bridgeInfo = parentStage.replay.collect { case bridge: CnfBridge =>
      BridgeInfo(bridge.name, bridge.kind, bridge.parameters.count(!_.ty.contains(LpType.LpSet)),
        bridge.pendingVariables, emitStandalone(bridge))
    }
    val auxiliaryLemmas = Vector.newBuilder[Stmt.Definition]
    val scripts = parentStage.replay.flatMap {
      case CnfTactic(script) => Seq(script)
      case bridge: CnfBridge if emitStandalone(bridge) =>
        auxiliaryLemmas += standaloneCnfBridge(bridge, useTypedIntroduction, sig)
        Seq(cnfBridgeRefinement(bridge.name, bridge.parameters))
      case bridge: CnfBridge => localCnfBridgeScripts(bridge)
    }
    Right(CnfEncoding(scripts ++ closing, auxiliaryLemmas.result(), bridgeInfo))
  }

  /** Count the bridge implications together, stopping once the budget is met. */
  private def cnfBridgeNodeThresholdReached(bridges: Seq[CnfBridge]): Boolean = {
    val terms = scala.collection.mutable.ArrayDeque.from(bridges.iterator.map(_.implication))
    var nodeCount = 0
    while (nodeCount < standaloneCnfBridgeNodeThreshold && terms.nonEmpty) {
      nodeCount += 1
      terms.removeLast() match {
        case LpTerm.App(head, arguments) =>
          terms.append(head)
          arguments.foreach {
            case Arg.Explicit(term) => terms.append(term)
            case Arg.Implicit(term) => terms.append(term)
            case Arg.ExplicitTypeArg(_) | Arg.ImplicitTypeArg(_) => nodeCount += 1
          }
        case LpTerm.Lam(_, body) => terms.append(body)
        case LpTerm.LpList(elements) => terms ++= elements
        case _ => // Leaves were counted when removed from the queue.
      }
    }
    nodeCount >= standaloneCnfBridgeNodeThreshold
  }

  /** Ensure that the variables in the child occur in the right order:
    * First, all "ordinary" variables, i.e. the ones that are not generalized in this CNF step occur.
    * They are followed by the variables to be generalized (the "pending" variables) in the order their generalisation
    * is tracked.
    *
    * If necessary, the variables are reordered using a refine tactic call with a targeted lambda-term, followed by
    * the introduction of the ordinary variables (assume or typed-hole refinement).
    */
  private def encCnfVariablePrefix(ctx: CnfContext,
                                   sig: LpSig,
                                   useTypedIntroduction: Boolean): Either[String, CnfStage] = {
    if (ctx.generalizations.isEmpty) {
      val scripts = encClauseVariableIntroduction(
        ctx.encChild, useLetBasedIntroduction = useTypedIntroduction, sig = sig)
      return Right(CnfStage(ctx.encChild, ctx.step.cl.implicitlyBound, Seq.empty,
        scripts.iterator.map(CnfTactic).toVector))
    }

    // Match source identities to the translated child binders. Term and type
    // identifiers occupy separate namespaces even when their integers coincide.
    val givenVars = ctx.step.cl.implicitlyBound
    val givenTypes = ctx.step.cl.typeVars.reverse
    val givenBinders = ctx.encChild.vars
    val (typePrefix, termSuffix) = givenBinders.span(_.isRight)
    val typeBinders = typePrefix.collect { case Right(variable) => variable }
    val termBinders = termSuffix.collect { case Left(variable) => variable }
    if (typeBinders.size != givenTypes.size || termBinders.size != givenVars.size ||
        termBinders.size != termSuffix.size || termBinders.exists(_.ty.isEmpty))
      return Left(s"CNF step ${ctx.step.id}: expected a type prefix followed by typed term binders")
    val typesById = givenTypes.zip(typeBinders).toMap
    val termsById = givenVars.map(_._1).zip(termBinders).toMap

    // Do not invent parameters absent from the final child. Retained type
    // names in the translation context do not imply that a binder is available.
    val pending = Vector.newBuilder[CnfBinder]
    val events = ctx.generalizations.iterator
    while (events.hasNext) {
      events.next() match {
        case term: CnfTermGeneralization =>
          val id = term.info.corrChildVar._1
          if (term.vacuous) {
            if (termsById.contains(id))
              return Left(s"CNF step ${ctx.step.id}: vacuous generalized variable occurs in the child")
          } else termsById.get(id) match {
            case Some(variable) => pending += Left(variable)
            case None => return Left(s"CNF step ${ctx.step.id}: non-vacuous generalized variable is absent from the child")
          }
        case typ: CnfTypeGeneralization =>
          val id = typ.info.corrChildTypeVar
          if (typ.vacuous) {
            if (typesById.contains(id))
              return Left(s"CNF step ${ctx.step.id}: vacuous generalized type occurs in the child")
          } else typesById.get(id) match {
            case Some(variable) => pending += Right(variable)
            case None => return Left(s"CNF step ${ctx.step.id}: non-vacuous generalized type is absent from the child")
          }
      }
    }
    val pendingBinders = pending.result()
    val ordinaryBinders = givenBinders.filterNot(pendingBinders.toSet.contains)
    val desiredBinders = ordinaryBinders ++ pendingBinders
    if (desiredBinders.distinct.size != desiredBinders.size ||
        desiredBinders.size != givenBinders.size || desiredBinders.toSet != givenBinders.toSet)
      return Left(s"CNF step ${ctx.step.id}: reordered prefix must contain every child binder exactly once")
    if (!cnfPrefixTypesInScope(desiredBinders))
      return Left(s"CNF step ${ctx.step.id}: requested variable order leaves a type dependency out of scope")

    val ordinaryTermNames = ordinaryBinders.collect { case Left(variable) => variable.name }.toSet
    val ordinary = givenVars.filter { case (id, _) => ordinaryTermNames.contains(Name(ctx.variableMap(id))) }

    // Compare with given order and permute if necessary
    val givenMetaBinders = givenBinders.map(Lifting.liftOlVars)
    val desiredMetaBinders = desiredBinders.map(Lifting.liftOlVars)
    val permutation: Seq[LpProofScript] = if (givenBinders == desiredBinders) Seq.empty else {
      Out.lp_debug_info(s"CNF step ${ctx.step.id}: child variable order ${givenMetaBinders.map(_.name)}, desired order ${desiredMetaBinders.map(_.name)}")
      // The callback accepts a proof of the same child formula with the desired prefix.
      val orderedType = LpType.Pi(desiredMetaBinders, LpType.Prf(ctx.encChild.term))
      val orderedName = Name(LpSig.freshIfNeeded("ordered", ctx.occupiedNames))
      val ordered = LpTerm.Var[Level.Meta](orderedName, Some(orderedType))
      val application = LpTerm.App[Level.Meta](ordered, desiredMetaBinders.map(binder => Arg.Explicit[Level.Meta](binder)))
      // Abstract in the declaration's given order, applying the callback in
      // desired order. Its remaining proof hole therefore has the desired type.
      val body = givenMetaBinders.foldRight[LpTerm[Level.Meta]](application) { case (binder, rest) =>
        LpTerm.Lam[Level.Meta](binder.name -> binder.ty, rest)
      }
      // Applying the wrapper to a hole leaves that reordered proof obligation
      // for the following tactics to establish.
      val callback = LpTerm.Lam[Level.Meta](orderedName -> Some(orderedType), body)
      Seq(Refine(LpTerm.App[Level.Meta](callback,
        Seq(Arg.Explicit[Level.Meta](LpTerm.Wildcard[Level.Meta]())))))
    }

    // Introduce only ordinary parameters. Pending term/type binders stay
    // inside the remaining goal, in the recorded extraction order.
    val remainingGoal = lpTermBuilder.forallMixed(pendingBinders, ctx.encChild.term)
    val introductions = encClauseVariableIntroduction(
      ordinaryBinders.map(Lifting.liftOlVars), remainingGoal, useLetBasedIntroduction = useTypedIntroduction, sig = sig)
    val scripts = permutation ++ introductions
    val stage = CnfStage(ctx.encChild, ordinary, pendingBinders, scripts.iterator.map(CnfTactic).toVector)
    Out.lp_debug_info(s"CNF introduced variables: ${ordinary.map(_._1)}, pending variables: ${pendingBinders.map(Lifting.liftOlVars).map(_.name)}")
    scripts.foreach { script =>
      Out.lp_debug_info(s"CNF prefix script: ${Renderer.proof(script, RenderOptions(), sig)}")
    }
    Right(stage)
  }

  /** Check only the scope of translated term-binder types, without repairing
    * the event order or treating names in the translation map as bound.
    * All clause type parameters belong to this complete prefix.
    */
  private def cnfPrefixTypesInScope(binders: Seq[CnfBinder]): Boolean = {
    var available = Set.empty[Name]
    def inScope(typ: OlMonoType): Boolean = typ match {
      case OlMonoType.Base(_) => true
      case OlMonoType.TyVar(name) => available.contains(name)
      case OlMonoType.Fun(args) => args.forall(inScope)
      case OlMonoType.TyApp(_, args) => args.forall(inScope)
    }
    val remaining = binders.iterator
    while (remaining.hasNext) {
      remaining.next() match {
        case Right(variable) => available += variable.name
        case Left(variable) => variable.ty match {
          case Some(LpType.El(typ)) if inScope(typ) =>
          case _ => return false
        }
      }
    }
    true
  }

  private def cnfBridgeTakenNames(ctx: CnfContext, stage: CnfStage): Set[String] =
    ctx.occupiedNames ++ stage.replay.iterator.collect { case bridge: CnfBridge => bridge.name.value }

  /** Allocate a bridge name and its premise hypothesis in the current replay. */
  private def cnfBridgeNames(ctx: CnfContext, kind: String, taken: Set[String]): (Name, Name) = {
    val name = Name(LpSig.freshIfNeeded(s"${kind}_${ctx.step.id}", taken))
    (name, Name(LpSig.freshIfNeeded("h", taken + name.value)))
  }

  /** Retain replay type parameters before the ordinary term parameters.
    * Types already specialized at ι during translation need no parameter.
    * Standalone bridges bind the remaining parameters in their own context.
    */
  private def cnfBridgeParameters(ctx: CnfContext, stage: CnfStage,
                                  before: lpClauseInst, after: lpClauseInst): Seq[LpTerm.Var[Level.Meta]] = {
    val endpointBinders = (before.metaVars ++ after.metaVars).map(binder => binder.name -> binder).toMap
    // Include the retained type prefix even when a type is used only in a
    // pending binder annotation and not in either endpoint's formula body.
    val typeParameters = (ctx.encChild.metaVars ++ before.metaVars ++ after.metaVars)
      .filter(_.ty.contains(LpType.LpSet)).distinctBy(_.name)
    val termParameters = stage.introducedVars.flatMap { case (id, _) =>
      endpointBinders.get(Name(ctx.variableMap(id)))
    }
    typeParameters ++ termParameters
  }

  /** Apply the bridge backwards, leaving its antecedent as the next goal. */
  private def cnfBridgeRefinement(name: Name, parameters: Seq[LpTerm.Var[Level.Meta]]): Refine = {
    val arguments = parameters.map(Arg.Explicit[Level.Meta](_)) :+
      Arg.Explicit[Level.Meta](LpTerm.Wildcard[Level.Meta]())
    Refine(LpTerm.App[Level.Meta](proofTermAsTacticArg(lpTermBuilder.localObj(name)), arguments))
  }

  private def localCnfBridgeScripts(bridge: CnfBridge): Seq[LpProofScript] =
    Seq(Have(bridge.name, LpType.Prf(bridge.implication), bridge.proof),
      cnfBridgeRefinement(bridge.name, Seq.empty))

  /** Close a bridge over its type and ordinary term parameters. The pending
    * term prefix stays inside its implication instead of becoming an argument.
    */
  private def standaloneCnfBridge(bridge: CnfBridge, useTypedIntroduction: Boolean,
                                  sig: LpSig): Stmt.Definition = {
    val parameters = bridge.parameters
    val conclusion = LpType.Prf(bridge.implication)
    val ty = if (parameters.isEmpty) conclusion else LpType.Pi(parameters, conclusion)
    val introduction = encClauseVariableIntroduction(parameters, bridge.implication, useTypedIntroduction, sig)
    val body = introduction.map(Left(_)) ++ bridge.proof
    Stmt.Definition(bridge.name, Seq.empty, Some(ty), Stmt.DefBody.ProofBody(body),
      modifiers = Seq(Stmt.Opaque))
  }

  /** Restore an earlier body through a Boolean implication bridge under the shared pending prefix. */
  private def encCnfBooleanBlock(ctx: CnfContext,
                                 stage: CnfStage,
                                 earlierClause: lpClauseInst,
                                 sig: LpSig,
                                 useTypedIntroduction: Boolean,
                                 useReflectiveCnfBooleanBridges: Boolean): Either[String, CnfStage] = {
    if (earlierClause.term == stage.clause.term) {
      Out.lp_debug_info(s"CNF step ${ctx.step.id}: Boolean block has identical endpoints; no bridge needed")
      return Right(stage.copy(clause = earlierClause))
    }

    val pendingBinders = stage.pendingVars
    val before = lpTermBuilder.forallMixed(pendingBinders, earlierClause.term)
    val after = lpTermBuilder.forallMixed(pendingBinders, stage.clause.term)
    val (bridgeName, hypothesisName) = cnfBridgeNames(ctx, "boolean", cnfBridgeTakenNames(ctx, stage))
    val hypothesis = lpTermBuilder.localObj(hypothesisName)
    val proofSteps: Seq[LpProofScript] = if (useReflectiveCnfBooleanBridges) {
      // construct the proof using reflexivity
      val bridgeArgs = Seq.fill(3)(Arg.Explicit[Level.Meta](LpTerm.Wildcard[Level.Meta]()))
      if (pendingBinders.isEmpty) {
        Seq(Refine(LpTerm.App(Clausification.Terms.boolBridge[Level.Meta], bridgeArgs)), Reflexivity)
      } else {
        // if necessary, introduce pending variables and refine with them
        val introduction = encClauseVariableIntroduction(pendingBinders.map(Lifting.liftOlVars),
          stage.clause.term, useTypedIntroduction, sig)
        val premise = applyProofToBinders(hypothesis, pendingBinders)
        val bridge = LpTerm.App(Clausification.Terms.boolBridge[Level.Meta],
          bridgeArgs :+ Arg.Explicit(proofTermAsTacticArg(premise)))
        Seq(Assume(Seq(hypothesisName))) ++ introduction ++ Seq(Refine(bridge), Reflexivity)
      }
    } else {
      // Alternatively construct a proof relying on tactic applications
      // build the pattern for the tactic applications
      // Use a distinct selector name so a quantified x does not capture the hole.
      val hole = lpTermBuilder.localObj(Name("booleanBody"))
      val bodyPattern = RewritePattern(lpTermBuilder.forallMixed(pendingBinders, hole), hole, searchInside = true)
      val leftPattern = PatternBuilder.embedPatternInImp(bodyPattern, Side.Left)
      val rightPattern = PatternBuilder.embedPatternInImp(bodyPattern, Side.Right)
      // generate the actual tactic applications
      Seq(LeoTactics.EvalApp.repeatBoolIdsAt(leftPattern), LeoTactics.EvalApp.repeatBoolIdsAt(rightPattern),
        Assume(Seq(hypothesisName)), Refine(proofTermAsTacticArg(hypothesis)))
    }
    val proof: LpProofScript.Body = proofSteps.map(Left(_))
    val bridge = CnfBridge(bridgeName, LogicConst.Imp(before, after), proof,
      cnfBridgeParameters(ctx, stage, earlierClause, stage.clause), "boolean", stage.pendingVars.size)
    Out.lp_debug_info(s"CNF step ${ctx.step.id}: Boolean bridge ${bridgeName.value}, pending variables ${stage.pendingVars.map(Lifting.liftOlVars).map(_.name)}")
    Out.lp_debug_info(s"CNF Boolean block script:\n${localCnfBridgeScripts(bridge).map(Renderer.proof(_, RenderOptions(), sig)).mkString("\n")}")
    Right(stage.copy(clause = earlierClause, replay = stage.replay :+ bridge))
  }

  /** Restore one recorded before-state using a vacuous-binder rewrite or a
    * generalization plan. A root universal needs only a stage update.
    * Each non-vacuous event consumes one pending binder.
    */
  private def encCnfGeneralization(ctx: CnfContext,
                                   stage: CnfStage,
                                   generalization: CnfTermGeneralization,
                                   sig: LpSig,
                                   useTypedIntroduction: Boolean,
                                   pointwiseGeneralization: Boolean): Either[String, CnfStage] = {
    // The preceding Boolean block must have recovered this event's exact after-state.
    if (stage.clause.term != generalization.after.term)
      return Left(s"CNF step ${ctx.step.id}: current body does not match the recorded generalization after-state")

    if (!generalization.vacuous) {
      // Validate the prefix before either emitting a bridge or taking the
      // empty-plan shortcut, since both consume the innermost pending variable.
      val (id, typ) = generalization.info.corrChildVar
      val generalizedVariable = var2Lp(id, typ, ctx.variableMap, ctx.typeVars)
      if (!stage.pendingVars.lastOption.contains(Left(generalizedVariable)))
        return Left(s"CNF step ${ctx.step.id}: generalization requires the recorded non-vacuous variable innermost in the pending prefix")

      val planned: Either[String, CnfGeneralizationPlan] = if (pointwiseGeneralization) {
        planCnfPointwiseGeneralization(ctx, generalization).map { plan =>
          Out.lp_debug_info(s"CNF step ${ctx.step.id}: planned ${plan.crossings.size} pointwise crossing(s) for variable ${generalization.info.corrChildVar._1}")
          plan
        }
      } else {
        planCnfQuantifierLifting(ctx, generalization).map { moves =>
          Out.lp_debug_info(s"CNF step ${ctx.step.id}: planned ${moves.size} quantifier move(s) for variable ${generalization.info.corrChildVar._1}")
          moves.foreach { move =>
            Out.lp_debug_info(s"CNF lifting move (body-relative): ${Renderer.proof(Rewrite(Some(move.pattern), move.rule), RenderOptions(), sig)}")
          }
          CnfRewritePlan(moves)
        }
      }
      val plan = planned match {
        case Right(value) => value
        case Left(reason) => return Left(reason)
      }
      val bridge = if (!plan.needsBridge) {
        // A root universal is already in the goal's pending prefix. Restoring
        // its original binder changes only the stage representation.
        Out.lp_debug_info(s"CNF step ${ctx.step.id}: root universal needs no generalization bridge")
        None
      } else {
        Some(encCnfGeneralizationBridge(ctx, stage, generalization, plan, sig, useTypedIntroduction))
      }
      // Restore the before-body and consume just the generalized variable;
      // all other pending variables remain bound in either case.
      val pending = stage.pendingVars.dropRight(1)
      Out.lp_debug_info(s"CNF step ${ctx.step.id}: restored generalization ${generalization.info.corrChildVar._1}, pending variables ${pending.map(Lifting.liftOlVars).map(_.name)}")
      Right(stage.copy(clause = generalization.before, pendingVars = pending,
        replay = stage.replay ++ bridge))
    } else {
      val scripts = encCnfVacuousBinder(ctx, stage, generalization) match {
        case Right(value) => value
        case Left(reason) => return Left(reason)
      }
      // A vacuous variable never enters the pending prefix. Restore only the
      // formula body, retaining both variable lists and the accumulated proof.
      Out.lp_debug_info(s"CNF step ${ctx.step.id}: restored vacuous binder ${generalization.info.corrChildVar._1}, pending variables ${stage.pendingVars.map(Lifting.liftOlVars).map(_.name)}")
      Out.lp_debug_info(s"CNF vacuous binder script:\n${scripts.map(Renderer.proof(_, RenderOptions(), sig)).mkString("\n")}")
      Right(stage.copy(clause = generalization.before, replay = stage.replay ++ scripts.map(CnfTactic)))
    }
  }

  /** Restore a vacuous binder at its recorded occurrence without introducing
    * an outer variable or an implication bridge.
    */
  private def encCnfVacuousBinder(ctx: CnfContext,
                                 stage: CnfStage,
                                 generalization: CnfTermGeneralization): Either[String, Seq[LpProofScript]] = {
    if (!generalization.vacuous)
      return Left(s"CNF step ${ctx.step.id}: constant-quantifier reconstruction requires a vacuous event")

    // Replace the whole recorded binder by a hole. Its surrounding context
    // also selects the unquantified body in the current after-state; for a
    // negative existential, the negation stays in that surrounding context.
    val context = PatternBuilder.prepareClausePositionPattern(generalization.occurrence.position, ctx.typeVars) match {
      case Right(value) => value
      case Left(reason) => return Left(s"CNF step ${ctx.step.id}: $reason")
    }
    val (ty, universal) = (generalization.info.polarity, context.selectedTerm) match {
      case (QuantUniv, Forall(typ :::> _)) => (typ, true)
      case (QuantExists, Exists(typ :::> _)) => (typ, false)
      case _ => return Left(s"CNF step ${ctx.step.id}: vacuous position does not select the expected quantifier with an explicit predicate abstraction")
    }
    if (ty != generalization.info.corrChildVar._2)
      return Left(s"CNF step ${ctx.step.id}: vacuous quantifier type does not match the recorded variable type")

    // Retain every pending binder around the occurrence, without opening any
    // variables or searching for other occurrences of the selected body.
    val hole = lpTermBuilder.localObj(Name("x"))
    val bodyPattern = context.plug(RewritePattern(hole, hole))
    val prefixedPattern = lpTermBuilder.forallMixed(stage.pendingVars, bodyPattern.LpTerm)
    val pattern = bodyPattern.copy(LpTerm = prefixedPattern)

    // Match the constant proposition in the goal, supplying only its binder
    // type. Reverse the equality to restore the binder, then clean up beta-redexes.
    val rule = if (universal) EqRules.AsTerms.mkForallConst(type2LP(ty, ctx.typeVars))
      else EqRules.AsTerms.mkExistsConst(type2LP(ty, ctx.typeVars))
    Right(Seq(Rewrite(Some(pattern), rule, Side.Left), Try(Simplify(onlyBeta = true))))
  }

  /** Plan forward lifting from the recorded quantifier to the formula root,
    * with one body-relative selector per rewrite, in innermost-first order.
    */
  private def planCnfQuantifierLifting(ctx: CnfContext,
                                      generalization: CnfTermGeneralization): Either[String, Vector[CnfQuantifierMove]] = {
    // The recorded position selects the quantifier itself. Negative
    // existentials need the whole negated existential as their initial focus.
    val position = generalization.occurrence.position
    val focus = generalization.info.polarity match {
      case QuantUniv => position
      case QuantExists =>
        if (!position.pos.seq.lastOption.contains(1))
          return Left(s"CNF step ${ctx.step.id}: negative-existential position must end in negation argument 1")
        position.copy(pos = Position(position.pos.seq.dropRight(1)))
    }

    // Recorded occurrences contain the complete before-formula as one positive
    // literal, even when the original input clause contained several literals.
    val before = position.cl
    if (before.lits.size != 1 || position.litIdx != 0 || position.side != Literal.leftSide ||
        !before.lits.head.polarity || before.lits.head.equational)
      return Left(s"CNF step ${ctx.step.id}: quantifier lifting requires a recorded single positive formula literal")

    // Assumed current producer invariant: clausification visits outer logical
    // binders first and does not descend through ordinary term abstractions
    // or choice predicates. This is not a restriction of Lambdapi rewriting.
    // We also assume the recorded path crosses only conjunctions/disjunctions,
    // apart from the immediate negation of a generalized existential, as this
    // is a direct consequence of the implementation.
    type PatternContext = LpTerm[Level.Obj] => LpTerm[Level.Obj]
    val hole = lpTermBuilder.localObj(Name("x"))

    def visit(currentTerm: Term,
              remainingPath: Position,
              outerContext: PatternContext): Either[String, Vector[CnfQuantifierMove]] = {
      val pattern = RewritePattern(outerContext(hole), hole)
      if (remainingPath == Position.root) {
        // Validate at the endpoint of this single traversal. Negative
        // existentials first become universals at the whole negated site.
        val quantifiedType = (generalization.info.polarity, currentTerm) match {
          case (QuantUniv, Forall(typ :::> _)) => typ
          case (QuantExists, Not(Exists(typ :::> _))) => typ
          case _ => return Left(s"CNF step ${ctx.step.id}: lifting position does not select the expected universal or negated existential with an explicit predicate abstraction")
        }
        if (quantifiedType != generalization.info.corrChildVar._2)
          return Left(s"CNF step ${ctx.step.id}: lifting quantifier type does not match the recorded variable type")

        return Right(generalization.info.polarity match {
          case QuantUniv => Vector.empty
          case QuantExists => Vector(CnfQuantifierMove(Clausification.Terms.notExistsForallNot[Level.Meta], pattern))
        })
      }

      // Extend the selector only along the recorded branch. The lifting law
      // chosen here will later move the universal across this whole connective.
      val (child, childContext, rule): (Term, PatternContext, LpTerm[Level.Meta]) =
        (currentTerm, remainingPath.posHead) match {
          case (left & right, 1) =>
            (left, (h: LpTerm[Level.Obj]) => outerContext(LogicConst.And(h, LpTerm.Wildcard[Level.Obj]())),
              Clausification.Terms.forallAndDistLeft[Level.Meta])
          case (left & right, 2) =>
            (right, (h: LpTerm[Level.Obj]) => outerContext(LogicConst.And(LpTerm.Wildcard[Level.Obj](), h)),
              Clausification.Terms.forallAndDistRight[Level.Meta])
          case (left ||| right, 1) =>
            (left, (h: LpTerm[Level.Obj]) => outerContext(LogicConst.Or(h, LpTerm.Wildcard[Level.Obj]())),
              Clausification.Terms.forallOrDistLeft[Level.Meta])
          case (left ||| right, 2) =>
            (right, (h: LpTerm[Level.Obj]) => outerContext(LogicConst.Or(LpTerm.Wildcard[Level.Obj](), h)),
              Clausification.Terms.forallOrDistRight[Level.Meta])
          case _ => return Left(s"CNF step ${ctx.step.id}: unexpected connective or path component ${remainingPath.posHead} while planning quantifier lifting")
        }

      val innerMoves = visit(child, remainingPath.tail, childContext) match {
        case Right(value) => value
        case Left(reason) => return Left(reason)
      }
      // Inner moves bring the quantifier to the child's root. Append this
      // connective crossing afterwards, so the complete plan runs inside out.
      Right(innerMoves :+ CnfQuantifierMove(rule, pattern))
    }

    visit(before.lits.head.left, focus.pos, h => h)
  }

  /** Follow the recorded path in the before-formula. Validate the quantifier
    * and collect the connectives and siblings needed for pointwise lifting.
    */
  private def planCnfPointwiseGeneralization(ctx: CnfContext,
                                             generalization: CnfTermGeneralization): Either[String, CnfPointwisePlan] = {
    val position = generalization.occurrence.position
    val before = position.cl
    if (before.lits.size != 1 || position.litIdx != 0 || position.side != Literal.leftSide ||
        !before.lits.head.polarity || before.lits.head.equational)
      return Left(s"CNF step ${ctx.step.id}: pointwise lifting requires a recorded single positive formula literal")

    val polarity = generalization.info.polarity
    val path = polarity match {
      case QuantUniv => position.pos.seq
      case QuantExists =>
        // The transformation starts at the whole negated existential.
        if (!position.pos.seq.lastOption.contains(1))
          return Left(s"CNF step ${ctx.step.id}: negative-existential position must end in negation argument 1")
        position.pos.seq.dropRight(1)
    }

    // Prepend each crossing so the proof builder can lift from the leaf outward.
    var current = before.lits.head.left
    var crossings = List.empty[CnfPointwiseCrossing]
    val components = path.iterator
    while (components.hasNext) {
      val component = components.next()
      val (child, crossing) = (current, component) match {
        case (left & right, 1) =>
          (left, CnfPointwiseCrossing(CnfPointwiseAnd, Side.Left, right))
        case (left & right, 2) =>
          (right, CnfPointwiseCrossing(CnfPointwiseAnd, Side.Right, left))
        case (left ||| right, 1) =>
          (left, CnfPointwiseCrossing(CnfPointwiseOr, Side.Left, right))
        case (left ||| right, 2) =>
          (right, CnfPointwiseCrossing(CnfPointwiseOr, Side.Right, left))
        case _ =>
          return Left(s"CNF step ${ctx.step.id}: unexpected connective or path component $component while planning pointwise lifting")
      }
      crossings = crossing :: crossings
      current = child
    }

    val (quantifiedType, predicate) = (polarity, current) match {
      case (QuantUniv, Forall(predicate @ (typ :::> _))) => (typ, predicate)
      case (QuantExists, Not(Exists(predicate @ (typ :::> _)))) => (typ, predicate)
      case _ =>
        return Left(s"CNF step ${ctx.step.id}: pointwise lifting position does not select the expected universal or negated existential with an explicit predicate abstraction")
    }
    if (quantifiedType != generalization.info.corrChildVar._2)
      return Left(s"CNF step ${ctx.step.id}: pointwise lifting quantifier type does not match the recorded variable type")

    Right(CnfPointwisePlan(CnfPointwiseLeaf(polarity, quantifiedType, predicate), crossings.toVector))
  }

  /** Lift the leaf proof through its enclosing connectives, grouping
    * right-associated runs, and apply it to the instantiated premise.
    */
  private def buildCnfPointwiseProof(plan: CnfPointwisePlan,
                                     generalizedVariable: LpTerm[Level.Obj],
                                     premiseProof: LpTerm[Level.Meta],
                                     variableMap: Map[Int, String],
                                     typeVars: TypeVariableContext,
                                     leafHypothesisName: Name): LpTerm[Level.Meta] = {
    val leaf = plan.leaf
    val quantifier = leaf.polarity match {
      case QuantUniv => Forall(leaf.predicate)
      case QuantExists => Exists(leaf.predicate)
    }
    // Quantifier translation preserves the outer predicate lambda and uses
    // the normal reductions inside its body.
    val quantified = term2LP(quantifier, variableMap, typeVars = typeVars)
    val predicate = quantified match {
      case LpTerm.App(_, Seq(Arg.Explicit(abstraction @ LpTerm.Lam(_, _)))) => abstraction
      case _ => throw new IllegalStateException("Expected an encoded CNF quantifier with a predicate abstraction")
    }
    // the "after" state needed to instantiate the lifting lemmas
    val atX = lpTermBuilder.betaApply(predicate, Seq(Arg.Explicit(generalizedVariable)))

    // Construct the proof showing that the quantified term proofs the instance with the generalized variable, and the before and
    //  after versions of the leaf
    val variableArg = Arg.Explicit(LpTerm.Obj(generalizedVariable))
    // hypothesis is the given reference to the name of the variable used in the abstraction over the leaf representing the
    //  quantifier being generalised.
    val hypothesis = LpTerm.Var[Level.Meta](leafHypothesisName, None)
    val (leafBefore, leafAfter, leafProof) = leaf.polarity match {
      case QuantUniv =>
        (quantified, atX, LpTerm.App[Level.Meta](hypothesis, Seq(variableArg)))
      case QuantExists =>
        val proof = LpTerm.App[Level.Meta](ND.Terms.notExists[Level.Meta],
          Seq(Arg.ImplicitTypeArg(type2LP(leaf.quantifiedType, typeVars)), Arg.Explicit(LpTerm.Obj(predicate)),
            Arg.Explicit(hypothesis), variableArg))
        (LogicConst.Not(quantified), LogicConst.Not(atX), proof)
    }
    var before = leafBefore
    var after = leafAfter
    // proof of the implication of instance from the quantified leaf
    var transform: LpTerm[Level.Meta] =
      LpTerm.Lam(leafHypothesisName -> Some(LpType.Prf(leafBefore)), leafProof)

    // traversal of individual crossings
    val crossings = plan.crossings.iterator.buffered
    while (crossings.hasNext) {
      val next = crossings.next()
      val sibling = term2LP(next.sibling, variableMap, typeVars = typeVars)
      val (initialOperands, initialIndex) = next.side match {
        case Side.Left => (List(before, sibling), 0)
        case Side.Right => (List(sibling, before), 1)
      }
      // Use n-ary meta theorems to pull quantifiers out of more deeply nested conjunctions/ disjunctions
      // Each additional right crossing prepends a sibling while keeping the
      // formula's bracketing and the selected operand's identity.
      var operands = initialOperands
      var index = initialIndex
      while (crossings.hasNext && crossings.head.connective == next.connective && crossings.head.side == Side.Right) {
        operands = term2LP(crossings.next().sibling, variableMap, typeVars = typeVars) :: operands
        index += 1
      }
      val group = operands.toVector

      import MetaTheorems.MLTerms._
      if (group.size == 2) {
        // use plain stepwise versions for isolated steps
        val lemma = (next.connective, next.side) match {
          case (CnfPointwiseAnd, Side.Left) => mapAndLeft
          case (CnfPointwiseAnd, Side.Right) => mapAndRight
          case (CnfPointwiseOr, Side.Left) => mapOrLeft
          case (CnfPointwiseOr, Side.Right) => mapOrRight
        }
        transform = LpTerm.App[Level.Meta](lemma,
          Seq(Arg.Implicit(LpTerm.Obj(sibling)), Arg.Implicit(LpTerm.Obj(before)),
            Arg.Implicit(LpTerm.Obj(after)), Arg.Explicit(transform)))
      } else {
        // use n-ary versions for larger groups
        val lemma = next.connective match {
          case CnfPointwiseAnd => conjTransform
          case CnfPointwiseOr => disjTransform
        }
        transform = LpTerm.App[Level.Meta](lemma,
          Seq(Arg.Implicit(LpTerm.Obj(after)), Arg.Explicit(LpTerm.Obj(LpTerm.LpList(group))),
            Arg.Explicit(LpTerm.LpInt[Level.Meta](index)), Arg.Explicit(transform)))
      }

      val rebuild: Seq[LpTerm[Level.Obj]] => LpTerm[Level.Obj] = next.connective match {
        case CnfPointwiseAnd => nAry.conjunction
        case CnfPointwiseOr => nAry.disjunction
      }
      before = rebuild(group)
      after = rebuild(group.updated(index, after))
    }

    LpTerm.App[Level.Meta](transform, Seq(Arg.Explicit(premiseProof)))
  }

  /** Record the implication bridge for a whole non-vacuous generalization,
    * keeping the remaining generalized variables bound.
    */
  private def encCnfGeneralizationBridge(ctx: CnfContext,
                                         stage: CnfStage,
                                         generalization: CnfTermGeneralization,
                                         plan: CnfGeneralizationPlan,
                                         sig: LpSig,
                                         useTypedIntroduction: Boolean): CnfBridge = {
    // The orchestrator has validated the non-vacuous innermost variable.
    val pendingBinders = stage.pendingVars
    val remainingBinders = pendingBinders.dropRight(1)

    // Before has its binder at the original site; After has the corresponding
    // free variable, which stays innermost in the consequent's pending prefix.
    val antecedent = lpTermBuilder.forallMixed(remainingBinders, generalization.before.term)
    val consequent = lpTermBuilder.forallMixed(pendingBinders, generalization.after.term)

    val taken = cnfBridgeTakenNames(ctx, stage)
    val (bridgeName, hypothesisName) = cnfBridgeNames(ctx, "generalization", taken)
    val hypothesis = lpTermBuilder.localObj(hypothesisName)
    val assumeHypothesis = Assume(Seq(hypothesisName))

    val bridgeBody: Seq[LpProofScript] = plan match {
      case CnfRewritePlan(moves) =>
        // Keep the pending prefix bound and rewrite only the antecedent.
        val rewrites = moves.flatMap { move =>
          val prefixedPattern = move.pattern.copy(LpTerm = lpTermBuilder.forallMixed(remainingBinders, move.pattern.LpTerm))
          val pattern = PatternBuilder.embedPatternInImp(prefixedPattern, Side.Left)
          Seq(Rewrite(Some(pattern), move.rule), Try(Simplify(onlyBeta = true)))
        }
        rewrites ++ Seq(assumeHypothesis, Refine(proofTermAsTacticArg(hypothesis)))

      case pointwise: CnfPointwisePlan =>
        val introduction = encClauseVariableIntroduction(pendingBinders.map(Lifting.liftOlVars),
          generalization.after.term, useTypedIntroduction, sig)
        // The premise quantifies over the earlier pending variables. The
        // last binder is used inside the pointwise transformation.
        val premise = applyProofToBinders(hypothesis, remainingBinders)
        val leafHypothesis = Name(LpSig.freshIfNeeded("leafHyp", taken + bridgeName.value + hypothesisName.value))
        val (id, typ) = generalization.info.corrChildVar
        val generalizedVariable = var2Lp(id, typ, ctx.variableMap, ctx.typeVars)
        val proof = buildCnfPointwiseProof(pointwise, generalizedVariable, proofTermAsTacticArg(premise),
          ctx.variableMap, ctx.typeVars, leafHypothesis)
        Seq(assumeHypothesis) ++ introduction :+ Refine(proof)
    }
    val bridge = CnfBridge(bridgeName, LogicConst.Imp(antecedent, consequent), bridgeBody.map(Left(_)),
      cnfBridgeParameters(ctx, stage, generalization.before, generalization.after),
      "generalization", stage.pendingVars.size)
    Out.lp_debug_info(s"CNF step ${ctx.step.id}: generalization bridge ${bridgeName.value}, remaining pending variables ${remainingBinders.map(Lifting.liftOlVars).map(_.name)}")
    Out.lp_debug_info(s"CNF generalization bridge script:\n${localCnfBridgeScripts(bridge).map(Renderer.proof(_, RenderOptions(), sig)).mkString("\n")}")
    bridge
  }

  /** Check that replay reached the parent with no pending generalized variables,
    * then apply its resolved proof to the introduced parameters. The returned
    * closing fragment is appended to the accumulated stage script by encCnf.
    */
  private def encCnfParent(ctx: CnfContext,
                           stage: CnfStage): Either[String, Seq[LpProofScript]] = {
    if (stage.pendingVars.nonEmpty)
      return Left(s"CNF step ${ctx.step.id}: generalized variables remain pending at parent application")
    if (stage.clause.term != ctx.encParent.term)
      return Left(s"CNF step ${ctx.step.id}: reconstruction has not reached the parent body")

    // Supply types before dependent terms, using the same specialization as
    // the reconstructed bodies. Only introduced ordinary terms are available;
    // pending child variables must not become arguments to the parent proof.
    val parentClause = ctx.step.annotation.parents.head.cl
    val parent = SubstitutionEncoding.instantiateClauseProof(parentClause, ctx.step.cl,
      ctx.variableMap, ctx.parentProof, typeContext = Some(ctx.typeVars),
      availableTermVars = Some(stage.introducedVars))
    Out.lp_debug_info(s"CNF step ${ctx.step.id}: closing with parent ${ctx.parentProof}, available variables ${stage.introducedVars.map(_._1)}")
    Right(Seq(Refine(proofTermAsTacticArg(parent))))
  }

  /** Validate the monomorphic source step and translate its parent and child once.
    * Preserve the parent's structure for later position analysis and include
    * recorded definition parameters in the shared variable-name map.
    */
  private def initSkolemContext(step: ClauseProxy,
                                parentProofs: Seq[LpTerm[Level.Obj]],
                                sig: LpSig,
                                useTypedIntroduction: Boolean): Either[String, SkolemContext] = {
    val parents = step.annotation.parents
    if (step.annotation.fromRule != CnfSkolem || parents.size != 2 || parentProofs.size != 2)
      return Left(s"Skolemization step ${step.id}: expected a term-Skolemization with a formula parent, a definition parent, and two resolved proofs")

    val skolemInfo = step.furtherInfo.cnfInfo.addInfoQuants match {
      case Seq(info: SkolemStep) => info
      case _ => return Left(s"Skolemization step ${step.id}: expected exactly one term-Skolem record")
    }
    val parent = parents.head.cl
    val definition = parents(1)

    val position = skolemInfo.position match {
      case Some(value) => value
      case None => return Left(s"Skolemization step ${step.id}: missing quantifier position")
    }
    if (position.cl != parent || !parent.lits.isDefinedAt(position.litIdx) ||
        (!parent.lits(position.litIdx).equational && position.side == Literal.rightSide))
      return Left(s"Skolemization step ${step.id}: quantifier position does not address a side of the formula parent")

    if (!sig.orig.allUserConstants.contains(skolemInfo.sko))
      return Left(s"Skolemization step ${step.id}: unknown Skolem symbol")
    val symbol = sig.orig(skolemInfo.sko)
    if (!isPropSet(Signature.PropSkolemConstant, symbol.flag) || !symbol.hasDefn)
      return Left(s"Skolemization step ${step.id}: expected a Skolem symbol with a stored definition")
    val (typeArity, _) = leo.modules.output.ToTHF.collectForallTys(0, symbol._ty)
    if (skolemInfo.ftVs.size != typeArity || skolemInfo.ftVs.distinct.size != typeArity)
      return Left(s"Skolemization step ${step.id}: recorded type parameters do not match the Skolem type scheme")

    val matchesDefinition = (definition.role, definition.annotation, definition.cl.lits) match {
      case (Role_Definition, ClauseAnnotation.FromSystem("definition", _, _), Seq(literal))
        if literal.equational && literal.polarity =>
        Term.Symbol.unapply(literal.left).contains(skolemInfo.sko) && literal.right == symbol._defn
      case _ => false
    }
    if (!matchesDefinition)
      return Left(s"Skolemization step ${step.id}: definition parent does not match the recorded Skolem symbol and definition")
    val definitionProof = LpTerm.Const[Level.Obj](SymRef.LP(nameSkDef(skolemInfo.sko, sig.orig)))
    if (parentProofs(1) != definitionProof)
      return Left(s"Skolemization step ${step.id}: definition parent must resolve to its declared pointwise equality")

    // The quantifier's type may disappear even when its predicate survives.
    // Use the child's type map for the formula, Skolem equality and pattern.
    val typeVars = TypeVariableContext.forClause(step.cl)
    val (variableMap, encoded) = lpClauseInst.apply_to_set(
      Seq(parent, step.cl), skolemInfo.fVs, suppressReductionAt = Set(0), typeVars = typeVars)
    val variableIntroduction = encClauseVariableIntroduction(
      encoded(1), useLetBasedIntroduction = useTypedIntroduction, sig = sig)
    val ctx = SkolemContext(step, parent, parentProofs.head, parentProofs(1),
      encoded.head, encoded(1), variableMap, skolemInfo, position, variableIntroduction, typeVars)
    Out.lp_debug_info(s"Skolemization step ${step.id}: formula parent ${parents.head.id}, definition parent ${definition.id}, position ${position.pretty}")
    Out.lp_debug_info(s"Skolemization translated parent: ${ctx.encParent.term}")
    Out.lp_debug_info(s"Skolemization translated child: ${ctx.encChild.term}")
    Right(ctx)
  }

  /** encSkolem — Outline of the encoded proof
    *
    * Let C[·] be the surrounding formula context, P : a → o the predicate,
    * and k u the Skolem symbol applied to its dependency parameters.
    * The formula parent and child have one of these shapes:
    *
    *   Existential:        C[∃ P]  → C[P(k u)]
    *   Negative universal: C[¬∀ P] → C[¬P(k u)]
    *
    * The pointwise definition k_def u proves k u = choice, where
    * choice is ε [a] P or ε [a] (λ x, ¬P x), respectively.
    * Let Q be the selected quantified subformula and R its choice instance,
    * with the outer predicate application beta-reduced.
    *
    * Abstract proof structure in Lambdapi:
    *
    *   introduce childVariables (assume or typed-hole refinement);
    *   repeat rewrite (k_def dependencyArguments);
    *   have skolemEq : π (Q = R)
    *     { refine (skolemTheorem a P); };
    *   rewrite left .[x in C[x]] skolemEq;
    *   refine (formulaParent parentArguments);
    *
    * skolemTheorem is ∃_skolem or ∀_skolem. Dependency and parent arguments
    * use the available child variables, with witnesses for absent variables.
    *
    * @return encoded proof script or an explanatory NotEncodable result
    */
  def encSkolem(step: ClauseProxy,
                parentProofs: Seq[LpTerm[Level.Obj]],
                sig: LpSig,
                useTypedIntroduction: Boolean = false): EncodeResult = {
    val result = for {
      // Validate the source step and translate both clauses with shared variable names.
      ctx <- initSkolemContext(step, parentProofs, sig, useTypedIntroduction)
      // Recover the normalized predicate and the pattern selecting its quantified subformula.
      site <- analyseSkolemPosition(ctx)
      // Generate repeated definition unfolding for every Skolem occurrence in the child goal.
      unfolding <- encSkolemDefinitionRewrite(ctx)
      // Prove the normalized Skolem equality and rewrite backwards to recover the parent formula.
      folding <- encSkolemQuantifierRewrite(ctx, site)
    } yield {
      // Apply the formula-parent proof to child variables, supplying witnesses where variables disappeared.
      val parent = SubstitutionEncoding.instantiateClauseProof(
        ctx.parent, ctx.step.cl, ctx.variableMap, ctx.parentProof)
      // Introduce the child's variables, perform both rewrites, and close with the instantiated parent.
      ctx.variableIntroduction ++ unfolding ++ folding ++ Seq(Refine(proofTermAsTacticArg(parent)))
    }
    result match {
      case Left(reason) => NotEncodable(reason)
      case Right(scripts) => Encoded(scripts)
    }
  }

  /** Locate the recorded parent quantifier, check its kind against the polarity,
    * and translate its type and predicate in the context's variable map.
    * Construct the surrounding pattern, including negation for a negative universal.
    *
    * Assumed invariant of the current clausification implementation: the selected
    * quantifier is not below an enclosing term abstraction. CoreCNF eliminates
    * outer quantifiers before processing their bodies and does not descend into
    * ordinary lambdas or choice bindings. Dependencies on former outer binders
    * are therefore clause variables or Skolem terms, so translating the complete
    * predicate with variableMap needs no additional enclosing-binder environment.
    */
  private def analyseSkolemPosition(ctx: SkolemContext): Either[String, SkolemSite] = {
    // in case of negated universal, the pattern must target the term including the negation
    //  -> adapt the pattern accordingly
    val focus = ctx.skolemInfo.polarity match {
      case QuantExists => ctx.position
      case QuantUniv =>
        if (!ctx.position.pos.seq.lastOption.contains(1))
          return Left(s"Skolemization step ${ctx.step.id}: negative-universal position must end in negation argument 1")
        ctx.position.copy(pos = Position(ctx.position.pos.seq.dropRight(1)))
    }

    // Generate the pattern targeting the skolemized term
    PatternBuilder.prepareClausePositionPattern(focus, ctx.typeVars)
      .left.map(reason => s"Skolemization step ${ctx.step.id}: $reason")
      .flatMap { context =>
        // Locate the quantifier before encoding its predicate.
        val binder: Either[String, (Type, Term)] = (ctx.skolemInfo.polarity, context.selectedTerm) match {
          case (QuantExists, quantifier @ Exists(ty :::> _)) => Right((ty, quantifier))
          case (QuantUniv, Not(quantifier @ Forall(ty :::> _))) => Right((ty, quantifier))
          case _ => Left(s"Skolemization step ${ctx.step.id}: recorded position does not select the expected existential or negated universal with an explicit predicate abstraction")
        }
        binder.flatMap { case (ty, quantifier) =>
          // Normal quantifier encoding preserves the predicate's outer lambda
          // while reducing its body to match the child and Skolem definition.
          term2LP(quantifier, ctx.variableMap, typeVars = ctx.typeVars) match {
            case LpTerm.App(_, Seq(Arg.Explicit(predicate @ LpTerm.Lam(_, _)))) =>
              val hole = LpTerm.Const[Level.Obj](SymRef.LP(QName.local("x")))
              Right(SkolemSite(type2LP(ty, ctx.typeVars), predicate, context.plug(RewritePattern(hole, hole))))
            case _ => Left(s"Skolemization step ${ctx.step.id}: expected an encoded quantifier with a predicate abstraction")
          }
        }
      }
  }

  /** Apply the pointwise definition to the recorded fVs in order, then generate
    * a repeated forward rewrite to unfold every Skolem occurrence in the goal.
    * Parameters absent from the child are instantiated with witnesses.
    */
  private def encSkolemDefinitionRewrite(ctx: SkolemContext): Either[String, Seq[LpProofScript]] = {
    val definition = SubstitutionEncoding.instantiatePointwiseProof(
      ctx.skolemInfo.fVs, ctx.skolemInfo.ftVs, ctx.step.cl, ctx.variableMap, ctx.definitionProof)
    Right(Seq(Repeat(Rewrite(None, proofTermAsTacticArg(definition), Side.Right))))
  }

  /** Instantiate the existential or negative-universal Skolemization lemma with
    * the site's type and predicate. Expose its beta-reduced right-hand side in a
    * proved local equality before matching it in the backward patterned rewrite.
    */
  private def encSkolemQuantifierRewrite(ctx: SkolemContext, site: SkolemSite): Either[String, Seq[LpProofScript]] = {
    val (binder, body) = site.predicate match {
      case LpTerm.Lam(binding, value) => (binding, value)
      case _ => return Left(s"Skolemization step ${ctx.step.id}: expected an encoded predicate abstraction")
    }
    val (instance, quantified, choicePredicate) = ctx.skolemInfo.polarity match {
      case QuantExists =>
        (Clausification.Inst.skolemExists(site.quantifiedType, site.predicate),
          lpTermBuilder.app(LogicConst.cEx, Seq(site.predicate)), site.predicate)
      case QuantUniv =>
        (Clausification.Inst.skolemNotForall(site.quantifiedType, site.predicate),
          LogicConst.Not(lpTermBuilder.app(LogicConst.cAll, Seq(site.predicate))),
          LpTerm.Lam[Level.Obj](binder, LogicConst.Not(body)))
    }
    // Fix epsilon's type explicitly so inference does not introduce a
    // convertible dependent-arrow type that the rewrite matcher cannot match.
    val choice = LpTerm.App[Level.Obj](LogicConst.cCh,
      Seq(Arg.ImplicitTypeArg(site.quantifiedType), Arg.Explicit(choicePredicate)))
    val instantiatedBody = lpTermBuilder.betaApply(site.predicate, Seq(Arg.Explicit(choice)))
    val skolemized = ctx.skolemInfo.polarity match {
      case QuantExists => instantiatedBody
      case QuantUniv => LogicConst.Not(instantiatedBody)
    }
    val equalityName = Name(s"skolemEq_${ctx.step.id}")
    val equalityType = LpType.Prf(LogicConst.Eq(HolBaseTypes.O, quantified, skolemized))
    Right(Seq(
      Have(equalityName, equalityType, Seq(Left(Refine(proofTermAsTacticArg(instance))))),
      Rewrite(Some(site.pattern), proofTermAsTacticArg(lpTermBuilder.localObj(equalityName)), Side.Left)))
  }

  /** encCnfConj — Outline of the encoded proof
    *
    * From a parent C₀ ∧ (C₁ ∧ ... ∧ Cₙ₋₁), derive the selected clause Cᵢ:
    *
    *   introduce childVariables (assume or typed-hole refinement);
    *   refine (∧ₑₙ i [_, ..., Cᵢ, ..., _] ⊤ᵢ (parent parentArguments));
    *
    * Variables absent from the child are instantiated with witnesses.
    * The recorded count and index refer to the original conjunction, including
    * duplicate conjuncts, even when duplicate output clauses were eliminated.
    */
  def encCnfConj(step: ClauseProxy,
                 parentProofs: Seq[LpTerm[Level.Obj]],
                 sig: LpSig,
                 useTypedIntroduction: Boolean = false): EncodeResult = {
    // Validate the selection and prepare translations and child-variable introduction.
    initCnfConjContext(step, parentProofs, sig, useTypedIntroduction) match {
      case Left(reason) => NotEncodable(reason)
      case Right(ctx) =>
        // Introduce the child's variables and close with conjunction elimination.
        Encoded(ctx.variableIntroduction :+ encConjunctSelection(ctx))
    }
  }

  /** Validate all source metadata and the selected conjunct, then prepare its variable context. */
  private def initCnfConjContext(step: ClauseProxy,
                                 parentProofs: Seq[LpTerm[Level.Obj]],
                                 sig: LpSig,
                                 useTypedIntroduction: Boolean): Either[String, CnfConjContext] = {
    val parents = step.annotation.parents
    if (step.annotation.fromRule != CnfConj || parents.size != 1 || parentProofs.size != 1)
      return Left(s"CNF conjunction step ${step.id}: expected one conjunction parent and one resolved proof")
    val info = step.furtherInfo.cnfConjInfo match {
      case Some(value) => value
      case None => return Left(s"CNF conjunction step ${step.id}: missing conjunction-selection metadata")
    }
    if (info.numOfClauses < 2 || info.idxInConj < 0 || info.idxInConj >= info.numOfClauses)
      return Left(s"CNF conjunction step ${step.id}: invalid index ${info.idxInConj} for ${info.numOfClauses} conjuncts")
    val parent = parents.head.cl
    parent.lits match {
      case Seq(literal) if literal.polarity && !literal.equational => ()
      case _ => return Left(s"CNF conjunction step ${step.id}: expected one positive non-equational parent literal")
    }

    // Translate both clauses normally, retaining a shared name for each clause variable.
    val (variableMap, encoded) = lpClauseInst.apply_to_set(Seq(parent, step.cl), Seq.empty,
      typeVars = TypeVariableContext.forClause(step.cl))
    val encParent = encoded.head
    val encChild = encoded(1)

    // Follow the right-nested conjunction spine using the recorded, pre-deduplication count.
    var remaining = encParent.term
    var selected = Option.empty[LpTerm[Level.Obj]]
    var index = 0
    while (index < info.numOfClauses - 1) {
      remaining match {
        case LogicConst.And(head, tail) =>
          if (index == info.idxInConj) selected = Some(head)
          remaining = tail
        case _ => return Left(s"CNF conjunction step ${step.id}: parent does not have the recorded right-nested conjunction shape")
      }
      index += 1
    }
    if (LogicConst.And.unapply(remaining).nonEmpty)
      return Left(s"CNF conjunction step ${step.id}: parent has more conjuncts than recorded")
    if (info.idxInConj == index) selected = Some(remaining)
    if (!selected.contains(encChild.term))
      return Left(s"CNF conjunction step ${step.id}: selected conjunct does not match the child clause")

    val variableIntroduction = encClauseVariableIntroduction(
      encChild, useLetBasedIntroduction = useTypedIntroduction, sig = sig)
    Right(CnfConjContext(parent, step.cl, parentProofs.head,
      encChild, variableMap, info.idxInConj, info.numOfClauses, variableIntroduction))
  }

  /** Instantiate the parent and select the child using the central conjunction-elimination theorem. */
  private def encConjunctSelection(ctx: CnfConjContext): LpProofScript = {
    // Instantiate disappearing parent variables with witnesses; infer sibling conjuncts from the parent proof.
    val parentProof = SubstitutionEncoding.instantiateClauseProof(
      ctx.parent, ctx.child, ctx.variableMap, ctx.parentProof)
    val conjuncts = Seq.fill[LpTerm[Level.Obj]](ctx.clauseCount)(LpTerm.Wildcard[Level.Obj]())
      .updated(ctx.clauseIndex, ctx.encChild.term)
    val selection = MetaTheorems.Inst.selectConjunct(conjuncts, ctx.clauseIndex, parentProof)
    Refine(proofTermAsTacticArg(selection))
  }
}
