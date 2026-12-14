package leo.modules.output.LPoutput

import leo.{Configuration, Out, modules}
import leo.datastructures.Term.{Integer, Rational, Real}
import leo.datastructures.{ClauseAnnotation, ClauseProxy, Kind, Role_Axiom, Role_Conjecture, Role_Definition, Role_NegConjecture, Signature, Subst, Term, isPropSet}
import leo.modules.HOLSignature.TyForall
import leo.modules.output.LPoutput.DetUniSimpEncoding.encodeDetUniSimp
import leo.modules.output.LPoutput.LpLibs.ND.Terms
import leo.modules.prover.LocalState
import leo.modules.{numbersInProof, orderedUserSignature, saturatedUserSignature, symbolsInProof, typeSymbolsInProof}
import leo.modules.output.LPoutput.OldLpDatastructures.Encodings._
import leo.modules.output.LPoutput.OldLpDatastructures.LPSignature.lpDne
import leo.modules.output.LPoutput.ClausificationEncoding.{encCnf, encCnfConj, encSkolem, useReflectiveCnfBooleanBridges}
import leo.modules.output.LPoutput.OldLpDatastructures.lpDatastructures._
import leo.modules.output.LPoutput.ModularProofEncoding._
import leo.modules.output.LPoutput.NewLpDatastructures.LpTerm.{Obj, Wildcard}
import leo.modules.output.LPoutput.NewLpDatastructures.LpType.{El, LpSet}
import leo.modules.output.LPoutput.NewLpDatastructures.Stmt.Opaque
import leo.modules.output.LPoutput.NewLpDatastructures.nameGeneration.{nameInt, nameRational, nameReal}

import java.nio.file.{Files, Path, Paths, StandardOpenOption}
import java.nio.charset.StandardCharsets
import java.util.concurrent.TimeUnit
import scala.collection.mutable
import leo.modules.output.LPoutput.NewLpDatastructures.{Arg, ClauseEncoding, DefEncoding, HolBaseTypes, Level, LogicConst, LpProofScript, LpSig, LpTerm, LpType, Name, Prefix, QName, RenderOptions, Renderer, Stmt, SymRef, TermEncoding, TypeEncoding, tptpConstMappings}
import leo.modules.output.LPoutput.UnificationEncoding.encodePatternUni
import leo.modules.output.LPoutput.PreUniVerification.encodePreUni

/**
  * Generation of the various files making up the Lambdapi encoding
  *
  * @author Melanie Taprogge
  */

object LPoutput {

  val outputSingleFile = false

  // Provisional threshold shared by explicit printing and typed variable introduction.
  private val explicitTypesVariableThreshold = 50
  private val defaultStandaloneSubproofThreshold = 15

  private final case class ReplaySupport(
    typeSubstitution: Boolean = false,
    implicitTypeVariables: Boolean = false,
    explicitTypeQuantification: Boolean = false,
    polymorphicSymbols: Boolean = false
  )

  private val monomorphicReplay = ReplaySupport()
  private val carryTypes = ReplaySupport(implicitTypeVariables = true, polymorphicSymbols = true)
  private val replayTypeSubstitution = carryTypes.copy(typeSubstitution = true)

  private def useLargeContextEncoding(variableCount: Int, gdvMode: Boolean): Boolean =
    !gdvMode && variableCount >= explicitTypesVariableThreshold

  val permlibFile = "MetaTheorems"
  val calcRuleLibFile = "EPrules"
  val leoSimpTacticFile = "UserTactic"
  val tptpArithmeticFile = "TptpArithmatic"
  val nameLeoIIILPlib = "Leo-III-lambdapi-lib"
  val nameProofFile = "encodedProof"
  private val nameAuxiliaryFile = "Auxiliary"
  val nameSignatureFile = "Signature"
  val abbreviationSignatureFileNoDot = "S"
  val abbreviationSignatureFile = if (outputSingleFile) "" else abbreviationSignatureFileNoDot + "."
  val nameFormulaeFile = "Formulae"
  val abbreviationFormulaeFileNoDot = "F"
  val abbreviationFormulaeFile = if (outputSingleFile) "" else abbreviationFormulaeFileNoDot + "."

  val setBuiltins = true

  val applyAllDefsTacName0 = "applyAllDefinitions"

  val permLibStr: String = f"${nameLeoIIILPlib}.${permlibFile}"
  val simpTacLibStr = f"${nameLeoIIILPlib}.${leoSimpTacticFile}"
  val tptpArithmeticLibStr = f"${nameLeoIIILPlib}.${tptpArithmeticFile}"
  val calcRuleLibStr = f"${nameLeoIIILPlib}.${calcRuleLibFile}"
  private def cnfReflectionImport: String =
    if (useReflectiveCnfBooleanBridges) s"require open $nameLeoIIILPlib.CNF;\n" else ""

  val gdvRequireOpenLine: String =
    s"require open $calcRuleLibStr $permLibStr $simpTacLibStr $tptpArithmeticLibStr Stdlib.Epsilon Stdlib.Disj Stdlib.Conj Stdlib.String;"

  final class lpProofObject {
    var etaExpFlag: Boolean = true
    var defRuleDefined: Boolean = false
  }

  final class lpProofStepInfo (val identicalSteps: mutable.HashMap[Long, QName] = mutable.HashMap.empty,
                               val additionalDefinedSymbols: Set[Signature.Key] = Set.empty) //todo: remove additionalDefinedSymbols

  /** A source step's proof, before assembly chooses its declaration wrapper. */
  final case class EncodedProofStep(source: ClauseProxy,
                                    name: Name,
                                    ty: LpType,
                                    body: LpProofScript.Body,
                                    comment: LpProofScript.Comment,
                                    admittedWholesale: Boolean,
                                    auxiliaryLemmas: Seq[Stmt.Definition] = Seq.empty,
                                    cnfBridges: Seq[ClausificationEncoding.BridgeInfo] = Seq.empty) {
    /** Number of clause term variables, excluding binders inside formulas. */
    def variableCount: Int = source.cl.implicitlyBound.size
  }

  final case class ProofStepCounts(total: Int, admitted: Int)

  /** Package a legacy script fragment through the common step-result builder.
    * A fragment may itself be an entire legacy `lpProofScript`.
    */
  def toProofStepOld(step: ClauseProxy, encStep: LpType, ruleName: String, proofTerm: lpProofScriptStep, notEncoded: Option[String]): Option[EncodedProofStep] = {
    toProofStepOld(step, encStep, ruleName, Right(proofTerm), notEncoded)
  }

  /** Build a proof-step result without choosing its surrounding declaration.
    *
    * @param step original source node, retaining its identity, parents, and metadata
    * @param encStep encoded child type, including the clause's variable binders
    * @param ruleName rule label used in the generated diagnostic comment
    * @param proofTerm either a sequence of new tactics (`Left`) or a legacy fragment (`Right`)
    * @param notEncoded an unsupported-case reason; when present, replace the supplied
    *                   script with an explicit `admit` and retain the reason in the comment
    * @return an emitted step record; equivalent-step elision is handled by `step2LP`
    */
  def toProofStepOld(step: ClauseProxy, encStep: LpType, ruleName: String, proofTerm: Either[Seq[LpProofScript], lpProofScriptStep], notEncoded: Option[String]): Option[EncodedProofStep] = {
    val (body, comment) = notEncoded match {
      case Some(reason) =>
        // Preserve an unsupported occurrence visibly, rather than using a partial script.
        Out.lp_debug_info(s"Not encoded yet ($reason)\n")
        (Seq(Left(LpProofScript.Admit)), LpProofScript.Comment(s"Unencoded step ($ruleName): " + reason))
      case None =>
        Out.lp_debug_info(s"Encoding finished!\n")
        // Keep the scripts structured; legacy fragments retain their own nested tactics.
        val scripts: LpProofScript.Body = proofTerm match {
          case Left(newScript) => newScript.map(Left(_))
          case Right(oldScript) => Seq(Right(oldScript))
        }
        (scripts, LpProofScript.Comment(ruleName))
    }
    // Assembly later chooses a local Have for GDV or a standalone package lemma.
    Some(EncodedProofStep(step, nameStep_new(step.id).local, encStep, body, comment,
      admittedWholesale = notEncoded.isDefined))
  }

  /** Legacy-script overload of `toProofStep`, sharing the same diagnostics and
    * unsupported-case handling as `toProofStepOld`.
    */
  def toProofStep(step: ClauseProxy, encStep: LpType, ruleName: String, proofTerm: lpProofScriptStep, notEncoded: Option[String]): Option[EncodedProofStep] = {
    toProofStepOld(step, encStep, ruleName, Right(proofTerm), notEncoded)
  }

  /** Accept a single new tactic or a legacy fragment and build the same step record.
    * Only the input shape differs from `toProofStepOld`; proof content, source
    * provenance, and unsupported-case handling pass through unchanged.
    */
  def toProofStep(step: ClauseProxy, encStep: LpType, ruleName: String, proofTerm: Either[LpProofScript, lpProofScriptStep], notEncoded: Option[String]): Option[EncodedProofStep] = {
    // Lift a single new tactic into the sequence expected by the common builder.
    val scripts: Either[Seq[LpProofScript], lpProofScriptStep] = proofTerm match {
      case Left(script) => Left(Seq(script))
      case Right(script) => Right(script)
    }
    toProofStepOld(step, encStep, ruleName, scripts, notEncoded)
  }

  def identifySteps(cl: ClauseProxy, identicalSteps: mutable.HashMap[Long, lpConstantTerm], sig:LpSig, encStep: lpClause): (Boolean, mutable.HashMap[Long, lpConstantTerm]) = {
    var encodeStep = false
    cl.annotation.parents foreach { parent =>
      val encParent = clause2LP(parent.cl, Set.empty, sig.orig)._1
      if (encParent == encStep) {
        if (identicalSteps.contains(cl.id)) {
          if (identicalSteps(cl.id) != nameStep(parent.id)) {
            throw new Exception(s"step $cl.id ($encStep) is equivalent to two parents: ${cl.id}, ${parent.id} ")
          }
        }
        if (identicalSteps.contains(parent.id)) {
          // in this case we already have the parent as a key and want to map the new child to the parents parent
          val exVal = identicalSteps(parent.id)
          identicalSteps.update(cl.id, exVal)
        } else {
          // in this case we just want to link the child to the parent
          val exVal = nameStep(parent.id)
          identicalSteps.update(cl.id, exVal)
        }
      } else encodeStep = true
    }
    (encodeStep, identicalSteps)
  }

  def identifySteps_new(cl: ClauseProxy, identicalSteps: mutable.HashMap[Long, QName],
                        encStep: NewLpDatastructures.lpClauseInst,
                        compareParent: ClauseProxy => Boolean = _ => true): (Boolean, mutable.HashMap[Long, QName]) = {
    val parents = cl.annotation.parents
    val matchingParent = parents.find { parent =>
      compareParent(parent) && ClauseEncoding.clause2LP(parent.cl).asMl == encStep.asMl
    }
    matchingParent match {
      case Some(parent) =>
        val proofName = identicalSteps.getOrElse(parent.id, nameStep_new(parent.id))
        Out.lp_debug_info(s"identical step ${cl.id} uses proof ${proofName} of parent ${parent.id}")
        identicalSteps.update(cl.id, proofName)
        (false, identicalSteps)
      case None =>
        (parents.nonEmpty, identicalSteps)
    }
  }

  /** Construct source proof references after alias resolution.
    * Registered derived lemmas uniformly take the negated-conjecture proof
    * when present; this does not analyse whether an individual step uses it.
    */
  final case class ProofReferences(negConjRef: Option[(QName, Name)] = None,
                                   derivedSteps: Set[QName] = Set.empty) {
    def proof(name: QName): LpTerm[Level.Obj] = negConjRef match {
      // if the name of the step matches the name of the negated conjecture,
      //  return the local reference to it as a term
      case Some((rootName, localProofName)) if name == rootName =>
        LpTerm.Var[Level.Obj](localProofName, None)
      // Supply the common assumption required by every registered derived lemma.
      case Some((_, localProofName)) if derivedSteps.contains(name) =>
        LpTerm.App[Level.Obj](LpTerm.Const(SymRef.LP(name)), Seq(Arg.Explicit(LpTerm.Var[Level.Obj](localProofName, None))))
      // Else return the name as a term
      case _ => LpTerm.Const[Level.Obj](SymRef.LP(name))
    }

    def resolve(id: Long, aliases: Map[Long, QName]): LpTerm[Level.Obj] =
      proof(aliases.getOrElse(id, nameStep_new(id)))
  }

  /** Bridge only source references, before encoders add clause instantiations. */
  private[output] def legacyProofReference(proof: LpTerm[Level.Obj]): lpTerm = proof match {
    case LpTerm.Const(SymRef.LP(name)) =>
      lpConstantTerm(Renderer.qname(name, RenderOptions(!outputSingleFile, !outputSingleFile, monomorphic)))
    case LpTerm.Var(name, _) => lpUntypedVar(lpConstantTerm(name.value))
    case LpTerm.App(function, arguments) =>
      lpFunctionApp(legacyProofReference(function), arguments.map {
        case Arg.Explicit(argument) => legacyProofReference(argument)
        case argument => throw new IllegalArgumentException(s"Unexpected argument in a resolved parent proof: $argument")
      })
    case _ => throw new IllegalArgumentException(s"Unexpected resolved parent proof: $proof")
  }

  final case class ParentInfo(clPr: ClauseProxy, lpName: lpTerm)

  def extractParentInfoN(child: ClauseProxy,
                         identicalSteps: Map[Long, lpConstantTerm],
                         expectedParents: Int
                        ): Either[String, Seq[ParentInfo]] = {
    val parents = child.annotation.parents
    if (parents.length != expectedParents)
      Left(s"Lambdapi encoding error: expected $expectedParents parents, got ${parents.length} (child id ${child.id})")
    else {
      def nameOf(p: ClauseProxy): lpConstantTerm =
        identicalSteps.getOrElse(p.id, nameStep(p.id))

     Right(parents.map(p => ParentInfo(p, nameOf(p))))
    }
  }

  def extractParentInfoN_new(child: ClauseProxy,
                         identicalSteps: Map[Long, QName],
                         expectedParents: Int,
                         proofReferences: ProofReferences = ProofReferences()
                        ): Either[String, Seq[ParentInfo]] = {
    val parents = child.annotation.parents
    if (parents.length != expectedParents)
      Left(s"Lambdapi encoding error: expected $expectedParents parents, got ${parents.length} (child id ${child.id})")
    else {
      Right(parents.map(p => ParentInfo(p, legacyProofReference(proofReferences.resolve(p.id, identicalSteps)))))
    }
  }

  def extractParentInfo2(child: ClauseProxy, identicalSteps: Map[Long, lpConstantTerm]): Either[String, (ParentInfo, ParentInfo)] = {
    extractParentInfoN(child, identicalSteps, 2) match {
      case Left(error) => Left(error)
      case Right(Seq(parent0, parent1)) => Right((parent0, parent1))
      case _ => Left(s"Lambdapi encoding error: Failure when extracting parent info")
    }
  }

  def extractParentInfo2_new(child: ClauseProxy, identicalSteps: Map[Long, QName], proofReferences: ProofReferences = ProofReferences()): Either[String, (ParentInfo, ParentInfo)] = {
    extractParentInfoN_new(child, identicalSteps, 2, proofReferences) match {
      case Left(error) => Left(error)
      case Right(Seq(parent0, parent1)) => Right((parent0, parent1))
      case _ => Left(s"Lambdapi encoding error: Failure when extracting parent info")
    }
  }

  def extractParentInfo1(child: ClauseProxy, identicalSteps: Map[Long, lpConstantTerm]): Either[String, ParentInfo] = {
    extractParentInfoN(child, identicalSteps, 1) match {
      case Left(error) => Left(error)
      case Right(Seq(parent0)) => Right(parent0)
      case _ => Left(s"Lambdapi encoding error: Failure when extracting parent info")
    }
  }

  def extractParentInfo1_new(child: ClauseProxy, identicalSteps: Map[Long, QName], proofReferences: ProofReferences = ProofReferences()): Either[String, ParentInfo] = {
    extractParentInfoN_new(child, identicalSteps, 1, proofReferences) match {
      case Left(error) => Left(error)
      case Right(Seq(parent0)) => Right(parent0)
      case _ => Left(s"Lambdapi encoding error: Failure when extracting parent info")
    }
  }

  private def polymorphicReplayReason(step: ClauseProxy, sig: Signature, support: ReplaySupport): Option[String] = {
    val info = step.furtherInfo
    val hasTypeSubstitution =
      info.para.exists(p => p.typeSubstNeeded || p.origTypeSubst != Subst.id) || info.addInfoEqFac.exists(_.origTypeSubst != Subst.id) ||
      info.addInfoUni.subst.typeSubsts.nonEmpty || info.addInfoUni.origTypeSubst != Subst.id ||
      info.addInfoDetUni.uniSubst.encSubst.typeSubsts.nonEmpty ||
      info.addInfoDetUni.uniSubst.origTypeSubst != Subst.id ||
      info.addInfoRw.exists(_.origTypeSubst != Subst.id)

    val clauses = step.cl +: step.annotation.parents.map(_.cl)
    if (!support.typeSubstitution && hasTypeSubstitution) Some("type substitution")
    else if (!support.implicitTypeVariables && clauses.exists(_.typeVars.nonEmpty))
      Some("implicit type variables in a premise or conclusion")
    else if (!support.explicitTypeQuantification && clauses.exists(_.symbols.contains(TyForall.key)))
      Some("explicit type quantification in a premise or conclusion")
    else if (!support.polymorphicSymbols && clauses.exists(_.symbols.distinct.exists { key =>
      val symbol = sig(key)
      !symbol.isFixedSymbol && symbol.hasType && symbol._ty.isPolyType
    })) Some("polymorphic user symbol in a premise or conclusion")
    else None
  }

  /** Synthetic Skolem definition nodes refer to the pointwise equality emitted from the signature. */
  private def skolemDefinitionName(step: ClauseProxy, sig: Signature): Option[QName] =
    (step.role, step.annotation, step.cl.lits) match {
      case (Role_Definition, ClauseAnnotation.FromSystem("definition", _, _), Seq(literal))
        if literal.equational && literal.polarity =>
        literal.left match {
          case Term.Symbol(key) if isPropSet(Signature.PropSkolemConstant, sig(key).flag) &&
              sig(key).hasDefn && literal.right == sig(key)._defn =>
            Some(nameSkDef(key, sig))
          case _ => None
        }
      case _ => None
    }

  def step2LP(cl: ClauseProxy, sig: LpSig, st: lpProofObject, stepInfo: lpProofStepInfo,
              proofReferences: ProofReferences = ProofReferences(),
              useTypedIntroduction: Boolean = false,
              standaloneSubproofThreshold: Option[Int] = None,
              enclosingNames: Set[String] = Set.empty,
              useReflectiveCnfBooleanBridges: Boolean = ClausificationEncoding.useReflectiveCnfBooleanBridges,
              cnfReplayOptions: Option[ClausificationEncoding.ReplayOptions] = None,
              transparentDefinitions: Boolean = true): (Option[EncodedProofStep], lpProofStepInfo) = {

    skolemDefinitionName(cl, sig.orig) match {
      case Some(name) =>
        stepInfo.identicalSteps.update(cl.id, name)
        return (None, new lpProofStepInfo(stepInfo.identicalSteps))
      case None =>
    }

    val stepName = nameStep(cl.id).name
    val rule = cl.annotation.fromRule
    val namesInScope = enclosingNames ++ proofReferences.negConjRef.map(_._2.value)
    // since we do not write out steps that are identical in our encoding, we keep track of what the reference to the parent clause in LP is
    val parentInLpEncID_new = cl.annotation.parents.map(parent => stepInfo.identicalSteps.getOrElse(parent.id, nameStep_new(parent.id)))

    val parentProofs = parentInLpEncID_new.map(proofReferences.proof)
    val parentInLpEncID = parentProofs.map(legacyProofReference)
    Out.lp_debug_info(s"parents in lp encoding new : $parentInLpEncID_new, as terms: $parentInLpEncID")

    Out.lp_debug_info(s"Encoding step $stepName: application of caluclus rule ${if (rule == null) "Tautology" else rule.name}")
    Out.lp_debug_info(s"The parents are ${parentInLpEncID_new.map(term => term.local.value).mkString(", ")}")

    val (encStep0) = ClauseEncoding.clause2LP(cl.cl)
    val encStep = encStep0.asMl
    val (needsEnc, newIdenticalSteps) = identifySteps_new(cl, stepInfo.identicalSteps, encStep0,
      parent => skolemDefinitionName(parent, sig.orig).isEmpty)

    if ((cl.role != Role_Conjecture) && needsEnc && (rule != null)) {
      val outputInfo = new lpProofStepInfo(newIdenticalSteps)

      def replayWith(support: ReplaySupport = monomorphicReplay)
                    (encode: => (Option[EncodedProofStep], lpProofStepInfo)): (Option[EncodedProofStep], lpProofStepInfo) =
        polymorphicReplayReason(cl, sig.orig, support) match {
          case Some(reason) =>
            val pending = Some(s"polymorphic replay pending ($reason)")
            (toProofStepOld(cl, encStep, rule.name, Left(Seq.empty), pending), outputInfo)
          case None => encode
        }

      rule match {
        case leo.modules.calculus.FullCNF | leo.modules.calculus.RenameCNF =>
          replayWith(carryTypes.copy(explicitTypeQuantification = true)) {
            encCnf(cl, parentProofs, sig, useTypedIntroduction, standaloneSubproofThreshold,
              namesInScope, useReflectiveCnfBooleanBridges, cnfReplayOptions) match {
              case Right(encoding) =>
                val result = toProofStepOld(cl, encStep, rule.name, Left(encoding.scripts), None)
                (result.map(_.copy(auxiliaryLemmas = encoding.auxiliaryLemmas, cnfBridges = encoding.bridges)), outputInfo)
              case Left(reason) =>
                (toProofStepOld(cl, encStep, rule.name, Left(Seq.empty), Some(reason)), outputInfo)
            }
          }

        case leo.modules.calculus.CnfSkolem => replayWith(carryTypes.copy(explicitTypeQuantification = true)) {
          val encoding = encSkolem(cl, parentProofs, sig, useTypedIntroduction = useTypedIntroduction,
            typeSkolemDefinitionsAvailable = transparentDefinitions)
          encoding match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, rule.name, Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, rule.name, Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.CnfConj => replayWith(carryTypes) {
          val encoding = encCnfConj(cl, parentProofs, sig, useTypedIntroduction = useTypedIntroduction)
          encoding match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, rule.name, Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, rule.name, Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.PolaritySwitch => replayWith(carryTypes) {
          val encoding = encPolaritySwitch(cl, cl.annotation.parents.head, parentInLpEncID.head, sig.orig) //¿polarity switch always only has one parent, right?
          (toProofStepOld(cl, encStep, "PolaritySwitch", encoding, None),outputInfo)
        }

        case leo.modules.calculus.FuncExt =>
          val editedLiterals = cl.furtherInfo.edLitBeforeAfter
          if (editedLiterals.exists { case (before, _) => !before.polarity }) {
            // Report the unsupported branch before checking polymorphic replay.
            (toProofStepOld(cl, encStep, "FuncExt", Left(Seq.empty),
              Some("FuncExt can not be encoded: NFE literals unencoded")), outputInfo)
          } else {
            val positiveReplay = editedLiterals.nonEmpty && editedLiterals.forall(_._1.polarity)
            val support = if (positiveReplay) carryTypes else monomorphicReplay
            replayWith(support) {
              val encoding = encFuncExtPos(cl, cl.annotation.parents.head, editedLiterals, parentInLpEncID.head, sig.orig)
              (toProofStepOld(cl, encStep, "FuncExt", encoding._1, encoding._2),outputInfo)
            }
          }

        case leo.modules.calculus.BoolExt => replayWith(carryTypes) {
          val encoding = encBoolExt(cl, cl.annotation.parents.head, parentInLpEncID.head, cl.furtherInfo.addInfoBoolExt, sig.orig)
          (toProofStepOld(cl, encStep, "BoolExt", encoding._1, encoding._2),outputInfo)
        }

        case leo.modules.calculus.OrderedEqFac => replayWith(replayTypeSubstitution) {
          FactoringEncoding.encode(cl, cl.annotation.parents.head, parentProofs.head, sig, useTypedIntroduction) match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, "OrderedEqFac", Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, "OrderedEqFac", Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        ////////////////////////////////////////
        // Paramodulation encoding
        case leo.modules.calculus.OrderedParamod => replayWith(replayTypeSubstitution) {
          ParamodulationEncoding.encodeParamod(cl, cl.annotation.parents, parentProofs, sig, useTypedIntroduction) match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, "OrderedPara", Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, "OrderedPara", Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.DefExpSimp => replayWith(
          carryTypes.copy(explicitTypeQuantification = transparentDefinitions)
        ) {
          DefExpSimpEncoding.encode(cl, cl.annotation.parents.head, parentProofs.head, sig,
            transparentDefinitions, useTypedIntroduction) match {
            case EncodeResult.Encoded(scripts) =>
              st.etaExpFlag = true
              (toProofStepOld(cl, encStep, "DefExpand", Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) =>
              (toProofStepOld(cl, encStep, "DefExpand", Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.Simp => cl.furtherInfo.addInfoSimpRule match {
          case Some(simpRule @ ("eqSimp" | "paraSimp" | "detUniInferences")) => replayWith(carryTypes) {
            if (simpRule == "eqSimp") {
              val (allSteps, notEncoded) = newSimpEncoding(cl.cl, cl.annotation.parents.head.cl, parentInLpEncID.head, sig.orig, cl.furtherInfo.simpUsedLambdaDistinctness)
              (toProofStepOld(cl, encStep, "FormulaSimp", lpProofScript(allSteps), notEncoded),outputInfo)
            } else if (simpRule == "paraSimp") {
              val (allSteps, notEncoded) = newSimpEncoding(cl.cl, cl.annotation.parents.head.cl, parentInLpEncID.head, sig.orig, cl.furtherInfo.simpUsedLambdaDistinctness, Seq(cl.annotation.parents.head.cl.lits.length - 1))
              (toProofStepOld(cl, encStep, "FormulaSimp", lpProofScript(allSteps), notEncoded),outputInfo)
            } else {
              val encProof = encodeDetUniSimp(cl.annotation.parents.head,cl,parentProofs.head,sig, useTypedIntroduction = useTypedIntroduction)
              encProof match {
                case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, "DetUniSimp", Left(scripts), None), outputInfo)
                case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, s"Rule ${rule.name} not encoded yet", lpProofScript(Seq.empty), Some(reason)), outputInfo)
              }
            }
          }
          case Some(simpRule) =>
            val annotation = Some(s"Simp: $simpRule currently not encoded")
            (toProofStepOld(cl, encStep, s"Rule ${rule.name} not encoded yet", lpProofScript(Seq.empty), annotation),outputInfo)
          case None =>
            val annotation = Some("Simp: Unidentified formula simplification unencoded")
            (toProofStepOld(cl, encStep, s"Rule ${rule.name} not encoded yet", lpProofScript(Seq.empty), annotation),outputInfo)
        }

        case leo.modules.calculus.PreUni => replayWith(replayTypeSubstitution) {
          val encProof = encodePreUni(cl.annotation.parents.head, cl, parentProofs.head, sig, useTypedIntroduction = useTypedIntroduction)
          encProof match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, "PreUni", Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, s"Rule ${rule.name} not encoded yet", Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.RewriteSimp => replayWith(replayTypeSubstitution) {
          val encodingRewrite = RewriteSimpEncoding.encRewrite(cl, cl.annotation.parents, cl.furtherInfo.addInfoSimp, parentProofs, sig, useTypedIntroduction = useTypedIntroduction)
          encodingRewrite match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, "RewriteSimp", Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, "RewriteSimp", Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.Miniscope => replayWith(carryTypes) {
          val encoding = MiniscopeEncoding.encMiniscope(cl, parentProofs, sig)
          encoding match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, "Miniscope", Left(scripts), None), outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, "Miniscope", Left(Seq.empty), Some(reason)), outputInfo)
          }
        }

        case leo.modules.calculus.LiftEq => replayWith(carryTypes) {
          val encodingLiftEq = encLiftEq(cl, cl.annotation.parents, cl.furtherInfo.addInfoLiftEq, parentInLpEncID, sig.orig)
          (toProofStepOld(cl, encStep, "LiftEq", encodingLiftEq._1, encodingLiftEq._2),outputInfo)
        }

        case leo.modules.calculus.PatternUni => replayWith(replayTypeSubstitution) {
          val encProof = encodePatternUni(cl.annotation.parents.head,cl,parentProofs.head,sig, useTypedIntroduction = useTypedIntroduction)
          encProof match {
            case EncodeResult.Encoded(scripts) => (toProofStepOld(cl, encStep, rule.name, Left(scripts), None),outputInfo)
            case EncodeResult.NotEncodable(reason) => (toProofStepOld(cl, encStep, rule.name, Left(Seq.empty), Some(reason)),outputInfo)
          }
        }

        case _ =>
          val parentIDs = parentInLpEncID_new.map(name => Renderer.qname(name, RenderOptions(!outputSingleFile, !outputSingleFile, monomorphic)))
          (toProofStepOld(cl, encStep, rule.name, lpProofScript(Seq.empty), Option(s"unencoded rule applied to ${parentIDs.mkString(", ")}")), outputInfo)
      }
    }else{
      val outputInfo = new lpProofStepInfo(newIdenticalSteps)
      if (rule == null && (cl.role != Role_Conjecture)) {
        Out.lp_debug_info(s"role : ${cl.role}")
        (toProofStepOld(cl, encStep, "Tautology", lpProofScript(Seq.empty), Some("Tautology generation not yet encoded")), outputInfo)
      }else{
        (None, outputInfo)
      }
    }
  }

  def createLambdapiFiles(outputFolderPath: Path, nameLpOutputFolder:String, pkgFileName: String, proofFileName: String): Unit = {

    val pkgFileContent =
      s"""package_name = $nameLpOutputFolder
         |root_path    = $nameLpOutputFolder
         |""".stripMargin

    // Write the package file
    val pkgFilePath = outputFolderPath.resolve(pkgFileName)
    if (!outputSingleFile){
      Files.write(
        pkgFilePath,
        pkgFileContent.getBytes(StandardCharsets.UTF_8),
        StandardOpenOption.CREATE, StandardOpenOption.TRUNCATE_EXISTING
      )
    }

    // Create the makefile
    val makefileContent =
      """|# Individual proof package: the same LP -> DK -> Rocq workflow as the libraries.
          |.DEFAULT_GOAL := check
          |.DELETE_ON_ERROR:
          |
          |-include translation.mk
          |# Optional development overrides. With neither set, use installed LP packages
          |# and discover the native translation bundles through Rocq.
          |STDLIB ?=
          |LEOLIB ?=
          |LAMBDAPI ?= lambdapi
          |ROCQ ?= rocq
          |ROCQCHK ?= rocqchk
          |export LC_ALL := en_US.UTF-8
          |
          |LP_MAPS = $(if $(strip $(STDLIB)),--map-dir=Stdlib:$(abspath $(STDLIB))) $(if $(strip $(LEOLIB)),--map-dir=Leo-III-lambdapi-lib:$(abspath $(LEOLIB)))
          |SOURCE_ROOT := $(shell sed -n 's/^root_path[[:space:]]*=[[:space:]]*//p' lambdapi.pkg)
          |LPFILES := $(filter-out encoding.lp mapping.lp mappings.lp renaming.lp,$(wildcard *.lp))
          |PREPARED := $(addprefix rocq/,$(LPFILES))
          |DKFILES := $(PREPARED:%.lp=%.dk)
          |VFILES := $(PREPARED:%.lp=%.v)
          |CONFIG := Makefile $(wildcard translation.mk)
          |
          |.PHONY: help check libraries lp dk v vo rocq rocq-check clean
          |help:
          |	@printf '%s\n' 'make check      Check the original LP package against STDLIB and LEOLIB.' 'make rocq       Build library dependencies, export and compile this package.' 'make rocq-check Independently kernel-check the compiled package.' 'Installed libraries are discovered automatically; STDLIB/LEOLIB optionally select source checkouts.' 'Generated files live in rocq/. Boolean bridges are checked by native Rocq reflection.'
          |
          |check:
          |	$(LAMBDAPI) check -v 0 $(LP_MAPS) $(LPFILES)
          |
          |clean:
          |	rm -rf rocq
          |
          |# LP-only checking/help/clean must not require Rocq to be installed.
          |ifneq ($(filter rocq rocq-check libraries lp dk v vo rocq/%,$(MAKECMDGOALS)),)
          |ROCQ_WHERE := $(shell $(ROCQ) c -where 2>/dev/null)
          |ifeq ($(strip $(ROCQ_WHERE)),)
          |$(error Rocq is unavailable; put it on PATH before using Rocq targets)
          |endif
          |empty :=
          |space := $(empty) $(empty)
          |ROCQ_ROOTS := $(if $(strip $(ROCQ_LIB_ROOT)),$(ROCQ_LIB_ROOT),$(subst :,$(space),$(ROCQPATH)) $(ROCQ_WHERE)/user-contrib)
          |find_bundle = $(firstword $(foreach root,$(ROCQ_ROOTS),$(if $(wildcard $(root)/$(1)/$(2)),$(root)/$(1))))
          |STD_ROCQ := $(if $(strip $(STDLIB)),$(abspath $(STDLIB)/rocq),$(call find_bundle,Lambdapi,encoding.lp))
          |LEO_ROCQ := $(if $(strip $(LEOLIB)),$(abspath $(LEOLIB)/rocq),$(call find_bundle,Leo,mapping.lp))
          |ifeq ($(strip $(STD_ROCQ)),)
          |$(error No installed Lambdapi Rocq bundle found; install the stdlib Rocq package, set ROCQ_LIB_ROOT/ROCQPATH, or provide STDLIB=<source-checkout>)
          |endif
          |ifeq ($(strip $(LEO_ROCQ)),)
          |$(error No installed Leo Rocq bundle found; install the Leo Rocq package, set ROCQ_LIB_ROOT/ROCQPATH, or provide LEOLIB=<source-checkout>)
          |endif
          |STDMODULES = $(filter-out encoding mapping renaming,$(basename $(notdir $(wildcard $(STD_ROCQ)/*.lp))))
          |LEOMODULES := EPrules CNFeq MetaTheorems Miniscoping TptpArithmatic misc CNFCore
          |EXPORT = $(LAMBDAPI) export -w -v 0 -o stt_rocq --encoding $(STD_ROCQ)/encoding.lp --mapping $(LEO_ROCQ)/mapping.lp
          |
          |libraries:
          |	@$(if $(strip $(STDLIB)),$(MAKE) -C $(STD_ROCQ),test -r "$(STD_ROCQ)/mapping.vo" || { echo 'Installed stdlib Rocq modules are missing; reinstall its Rocq bundle.' >&2; exit 1; })
          |	@$(if $(strip $(LEOLIB)),$(MAKE) -C $(LEO_ROCQ) STDLIB=$(STD_ROCQ),test -r "$(LEO_ROCQ)/CNFReflection.vo" || { echo 'Installed Leo Rocq modules are missing; reinstall its Rocq bundle.' >&2; exit 1; })
          |
          |$(LEO_ROCQ)/mapping.lp $(LEO_ROCQ)/renaming.lp: | libraries
          |	@test -f $@
          |
          |rocq/lambdapi.pkg: lambdapi.pkg $(CONFIG)
          |	@mkdir -p rocq
          |	@printf '%s\n' 'package_name = proof-rocq' 'root_path = Proof' > $@
          |
          |$(PREPARED): rocq/%.lp: %.lp $(CONFIG)
          |	@mkdir -p rocq
          |	sed -e 's/^\([[:space:]]*\)opaque /\1/' -e 's/Stdlib\./Lambdapi./g' -e 's/Leo-III-lambdapi-lib\./Leo./g' -e 's/$(SOURCE_ROOT)\./Proof./g' -e 's/\.Set\([ ;]\)/.Sets\1/' -e 's/\.Prop\([ ;]\)/.Props\1/' $< > $@
          |
          |lp: rocq/lambdapi.pkg $(PREPARED)
          |
          |$(DKFILES): rocq/%.dk: rocq/%.lp $(PREPARED) rocq/lambdapi.pkg | libraries
          |	cd rocq && $(LAMBDAPI) export -o dk -w -v 0 --map-dir=Lambdapi:$(STD_ROCQ) --map-dir=Leo:$(LEO_ROCQ) $*.lp > $*.dk
          |
          |dk: $(DKFILES)
          |
          |rocq/%.invalid: rocq/%.dk $(STD_ROCQ)/encoding.lp $(LEO_ROCQ)/mapping.lp
          |	@# LP tactics are elaborated away; executable tactic terms have no mapping.
          |	@if sed '/^#REQUIRE /d' $< | grep -E '(^|[^[:alnum:]_])UserTactic\.' >/dev/null; then printf '%s\n' '$<: references an LP-only UserTactic declaration with no Rocq mapping.' >&2; exit 1; fi
          |	cd rocq && $(EXPORT) --only-check-names $*.dk > $*.invalid
          |
          |rocq/invalid: $(DKFILES:%.dk=%.invalid)
          |	@cat $^ | LC_ALL=C sort -u > $@
          |
          |rocq/renaming.lp: rocq/invalid $(LEO_ROCQ)/renaming.lp $(STD_ROCQ)/renaming $(STD_ROCQ)/renaming.sed
          |	@$(STD_ROCQ)/renaming < rocq/invalid > rocq/renaming-local.lp
          |	@cat $(LEO_ROCQ)/renaming.lp rocq/renaming-local.lp | LC_ALL=C sort -u > $@
          |
          |$(VFILES): rocq/%.v: rocq/%.dk $(DKFILES) rocq/renaming.lp $(LEO_ROCQ)/mapping.lp $(STD_ROCQ)/encoding.lp $(CONFIG)
          |	cd rocq && $(EXPORT) --requiring Leo.CNFReflection --use-notations --renaming renaming.lp $*.dk > $*.v.tmp
          |	sed -e '/^Require Proof\.CNF\.$$/d' -e '/^Require Proof\.UserTactic\.$$/d' $(foreach module,$(STDMODULES),-e 's/^Require Proof\.$(module)\.$$/Require Lambdapi.$(module)./') $(foreach module,$(LEOMODULES),-e 's/^Require Proof\.$(module)\.$$/Require Leo.$(module)./') $@.tmp > $@
          |	@rm $@.tmp
          |
          |v: $(VFILES)
          |
          |rocq/_CoqProject: $(CONFIG) $(VFILES)
          |	@printf '%s\n' '-R $(STD_ROCQ) Lambdapi' '-R $(LEO_ROCQ) Leo' '-R . Proof' $(notdir $(VFILES)) > $@
          |
          |rocq/rocq.mk: rocq/_CoqProject
          |	cd rocq && $(ROCQ) makefile -f _CoqProject -o rocq.mk
          |
          |vo: rocq/rocq.mk
          |	$(MAKE) -C rocq -f rocq.mk
          |
          |rocq: vo
          |
          |rocq-check: rocq
          |	$(ROCQCHK) -R $(STD_ROCQ) Lambdapi -R $(LEO_ROCQ) Leo -R "$(abspath rocq)" Proof $(addprefix Proof.,$(basename $(notdir $(VFILES))))
          |
          |endif
          |""".stripMargin


    // Write the Makefile using Files.write
    if (!outputSingleFile){
      val makefilePath = outputFolderPath.resolve("Makefile")
      Files.write(
        makefilePath,
        makefileContent.getBytes(StandardCharsets.UTF_8),
        StandardOpenOption.CREATE, StandardOpenOption.TRUNCATE_EXISTING
      )
      Out.lp_debug_info(s"Makefile written to: ${makefilePath.toAbsolutePath}")
    }
  }

  private final val gdvNegatedConjectureProofName = "__negated_conjecture_proof__"
  private final val gdvNegatedConjectureName = "lambdapi__negated_conjecture"

  private def tptpFormulaNameFromAnnotation(annotation: ClauseAnnotation): String = {
    val pretty = annotation.pretty
    if (pretty == "introduced(axiom_of_choice)") "axiom_of_choice"
    else pretty.dropRight(1).split(",", 2)(1)
  }

  private def isGdvProblemFormulaName(name: String): Boolean =
    name.matches(""".*_p[0-9]+$""")

  private def isGdvDerivedFormulaName(name: String): Boolean =
    !isGdvProblemFormulaName(name) && !name.startsWith("lambdapi__")

  private def gdvTargetNameFromState(state: LocalState): String =
    lpEscapeName(tptpFormulaNameFromAnnotation(state.conjecture.annotation), state.signature, false)

  private def exportedSignatureSymbols(proof: modules.Proof, proofSymbols: Set[Signature.Key], sig: Signature,
                                       typeSkolems: Map[Signature.Key, TypeSkolemDefinitions.Prepared]): Vector[Signature.Key] = {
    val builtinSymbols = tptpConstMappings.leoBaseTy.keySet ++ tptpConstMappings.LeoConstants.keySet
    val roots = proofSymbols ++ typeSymbolsInProof(proof) ++ typeSkolems.keySet
    val symbols = orderedUserSignature(roots, typeSkolems.view.mapValues(_.dependencies).toMap)(sig)
    symbols.filterNot(builtinSymbols.contains)
  }

  private def kindToLpType(kind: Kind): LpType = kind match {
    case Kind.TYPE => LpSet
    case Kind.->(domain, codomain) => LpType.Arrow(kindToLpType(domain), kindToLpType(codomain))
    case _ => throw new IllegalArgumentException(s"Unsupported type constructor kind for Lambdapi export: ${kind.pretty}")
  }

  private def needsPolymorphism(proofSymbols: Set[Signature.Key],
                                signatureSymbols: Iterable[Signature.Key], sig: Signature): Boolean =
    proofSymbols.contains(TyForall.key) || signatureSymbols.exists { key =>
      val symbol = sig(key)
      (symbol.hasType && symbol._ty.isPolyType) ||
        (symbol.hasDefn && symbol._defn.symbols.contains(TyForall.key))
    }

  def generateObjectDeclaartions(proof: modules.Proof, sig: LpSig,
                                transparentDefinitions: Boolean = true): (StringBuilder, StringBuilder, StringBuilder, StringBuilder) = {
    val typeSkolems = prepareTypeSkolems(proof, sig, transparentDefinitions)
    renderObjectDeclarations(proof, sig, exportedSignatureSymbols(proof, symbolsInProof(proof), sig.orig, typeSkolems),
      transparentDefinitions, typeSkolems)
  }

  private def prepareTypeSkolems(proof: modules.Proof, sig: LpSig,
                                 enabled: Boolean): Map[Signature.Key, TypeSkolemDefinitions.Prepared] =
    if (enabled) TypeSkolemDefinitions.prepare(proof, sig).fold(
      reason => throw new IllegalArgumentException(reason), identity)
    else Map.empty

  private def renderObjectDeclarations(proof: modules.Proof, sig: LpSig,
                                       signatureSymbols: Seq[Signature.Key],
                                       transparentDefinitions: Boolean,
                                       typeSkolems: Map[Signature.Key, TypeSkolemDefinitions.Prepared]): (StringBuilder, StringBuilder, StringBuilder, StringBuilder) = {
    val numbers = numbersInProof(proof)

    val typeDecSB: mutable.StringBuilder = new StringBuilder()
    val skDecsSB: mutable.StringBuilder = new StringBuilder()
    val skDefsSB: mutable.StringBuilder = new StringBuilder()
    val tacticSB: mutable.StringBuilder = new StringBuilder()
    val defSB: mutable.StringBuilder = new StringBuilder()

    // if necessary, add declarations of numbers
    val signatureOptions = RenderOptions(false, false, monomorphic)
    if (numbers.nonEmpty) {
      typeDecSB.append("// Numeric literals\n")
      numbers.foreach { number =>
        val (name, ty) = number match {
          case Integer(n) => (nameInt(n), HolBaseTypes.Int)
          case Rational(n, d) => (nameRational(n, d), HolBaseTypes.Rat)
          case Real(w, d, e) => (nameReal(w, d, e), HolBaseTypes.Real)
          case _ => throw new IllegalArgumentException(s"Unexpected numeric literal in LP signature: ${number.pretty}")
        }
        val declaration = Stmt.Declaration(Name(name), Seq.empty, El(ty))
        typeDecSB.append(Renderer.stmt(declaration, sig, signatureOptions))
      }
      typeDecSB.append("\n")
    }

    lazy val occupiedTypeNames = sig.typeNames.valuesIterator.map(_.local.value).toSet
    signatureSymbols.foreach { key =>
      val symbol = sig.orig.apply(key)
      val isSk = isPropSet(Signature.PropSkolemConstant, symbol.flag)
      if (symbol.hasKind) {
        val declaration = typeSkolems.get(key).fold[Stmt](
          Stmt.Declaration(sig.typeNames(key).local, Seq.empty, kindToLpType(symbol._kind)))(_.definition)
        typeDecSB.append(Renderer.stmt(declaration, sig, signatureOptions))
      } else if (transparentDefinitions && symbol.hasDefn && !isSk) {
        val definition = DefEncoding.encTransparentDfn(key, sig)
        typeDecSB.append(Renderer.stmt(definition, sig, signatureOptions))
      } else {
        if (symbol.hasType) {
          val declaredType =
            if (symbol._ty.isPolyType) LpType.ElScheme(TypeEncoding.polyType2LP(symbol._ty, occupiedTypeNames))
            else El(TypeEncoding.type2LP(symbol._ty))
          val declaration = Stmt.Declaration(sig.termNames(key).local, Seq.empty, declaredType)
          if (isSk && !transparentDefinitions) skDecsSB.append(Renderer.stmt(declaration, sig, RenderOptions(!outputSingleFile, !outputSingleFile, monomorphic)))
          else typeDecSB.append(Renderer.stmt(declaration, sig, signatureOptions))
        }

        if (symbol.hasDefn) {
          val defDec = DefEncoding.encDfn(key, sig, isSk)
          if (isSk) skDefsSB.append(Renderer.stmt(defDec, sig, RenderOptions(!outputSingleFile, !outputSingleFile, monomorphic)))
          else defSB.append(Renderer.stmt(defDec, sig, RenderOptions(!outputSingleFile, false, monomorphic)))
        }
      }
    }

    // A Skolem defining equality can mention other Skolem symbols.
    skDecsSB.append(skDefsSB)
    (typeDecSB, skDecsSB, defSB, tacticSB)
  }

  def extractNecessaryFormulas(state: LocalState, gdv_mode: Boolean, gdvProofParam: Option[String] = None,
                               standaloneSubproofThreshold: Option[Int] = Some(defaultStandaloneSubproofThreshold),
                               splitAuxiliaryLemmas: Boolean = false) = {
    val transparentDefinitions = !gdv_mode

    val proofFileSB: mutable.StringBuilder = new StringBuilder()
    val signatureFileSB: mutable.StringBuilder = new StringBuilder()
    val formulaeFileSB: mutable.StringBuilder = new StringBuilder()
    val auxiliaryFileSB = new mutable.StringBuilder()
    var proofSteps: Seq[LpProofScript] = Seq.empty
    var gdvParentProofSteps: Seq[LpProofScript] = Seq.empty
    val packageSteps = mutable.ArrayBuffer.empty[EncodedProofStep] // collect encoded steps

    val flagSt = new lpProofObject

    val sig0 = state.signature
    val sig = LpSig.fromLeo(sig0, skolemsInSignature = !gdv_mode)
    val proof = state.proof
    val typeSkolems = prepareTypeSkolems(proof, sig, !gdv_mode)
    val proofSymbols = symbolsInProof(proof)

    var tptpDefinedSymbols: Set[QName] = Set.empty
    var additionalSymbols: Set[Signature.Key] = Set.empty
    if ((sig.orig.allUserConstants intersect proofSymbols).filter(key => !isPropSet(Signature.PropSkolemConstant, sig.orig(key).flag)).map(sig.orig.apply(_).hasDefn).contains(true)) flagSt.defRuleDefined = true


    // encode the clauses representing the steps
    val compressedProof = proof
    var idClauseMap: mutable.HashMap[Long, ClauseProxy] = mutable.HashMap.empty
    val identicalSteps: mutable.HashMap[Long, QName] = mutable.HashMap.empty
    var conjEnc = false
    var axCounter = 0
    val conjName = QName.local(s"localNegatedConjecture")

    val problemEncSB: mutable.StringBuilder = new StringBuilder()

    // Decide if a negated conjecture is needed based on reachable source nodes, so an unused input conjecture does not
    // introduce an artificial assumption into an axioms-only refutation.
    val packageRoots = if (gdv_mode) Seq.empty else proof.filter(_.role == Role_NegConjecture)
    if (packageRoots.size > 1)
      throw new Exception("found more than one negated conjecture in the proof object to encode in LP")
    val packageRoot = packageRoots.headOption

    // Reserve signature, clause-variable, and helper names before choosing
    // the package's proposition abbreviation and common proof parameter.
    val occupiedNames = if (gdv_mode) Set.empty[String] else {
      sig.reserved ++ (sig.termNames.values ++ sig.typeNames.values).map(_.local.value) ++
        proof.iterator.filter(step => skolemDefinitionName(step, sig0).isEmpty)
          .flatMap(step => ClauseEncoding.clause2LP(step.cl).metaVars.map(_.name.value)) ++
        proof.map(step => nameStep_new(step.id).local.value) ++
        // Legacy definition expansion and paramodulation introduce h/h1 in
        // helper proofs, we therefore exclude them here.
        // todo: carry general record of used names thoruhgout the proof
        Set(nameProofFile, conjName.local.value, applyAllDefsTacName0, "h", "h1")
    }
    val ncName = Name(LpSig.freshIfNeeded("NC", occupiedNames))
    val hypothesisName = Name(LpSig.freshIfNeeded("h", occupiedNames + ncName.value))
    var packageReferences = ProofReferences(packageRoot.map(_ => conjName -> hypothesisName))
    // The GDV wrapper introduces these proof binders before the step scripts.
    val enclosingNames = if (gdv_mode) Set(conjName.local.value) ++ gdvProofParam else Set.empty[String]
    // Default conjecture to bot; update if the traversal finds the root (if the proof is not just showing that axioms are contradictory).
    var conjecture: LpTerm[Level.Obj] = LogicConst.Bot

    compressedProof foreach { step =>
      val stepId = step.id
      idClauseMap = idClauseMap + (stepId -> step)

      if (step.role == Role_NegConjecture) {
        if (conjEnc) throw new Exception("found more than one negated conjecture in the proof object to encode in LP")
        conjEnc = true
        identicalSteps += (stepId -> conjName)
        // Extract the conjecture from its negation.
        conjecture = ClauseEncoding.clause2LP(step.cl).lits.map(_.term) match {
          case Seq(LogicConst.Not(conj)) => conj
          case _ =>
            val (encConj, _) = clause2LP(step.cl, Set(), sig.orig)
            throw new Exception(s"given negated conjecture ${encConj.pretty} not negated")
        }
      } else if (step.role == Role_Axiom) { //todo: what about other roles like lamme etc. ?
        val encClause = ClauseEncoding.clause2LP(step.cl)
        val axName0 = tptpFormulaNameFromAnnotation(step.annotation)
        val axName = if (gdv_mode) axName0 else axName0 + s"_p$axCounter"
        val safeAxName = lpEscapeName(axName,sig.orig,false)
        problemEncSB.append(NewLpDatastructures.Renderer.stmt(NewLpDatastructures.Stmt.Declaration(Name(safeAxName),Seq.empty,encClause.asMl),sig,RenderOptions(!outputSingleFile,false,monomorphic)))
        gdvProofParam match {
          case Some(proofParamName) =>
            // If we are in GDV mode, and if the referenced formula is a derived formula from GDV earlier in the proof,
            // define a new symbol for the version of the formula to which the negated conjecture of the global problem is applied.
            val localName = s"gdv_parent_$safeAxName"
            val formulaProof = LpTerm.Const[Level.Meta](SymRef.LP(QName.in(Prefix.Formula, safeAxName)))
            val parentProof = if (isGdvDerivedFormulaName(safeAxName)) {
                LpTerm.App[Level.Meta](formulaProof, Seq(Arg.Explicit[Level.Meta](LpTerm.Var[Level.Meta](Name(proofParamName), None))))
              } else formulaProof
            gdvParentProofSteps = gdvParentProofSteps :+ LpProofScript.Have(Name(localName), encClause.asMl, Seq(Left(LpProofScript.Refine(parentProof))))
            identicalSteps += (stepId -> QName.local(localName))
          case None =>
            identicalSteps += (stepId -> QName.in(Prefix.Formula, safeAxName))
        }
        Out.lp_debug_info(s"linking to axiom $safeAxName (id: $stepId)")
        axCounter = axCounter + 1
      } else {
        val infoForStep = new lpProofStepInfo(identicalSteps)
        val references = if (gdv_mode) ProofReferences() else packageReferences
        val useTypedIntroduction = useLargeContextEncoding(step.cl.implicitlyBound.size, gdv_mode)
        val (newProofSteps, newInfo) = step2LP(step, sig, flagSt, infoForStep, references,
          useTypedIntroduction = useTypedIntroduction,
          standaloneSubproofThreshold = if (gdv_mode) None else standaloneSubproofThreshold,
          enclosingNames = enclosingNames,
          transparentDefinitions = transparentDefinitions)
        identicalSteps ++= newInfo.identicalSteps
        additionalSymbols = additionalSymbols ++ newInfo.additionalDefinedSymbols
        newProofSteps.foreach { result =>
          if (gdv_mode) {
            proofSteps = proofSteps :+ LpProofScript.Have(result.name, result.ty, result.body)
          } else {
            packageSteps += result
            // Only emitted lemmas receive the common proof argument.
            // Input axioms or the (negated) conjecture keep their own reference kind.
            packageReferences = packageReferences.copy(
              derivedSteps = packageReferences.derivedSteps + QName.local(result.name.value))
          }
        }
      }
    }

    val signatureSymbols = exportedSignatureSymbols(proof, proofSymbols, sig.orig, typeSkolems)
    val requiresPolymorphism = needsPolymorphism(proofSymbols, signatureSymbols, sig.orig)
    val (typeDecSB, skDecSB, defSB, tacticSB) = renderObjectDeclarations(proof, sig, signatureSymbols, transparentDefinitions, typeSkolems)

    val splitAuxiliary = splitAuxiliaryLemmas && !gdv_mode &&
      packageSteps.exists(_.auxiliaryLemmas.nonEmpty)
    val auxiliaryDeclarations = if (splitAuxiliary) auxiliaryFileSB else proofFileSB

    val proofPrelude = new mutable.StringBuilder()
    if (flagSt.etaExpFlag) proofPrelude.append("// FLAGS /////////////////////////////////\n\nflag \"eta_equality\" on;\n\n")
    if (setBuiltins) proofPrelude.append("// BUILTINS /////////////////////////////////\n\nbuiltin \"arr\" ≔ ⤳;\nbuiltin \"funExt\" ≔ funExt;\n")
    proofFileSB.append(proofPrelude)
    if (splitAuxiliary) auxiliaryFileSB.append(proofPrelude)

    // Generate declarations of symbols that are implicit in TPTP but not mapped to a Lambdapi encoding
    /*
    if (tptpDefinedSymbols.nonEmpty) {
      Out.lp_debug_info(s"adding the following TPTPT defined symbols: ${tptpDefinedSymbols.map(_.local.value).mkString(", ")}")
      var declareInts = false
      val tptpSymbolsSB: mutable.StringBuilder = new StringBuilder()
      tptpDefinedSymbols foreach { tptpSymbol =>
        tptpSymbol match {
          case LpTerm.TptpInt(_) =>
            declareInts = true
            val intDec = Stmt.Declaration(tptpSymbol.local,Seq(),LpType.El(HolBaseTypes.Int))
            tptpSymbolsSB.append(Renderer.stmt(intDec,sig,RenderOptions(false,!outputSingleFile,monomorphic)))
          case lpTptpOperator(name, ty, vars) =>
            tptpSymbolsSB.append(lpTptpOperator(name, ty, vars).dec.pretty)
          case _ => Out.lp_debug_info(s"LP-Encoding: Found TPTP defined symbol ${tptpSymbol.pretty(sig)}")
        }
      }
      if (declareInts) {
        val intDec = lpDeclaration(lpIntType, Seq(), lpSet)
        Out.lp_debug_info(s"need to define ints: ${intDec.pretty}")
        tptpSymbolsSB.insert(0, intDec.pretty)
      }
      signatureFileSB.append("// TPTP SYMBOL ENCODINGS /////////////////////////////////\n\n")
      signatureFileSB.append(tptpSymbolsSB)
    }
    */
    if (typeDecSB.length != 0) {
      signatureFileSB.append("\n\n// OBJECT DECLARATIONS ///////////////////////////////////\n\n")
      signatureFileSB.append(typeDecSB)
    }

    if (skDecSB.length != 0) {
      auxiliaryDeclarations.append("\n\n// SKOLEM TERMS ///////////////////////////////////\n\n")
      auxiliaryDeclarations.append(skDecSB)
    }

    if (splitAuxiliary) auxiliaryFileSB.append("\n\n// AUXILIARY LEMMAS /////////////////////////////////\n\n")

    if (tacticSB.nonEmpty) {
      proofFileSB.append("\n\n// TACTIC TERMS ///////////////////////////////////\n\n")
      proofFileSB.append(tacticSB)
    }

    if (problemEncSB.length != 0 || defSB.length != 0) {
      formulaeFileSB.append("\n\n// PROBLEM ENCODING //////////////////////////////////////\n\n")
      formulaeFileSB.append(defSB).append(problemEncSB)
    }
    Out.info("Done enocoding the inference rules")

    proofFileSB.append("\n\n// PROOF ENCODING ////////////////////////////////////////\n\n")

    if (gdv_mode) {
      // construct the proof based on all the individual steps
      // in the proof of the conjecture, first instanciate dne, then assume the negated conjecture
      proofSteps = gdvParentProofSteps ++ proofSteps
      proofSteps = LpProofScript.Assume(Seq(conjName.local)) +: proofSteps
      val refineStep = LpProofScript.Refine(LpTerm.App[Level.Meta](Obj(Terms.lpDne),Seq(Arg.Explicit(LpTerm.Obj(conjecture)),Arg.Explicit(Wildcard[Level.Meta]()))))
      proofSteps = refineStep +: proofSteps
      gdvProofParam.foreach { proofParamName => proofSteps = LpProofScript.Assume(Seq(Name(proofParamName))) +: proofSteps}
      // finally, test if the derived last clause is the empty clause or a flex-flex clause.
      // Instanciate with the empty clause or introduce an additional step in case of a flex-flex clause
      val emptyClause = NewLpDatastructures.lpClauseInst(Seq(),Seq()).asMl//lpClause(Seq(), Seq(lpOlBot))
      val lastStep: LpTerm[Level.Meta] = proofSteps.last match {
        //case lpHave(name, `emptyClause`, _, _) => lpConstantTerm(name)
        case LpProofScript.Have(name,`emptyClause`,_) => LpTerm.Const(SymRef.LP(QName.local(name.value)))
        case LpProofScript.Have(name, flexFlex0, _) =>
          //throw new Exception(s"flex flex clause!")
          // transformation of flex-flex to bot necessary todo
          Out.lp_debug_info(s"Transformation of flex-flex literal to bot necessary...")
          val proofFun = LpType.Arrow(flexFlex0,LpType.Prf(LogicConst.Bot))//lpMlFunctionType(Seq(flexFlex0, lpOlBot.prf))
          val flexFlexStepName = "flexflex_to_bot"
          throw new Exception(s"flex flex clause!, ${flexFlex0}")
          LpTerm.Const(SymRef.LP(QName.local(name.value)))
          /*
          val (appliedflexFlexStepName, appliedStepName) = flexFlex0 match {
            case LpType.Pi(binders, body) =>
              val appliedVars = binders.map(bind => bind.ty match {
                case Some(LpType.El(olT)) => ND.Inst.lpWitness(olT)
                case _ => throw new Exception(s"encountered clause bindings with illegal format")
              }
            case lpClause(vars, lits) =>
              val appliedVars = vars.map(var0 => lpWitness(isTermVar(var0).ty))
              (lpFunctionApp(lpConstantTerm(flexFlexStepName), appliedVars), (lpFunctionApp(lpConstantTerm(name), appliedVars)))
            case _ => (lpConstantTerm(flexFlexStepName), lpConstantTerm(name))
          }
          //throw new Exception(s"vars are ${variablesToApply.map(_.pretty)}")
          val proofHave = lpHave(flexFlexStepName, proofFun, lpProofScript(Seq(lpProofScriptAdmit())))
          proofSteps = proofSteps :+ proofHave
          lpFunctionApp(appliedflexFlexStepName, Seq(appliedStepName))


         */



        case _ => throw new Exception(s"in the encoding, the last step had an unexptected tactic: ${proofSteps.last}")
      }
      //proofSteps = proofSteps :+ lpRefine(lpFunctionApp(lastStep, Seq.empty))
      proofSteps = proofSteps :+ LpProofScript.Refine(lastStep)
      //val completeProof = lpDefinition(lpConstantTerm("encodedProof"), Seq.empty, Some(conjecture.prf), lpProofScript(proofSteps), Seq(), Seq(lpOpaque))
      val prettyTy = Renderer.ty(LpType.Prf(conjecture),RenderOptions(),sig)
      Out.lp_debug_info(s"can encode conjecture: $prettyTy")
      /*
      proofSteps foreach{st =>
        val encSt = Renderer.proof(st,RenderOptions(true,true,true),sig)
        Out.lp_debug_info(s"can encode: \n$encSt")
      }
       */
      val gdvParams = gdvProofParam.toSeq.map { proofParamName =>
        Name(proofParamName) -> LpType.Prf(LpTerm.Const[Level.Obj](SymRef.LP(QName.in(Prefix.Formula, gdvNegatedConjectureName))))
      }
      val completeProof = Stmt.Definition(Name("encodedProof"),gdvParams,Some(LpType.Prf(conjecture)),Stmt.DefBody.ProofBody(proofSteps.map(Left(_))),Seq(),Seq(Opaque))
      proofFileSB.append(Renderer.stmt(completeProof,sig,RenderOptions(!outputSingleFile,!outputSingleFile,monomorphic)))
    } else {
      val ro = RenderOptions(!outputSingleFile, !outputSingleFile, monomorphic)
      val nc = LpTerm.Const[Level.Obj](SymRef.LP(QName.local(ncName.value)))
      val assumptionType = LpType.Prf(nc)

      // Introduce a notation for the negated conjecture in Lambdapi proofs
      packageRoot.foreach { _ =>
        val abbreviation = Stmt.Definition(ncName, Seq.empty, Some(El(HolBaseTypes.O)),
          Stmt.DefBody.LpTermBody(Obj(LogicConst.Not(conjecture))))
        proofFileSB.append(Renderer.stmt(abbreviation, sig, ro)).append("\n")
      }

      packageSteps.foreach { result =>
        val stepRo = ro.copy(explicitTypes = useLargeContextEncoding(result.variableCount, gdvMode = false))
        // Auxiliary proofs carry their own parameters and are in scope for this step.
        result.auxiliaryLemmas.foreach { lemma =>
          auxiliaryDeclarations.append(Renderer.stmt(lemma, sig, stepRo)).append("\n")
        }
        val parents = result.source.annotation.parents.map(parent => s"step${parent.id}").mkString(", ")
        val source = LpProofScript.Comment(s"parents: [$parents]")
        proofFileSB.append(Renderer.proof(result.comment, ro, sig)).append("\n")
        proofFileSB.append(Renderer.proof(source, ro, sig)).append("\n")

        // Let derived steps depend on negated conjecture
        // retain the clause's own quantification inside thae outer product.
        val ty = if (packageRoot.isDefined)
          LpType.Pi(Seq(LpTerm.Var[Level.Meta](hypothesisName, Some(assumptionType))), result.ty)
        else result.ty
        val body = if (packageRoot.isDefined)
          Left(LpProofScript.Assume(Seq(hypothesisName))) +: result.body
        else result.body
        val lemma = Stmt.Definition(result.name, Seq.empty, Some(ty),
          Stmt.DefBody.ProofBody(body), modifiers = Seq(Opaque))
        proofFileSB.append(Renderer.stmt(lemma, sig, stepRo)).append("\n")
      }

      // construct the proof by contradiction relying on dne
      val terminal = proof.lastOption.getOrElse(
        throw new Exception("no source proof steps in the Lambdapi encoding"))
      val terminalType = ClauseEncoding.clause2LP(terminal.cl).asMl
      // the last emitted step must be bot, representing the conjecture
      val emptyClause = NewLpDatastructures.lpClauseInst(Seq.empty, Seq.empty).asMl
      if (terminalType != emptyClause)
        throw new Exception(s"flex flex clause!, $terminalType")
      val contradiction = LpProofScript.Refine(Obj(packageReferences.resolve(terminal.id, identicalSteps.toMap)))
      // if the negated conjecture was used, use dne to construct the final proof
      val conclusion: LpProofScript.Body = if (packageRoot.isDefined) {
        val dne = LpProofScript.Refine(LpTerm.App[Level.Meta](Obj(Terms.lpDne),
          Seq(Arg.Explicit(Obj(conjecture)), Arg.Explicit(Wildcard[Level.Meta]()))))
        Seq(Left(dne), Left(LpProofScript.Assume(Seq(hypothesisName))), Left(contradiction))
      // otherwise proof bot directly from the axioms
      } else Seq(Left(contradiction))
      val completeProof = Stmt.Definition(Name(nameProofFile), Seq.empty,
        Some(LpType.Prf(conjecture)), Stmt.DefBody.ProofBody(conclusion), modifiers = Seq(Opaque))
      proofFileSB.append(Renderer.stmt(completeProof, sig, ro))
    }

    val stepCounts = ProofStepCounts(packageSteps.size, packageSteps.count(_.admittedWholesale))
    (proofFileSB, signatureFileSB, formulaeFileSB, auxiliaryFileSB, stepCounts, requiresPolymorphism)
  }

  def outputLPFiles(state: LocalState, lpOutputPath0: String, nameLpOutputFolder: String,
                    problemFileName: String, runtimeMs: Long): Unit = {

    val lpOutputPath = if (outputSingleFile) Paths.get(lpOutputPath0) else Paths.get(lpOutputPath0).resolve(nameLpOutputFolder)
    val generationStartNanos = System.nanoTime()
    val (proofFileSB, signatureFileSB, formulaeFileSB, auxiliaryFileSB, stepCounts, requiresPolymorphism) =
      extractNecessaryFormulas(state, false, splitAuxiliaryLemmas = !outputSingleFile)
    val generationMs = TimeUnit.NANOSECONDS.toMillis(System.nanoTime() - generationStartNanos)
    val problemName = problemFileName.replace("\\", "\\\\").replace("\r", "\\r").replace("\n", "\\n")
    val proofHeader = Seq(
      s"// problem: $problemName",
      s"// leo_version: ${Configuration.VERSION}",
      s"// runtime_ms: $runtimeMs",
      s"// lp_generation_ms: $generationMs",
      s"// proof_steps: ${stepCounts.total}",
      s"// admitted_steps: ${stepCounts.admitted}"
    ).mkString("", "\n", "\n\n")

    // create a folder for the lambdapi package
    // Create the output directory if it doesn't exist
    if (!outputSingleFile){
      if (!Files.exists(lpOutputPath)) {
        Files.createDirectory(lpOutputPath)
        println(s"Folder '$nameLpOutputFolder' created.")
      } else {
        println(s"Folder '$nameLpOutputFolder' already exists, overwriting files.")
      }
    }

    // write the files
    Out.info("Writing the Lambdapi files")

    // todo: only require what we need
    lazy val reqList = Seq("Stdlib.Set","Stdlib.Prop","Stdlib.Classic","Stdlib.FOL","Stdlib.HOL","Stdlib.Eq","Stdlib.Impred","Stdlib.FunExt","Stdlib.PropExt","Stdlib.Nat","Stdlib.Bool","Stdlib.List","Stdlib.String","Stdlib.Epsilon","Stdlib.TypeEpsilon","Stdlib.Disj","Stdlib.Conj",calcRuleLibStr,permLibStr,tptpArithmeticLibStr)
    lazy val reqString = (reqList ++ Option.when(requiresPolymorphism)("Stdlib.Polymorphism"))
      .map(s => s"require open $s;\n").mkString("")
    var additions = ""
    val singleProof: mutable.StringBuilder = new StringBuilder()

    additions = additions + s"require open $simpTacLibStr;\n"
    additions = additions + "require open Leo-III-lambdapi-lib.Miniscoping;\n"

    if (signatureFileSB.length != 0) {
      if (!outputSingleFile){
        val signatureFilePath = lpOutputPath.resolve(s"$nameSignatureFile.lp")
        signatureFileSB.insert(0, reqString)
        Files.write(signatureFilePath, signatureFileSB.toString.getBytes(StandardCharsets.UTF_8))
        additions = additions + s"require ${nameLpOutputFolder}.$nameSignatureFile as $abbreviationSignatureFileNoDot; \n"
      } else{
        singleProof.append(signatureFileSB)
      }
    }

    if (formulaeFileSB.length != 0){
      if (!outputSingleFile){
        val formulaeFilePath = lpOutputPath.resolve(s"$nameFormulaeFile.lp")
        formulaeFileSB.insert(0, reqString + additions + "\n\n")
        Files.write(formulaeFilePath, formulaeFileSB.toString.getBytes(StandardCharsets.UTF_8))
        additions = additions + s"require ${nameLpOutputFolder}.$nameFormulaeFile as $abbreviationFormulaeFileNoDot;\n"
      }
      singleProof.append(formulaeFileSB)
    }

    val commonProofImports = reqString + additions + cnfReflectionImport
    var proofImports = commonProofImports
    if (!outputSingleFile) {
      val auxiliaryPath = lpOutputPath.resolve(s"$nameAuxiliaryFile.lp")
      if (auxiliaryFileSB.nonEmpty) {
        auxiliaryFileSB.insert(0, commonProofImports + "\n\n")
        Files.write(auxiliaryPath, auxiliaryFileSB.toString.getBytes(StandardCharsets.UTF_8))
        proofImports += s"require open $nameLpOutputFolder.$nameAuxiliaryFile;\n"
      } else {
        // Re-exporting into an existing package can leave an unused generated module.
        Files.deleteIfExists(auxiliaryPath)
        Files.deleteIfExists(lpOutputPath.resolve(s"$nameAuxiliaryFile.lpo"))
      }
    }
    val proofFilePath = if (!outputSingleFile) lpOutputPath.resolve(s"$nameProofFile.lp") else lpOutputPath.resolve(s"$nameLpOutputFolder.lp")
    val proofPreamble = proofHeader + proofImports + "\n\n"
    if (!outputSingleFile){
      proofFileSB.insert(0, proofPreamble)
      Files.write(proofFilePath, proofFileSB.toString.getBytes(StandardCharsets.UTF_8))
    } else {
      val wholeProof = singleProof.append(proofFileSB)
      wholeProof.insert(0, proofPreamble)
      Files.write(proofFilePath, wholeProof.toString.getBytes(StandardCharsets.UTF_8))
    }

    if (!outputSingleFile){
      // create the Makefile and the pkg file
      val pkgFileName = "lambdapi.pkg"
      createLambdapiFiles(lpOutputPath, nameLpOutputFolder, pkgFileName, nameProofFile)
    }
  }

  def proof2LP(state: LocalState):String = {
    val lpContextPlaceholder = "LAMBDAPI_CONTEXT"
    val reqString = s"require open Stdlib.Set Stdlib.Prop Stdlib.Classic Stdlib.FOL Stdlib.HOL Stdlib.Eq Stdlib.Impred Stdlib.FunExt Stdlib.PropExt Stdlib.Nat Stdlib.Bool Stdlib.List Stdlib.String Stdlib.Epsilon $calcRuleLibStr $simpTacLibStr $permLibStr $tptpArithmeticLibStr;\nrequire $lpContextPlaceholder.Signature as S;\nrequire $lpContextPlaceholder.Formulae as F \n\n;"
    val (proofFileSB, _, _, _, _, _) = extractNecessaryFormulas(state, true)
    proofFileSB.insert(0, cnfReflectionImport + reqString)
    val conjName = s"${state.conjecture.annotation.pretty.dropRight(1).split(",", 2)(1)}"
    val finalRule = lpRule(lpConstantTerm(s"$abbreviationFormulaeFile" + conjName), Seq.empty,lpConstantTerm(nameProofFile))
    proofFileSB.append("\n")
    proofFileSB.append(finalRule.pretty)
    proofFileSB.toString()
  }
  def proof2GDVLP(state: LocalState): String = {
    val targetFormulaName = gdvTargetNameFromState(state)
    val (proofFileSB, _, _, _, _, _) = extractNecessaryFormulas(state, true, Some(gdvNegatedConjectureProofName))
    proofFileSB.insert(0, s"$gdvRequireOpenLine\n$cnfReflectionImport")

    val sig = LpSig.fromLeo(state.signature)
    val proofParam = LpTerm.Var[Level.Meta](Name(gdvNegatedConjectureProofName), None)
    val encodedProof = LpTerm.App[Level.Meta](LpTerm.Const[Level.Meta](SymRef.LP(QName.local(nameProofFile))), Seq(Arg.Explicit[Level.Meta](proofParam)))
    val finalRule = Stmt.Rule(LpTerm.Const[Level.Meta](SymRef.LP(QName.in(Prefix.Formula, targetFormulaName))), Seq.empty, LpTerm.Lam[Level.Meta](Name(gdvNegatedConjectureProofName) -> None, encodedProof))
    proofFileSB.append("\n")
    proofFileSB.append(Renderer.stmt(finalRule, sig, RenderOptions(!outputSingleFile, !outputSingleFile, monomorphic)))
    proofFileSB.toString()
  }
}
