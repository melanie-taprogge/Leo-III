package leo.modules.output.LPoutput

import leo.datastructures.{Kind, Signature, Term, Type, TypeSkolemStep}
import leo.modules.Proof
import leo.modules.HOLSignature.{Not, TyForall}
import leo.modules.calculus.CnfSkolem
import leo.modules.output.LPoutput.LpTacticUtil.PatternBuilder
import leo.modules.output.LPoutput.NewLpDatastructures._

import scala.collection.mutable
import scala.util.control.NonFatal

/** Prepare LP-only choice definitions; declaration ordering and emission belong to the caller. */
object TypeSkolemDefinitions {
  final case class Prepared(definition: Stmt.Definition, dependencies: Set[Signature.Key])

  def prepare(proof: Proof, sig: LpSig): Either[String, Map[Signature.Key, Prepared]] = {
    val definitions = mutable.Map.empty[Signature.Key, Option[Prepared]]
    val steps = proof.iterator.filter(_.annotation.fromRule == CnfSkolem)
    while (steps.hasNext) {
      val step = steps.next()
      def diagnostic(reason: String): String = s"Type Skolemization step ${step.id}: $reason"
      step.furtherInfo.cnfInfo.addInfoQuants match {
        case Vector(info: TypeSkolemStep) =>
          if (step.annotation.parents.size != 1 || info.position.cl != step.annotation.parents.head.cl)
            return Left(diagnostic("expected a position in the single formula parent"))
          val result = try prepareDefinition(info, sig) catch {
            case NonFatal(error) => Left(s"cannot prepare choice definition: ${error.getMessage}")
          }
          result match {
            case Left(reason) => return Left(diagnostic(reason))
            case Right((key, prepared)) =>
              if (definitions.get(key).exists(_ != prepared))
                return Left(diagnostic(s"conflicting choice definitions for ${sig.orig(key).name}"))
              definitions.update(key, prepared)
          }
        case records if step.annotation.parents.size == 1 || records.exists(_.isInstanceOf[TypeSkolemStep]) =>
          return Left(diagnostic("expected exactly one type-Skolem record"))
        case _ => () // Term-Skolem definitions already have their own preparation path.
      }
    }
    Right(definitions.iterator.collect { case (key, Some(prepared)) => key -> prepared }.toMap)
  }

  private def prepareDefinition(info: TypeSkolemStep, sig: LpSig):
      Either[String, (Signature.Key, Option[Prepared])] = {
    val (key, arguments) = info.skolem match {
      case Type.BaseType(key) => (key, Seq.empty[Type])
      case Type.ComposedType(key, arguments) => (key, arguments)
      case _ => return Left("replacement must be a type constructor applied to its dependencies")
    }
    if (info.tyFVs.exists(_ <= 0) || info.tyFVs.distinct != info.tyFVs ||
        arguments != info.tyFVs.map(Type.mkVarType))
      return Left("replacement arguments do not match the ordered type dependencies")
    val expectedKind = info.tyFVs.foldRight(Kind.TYPE: Kind)((_, rest) => Kind.mkFunKind(Kind.TYPE, rest))
    if (!sig.orig.typeConstructors.contains(key) || !sig.typeNames.contains(key) ||
        sig.orig(key)._kind != expectedKind)
      return Left("Skolem constructor kind does not match its type dependencies")

    val selected = PatternBuilder.prepareClausePositionPattern(info.position) match {
      case Right(context) => context.selectedTerm
      case Left(PatternBuilder.RewriteUnderTypeBinderReason) => return Right(key -> None)
      case Left(reason) => return Left(reason)
    }
    val predicate = selected match {
      case TyForall(predicate @ Term.TypeLambda(_)) => predicate
      case _ => return Left("recorded position must select a universal type quantifier")
    }
    if (!selected.tyFV.subsetOf(info.tyFVs.toSet))
      return Left("predicate has free types absent from the recorded dependencies")
    // Keep an ordinary declaration when choice cannot be defined. Replay
    // rejects the same unsupported dependencies and positions locally.
    if (selected.fv.nonEmpty) return Right(key -> None)

    val occupied = mutable.Set.empty[String] ++ sig.reserved ++
      sig.termNames.valuesIterator.map(_.local.value) ++ sig.typeNames.valuesIterator.map(_.local.value)
    def fresh(base: String): Name = {
      val name = LpSig.freshIfNeeded(base, occupied)
      occupied += name
      Name(name)
    }
    val parameters = info.tyFVs.map(index => fresh(TypeEncoding.tyVar2LP(index).value))
    val boundName = fresh("T")
    val boundIndex = info.tyFVs.maxOption.getOrElse(0) + 1
    val opened = Term.mkTypeApp(predicate, Type.mkVarType(boundIndex)).betaNormalize
    val instances = (info.tyFVs.zip(parameters) :+ (boundIndex -> boundName)).map {
      case (index, name) => index -> OlMonoType.TyVar(name)
    }.toMap
    val body = TermEncoding.term2LP(Not(opened), Map.empty,
      typeVars = TypeVariableContext(instances, replaceUnknown = false))
    val choicePredicate = LpTerm.Lam[Level.Meta](boundName -> Some(LpType.LpSet), LpTerm.Obj(body))
    val choice = LpTerm.App(LogicConst.cTypeChoice, Seq(Arg.Explicit(choicePredicate)))
    val definition = Stmt.Definition(sig.typeNames(key).local,
      parameters.map(_ -> LpType.LpSet), Some(LpType.LpSet), Stmt.DefBody.LpTermBody(choice))
    Right(key -> Some(Prepared(definition, opened.symbols.distinct ++ opened.typeSymbols)))
  }
}
