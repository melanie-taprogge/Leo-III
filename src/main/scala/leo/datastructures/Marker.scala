package leo.datastructures

import leo.datastructures.TPTP.AnnotatedFormula.FormulaType.FormulaType
import leo.modules.HOLSignature.{LitFalse, LitTrue}
import leo.modules.output.Output

import scala.annotation.tailrec

/////////////////////////////////////////////
// Collection of potentially globally used
// markers/properties.
/////////////////////////////////////////////

/**
 * Formula roles as described by TPTP.
 *
 * @author Alexander Steen
 * @since 11.11.2014
 * @see [[http://www.cs.miami.edu/~tptp/TPTP/SyntaxBNF.html]]
 */
sealed abstract class Role extends Pretty

/**
 * `Role_Axiom`s are accepted, without proof. There is no guarantee that the
 * axioms of a problem are consistent.
 */
case object Role_Axiom extends Role {
  final val pretty = "axiom"
}

/**
 * `Role_Definition`s are intended to define symbols. They are either universally
 * quantified equations, or universally quantified equivalences with an
 * atomic lefthand side.
 */
case object Role_Definition extends Role {
  final val pretty = "definition"
}

/**
 * `Role_Assumption`s can be used like axioms, but must be discharged before a
 * derivation is complete.
 */
case object Role_Assumption extends Role {
  final val pretty = "assumption"
}

/**
 * `Role_Conjecture`s are to be proven from the "axiom"(-like) formulae. A problem
 * is solved only when all "conjecture"s are proven.
 */
case object Role_Conjecture extends Role {
  final val pretty = "conjecture"
}

/**
 * `Negated_Conjecture`s are formed from negation of a "conjecture" (usually
 * in a FOF to CNF conversion).
 */
case object Role_NegConjecture extends Role {
  final val pretty = "negated_conjecture"
}

/**
 * `Role_Type`s define the type globally for one symbol.
 */
case object Role_Type extends Role {
  final val pretty = "type"
}

/**
 * `Role_Plain`s have no specified user semantics.
 */
case object Role_Plain extends Role {
  final val pretty = "plain"
}

/**
 * `Role_Unknown`s are considered an error.
 */
case object Role_Unknown extends Role {
  final val pretty = "unknown"
}

object Role {
  def apply(role: String): Role = role.trim match {
    case "axiom" => Role_Axiom
    case "hypothesis" => Role_Axiom // Note: Implicit mapping to axiom
    case "definition" => Role_Definition
    case "assumption" => Role_Assumption
    case "lemma" => Role_Axiom // Note: Implicit mapping to axiom
    case "theorem" => Role_Axiom // Note: Implicit mapping to axiom
    case "conjecture" => Role_Conjecture
    case "negated_conjecture" => Role_NegConjecture
    case "plain" => Role_Plain
    case "type" => Role_Type
    case "unknown" => Role_Unknown
    case _ => Role_Unknown // Note: fi_* roles are not handled at the moment
  }
}


//////////////////////////////////////////////
//////////////////////////////////////////////


abstract sealed class ClauseOrigin extends Ordered[ClauseOrigin] {
  protected[ClauseOrigin] def priority: Int

  def compare(that: ClauseOrigin): Int = this.priority - that.priority
}
case object FromAxiom extends ClauseOrigin { val priority = 3 }
case object FromConjecture extends ClauseOrigin { val priority = 2 }
case object Derived extends ClauseOrigin { val priority = 1 }




trait ClauseProxy extends Pretty with Prettier {
  def id: Long
  def cl: Clause
  def role: Role
  def annotation: ClauseAnnotation
  def properties: ClauseAnnotation.ClauseProp
  def furtherInfo: FurtherInfo
  override final def pretty: String = s"[$id]:\t${cl.pretty}\t(${annotation.pretty}) (Flags: ${ClauseAnnotation.prettyProp(properties)})"
  override final def pretty(sig: Signature): String = s"[$id]:\t${cl.pretty(sig)}\t(${annotation.pretty}) (Flags: ${ClauseAnnotation.prettyProp(properties)})"
}

case class AnnotatedClause(id: Long, cl: Clause, role: Role, annotation: ClauseAnnotation,
                           var properties: ClauseAnnotation.ClauseProp, var furtherInfo: FurtherInfo) extends ClauseProxy {
  override def equals(o: Any): Boolean = o match {
    case cw: ClauseProxy => cw.id == id // Equality is defined in term of id. This implies that the clauses of two
                                        // annotatedclauses may be equal while the annotatedclauses are not equal.
                                        // This is done due to performance considerations: Clause equality is quite
                                        // expensive to calculate. On the other hand, the unprocessed set will
                                        // contain duplicated clauses now, this will nevertheless be handled by
                                        // subsumption. This way, equality on clauses is only calculated for
                                        // selected clauses.
    case _ => false
  }

  override def hashCode(): Int = id.hashCode()
}

object AnnotatedClause {
  @volatile private var counter: Long = 0

  def apply(cl: Clause, annotation: ClauseAnnotation, propFlag: ClauseAnnotation.ClauseProp, fI: FurtherInfo): AnnotatedClause = {
    counter += 1 // lets try it without sync ... see what happens
    AnnotatedClause(counter, cl, Role_Plain, annotation, propFlag, fI)
  }

  def apply(cl: Clause, r: Role, annotation: ClauseAnnotation, propFlag: ClauseAnnotation.ClauseProp, fI: FurtherInfo): AnnotatedClause = {
    counter += 1 // lets try it without sync ... see what happens
    AnnotatedClause(counter, cl, r, annotation, propFlag, fI)
  }

  def apply(cl: Clause, r: Role, annotation: ClauseAnnotation, propFlag: ClauseAnnotation.ClauseProp): AnnotatedClause = {
    counter += 1 // lets try it without sync ... see what happens
    AnnotatedClause(counter, cl, r, annotation, propFlag, new FurtherInfo())
  }

  def apply(cl: Clause, annotation: ClauseAnnotation, propFlag: ClauseAnnotation.ClauseProp = ClauseAnnotation.PropNoProp): AnnotatedClause =
    apply(cl, Role_Plain, annotation, propFlag, new FurtherInfo())
}

abstract sealed class ClauseAnnotation extends Pretty {
  def fromRule: leo.modules.calculus.CalculusRule
  def parents: Seq[_ <: ClauseProxy]
}

sealed trait QuantPolarity
case object QuantUniv extends QuantPolarity
case object QuantExists extends QuantPolarity

sealed trait QuantStep
final case class SkolemStep(sko: Signature.Key,
                             fVs: Seq[(Int, Type)],
                             ftVs: Seq[Int],
                             polarity: QuantPolarity,
                             position: Option[ClausePosition] = None // Eliminated quantifier in the immediate formula parent.
                           ) extends QuantStep
/** One generalization in its complete intermediate clause context.
  * position.cl is the clause immediately before the generalization; after is
  * its immediate result, before further clausification.
  */
final case class GeneralizationOccurrence(position: ClausePosition,
                                           after: Clause)

sealed trait GeneralizationStep extends QuantStep {
  def occurrence: Option[GeneralizationOccurrence]
  def withOccurrence(value: GeneralizationOccurrence): GeneralizationStep
}

final case class MoveQuantStep(corrChildVar: (Int, Type),
                                polarity: QuantPolarity,
                                // None means occurrence evidence has not been retained.
                                occurrence: Option[GeneralizationOccurrence] = None
                              ) extends GeneralizationStep {
  override def withOccurrence(value: GeneralizationOccurrence): MoveQuantStep =
    copy(occurrence = Some(value))
}

/** A positive type universal opened at its allocated loose type-variable index.
  * Retain the event even when the binder is vacuous and the index disappears.
  */
final case class MoveTypeQuantStep(corrChildTypeVar: Int,
                                    occurrence: Option[GeneralizationOccurrence] = None
                                  ) extends GeneralizationStep {
  override def withOccurrence(value: GeneralizationOccurrence): MoveTypeQuantStep =
    copy(occurrence = Some(value))
}

case class AddInfoCnf(renameHappend: Boolean = false,
                      addInfoQuants: Vector[QuantStep] = Vector.empty)

case class AddInfoCnfConj(idxInConj: Int,
                      numOfClauses: Int)

/** One producer pass preparing a clause for equality factoring. Keep the
  * passes separate: type substitution and eta expansion can each reorder or
  * normalize literals, and their transformations must be replayed in order.
  */
final case class EqFacPreparation(clause: Clause,
                                   literalInfo: Seq[LiteralInfo])

/** Reconstruction data for one ordered equality-factoring occurrence. Literal
  * positions refer to replayParent, before factoring removes either literal.
  */
final case class AddInfoEqFac(otherLit: Literal,
                              maxLit: Literal,
                              uc1: Literal,
                              uc2: Literal,
                              otherLitIndex: Int,
                              maxLitIndex: Int,
                              origTypeSubst: Subst,
                              replayParent: Clause,
                              preparation: Vector[EqFacPreparation],
                              wasSimplified: Boolean)

case class AddInfoPara(withClause: Clause,
                       withIndex: Int,
                       withSide: Literal.Side,
                       intoClause: Clause,
                       intoIndex: Int,
                       intoSide: Literal.Side,
                       intoPosition: Position,
                       intoSubterm: Term,
                       preSimpClause: Clause,
                       // This flag belongs to the exceptional post-inference
                       // branch, not the initial specialization of the premises.
                       typeSubstNeeded: Boolean,
                       // Source scopes are shared: the into parent has already
                       // been renamed past the original with parent's variables.
                       origTypeSubst: Subst,
                       // Traces describe the single substitution pass ending at
                       // withClause and intoClause, in their own literal order.
                       withLiteralInfo: Seq[LiteralInfo],
                       intoLiteralInfo: Seq[LiteralInfo])

/** One definition use at its symbol atom in the enclosing trace's original source.
  * Positions are Leo positions, including type-argument slots in application spines.
  */
final case class DefinitionUse(entry: ExpandedDefinition, position: Position)

/** Uses follow the existing expansion traversal: head before arguments, with
  * arguments visited left to right. Inserted bodies have their own source traces.
  * Replay preserves source structure and normalizes only after all replacements.
  */
final case class DefinitionExpansionTrace(source: Term, uses: Vector[DefinitionUse])

/** Shared generic body after beta normalization and eta expansion, without
  * simplification. Its source trace retains the immutable dependency closure.
  */
final case class ExpandedDefinition(symbol: Signature.Key,
                                    sourceTrace: DefinitionExpansionTrace,
                                    expanded: Term)

/** Exact occurrence changed by one application of a rewrite rule. */
case class RewriteOccurrence(literalIndex: Int,
                             side: Literal.Side,
                             position: Position,
                             redex: Term,
                             contractum: Term)

/** One ordered rewrite application and the exact proof parent justifying it. */
case class AddInfoRewrite(rewriteRuleParentId: Long,
                          rewriteRule: Clause,
                          origTermSubst: Subst = Subst.id,
                          origTypeSubst: Subst = Subst.id,
                          occurrence: Option[RewriteOccurrence] = None)

sealed trait UniTermRhs
case class UniTermByTerm(term: Term,
                         tyVarCount: Int,
                         varmap: Map[Int, String]) extends UniTermRhs
case class UniTermByBoundVar(targetIndex: Int) extends UniTermRhs

case class UniTermSubst(sourceIndex: Int, rhs: UniTermRhs)
sealed trait UniTypeRhs
case class UniTypeByVar(targetIndex: Int) extends UniTypeRhs
case class UniTypeByType(typ: Type) extends UniTypeRhs

case class UniTypeSubst(sourceIndex: Int, rhs: UniTypeRhs)

case class UniSubst(termSubsts: Seq[UniTermSubst] = Seq.empty,
                    typeSubsts: Seq[UniTypeSubst] = Seq.empty)

sealed trait LitNorm

object LitNorm {
  case object TopL extends LitNorm;
  case object TopR extends LitNorm;

  case object BotL extends LitNorm;

  case object BotR extends LitNorm

  case object NegBotL extends LitNorm;

  case object NegBotR extends LitNorm
}

/**
  * @param position Index of the unification Constraint (in reference to the original position in the parent)
  * @param literal The constraint at the producer's current stage. In AddInfoUni annotations made by
  *                UnificationControl, this is the substituted, normalized literal without additional ordering.
  * @param normalization Boolean-equality normalization performed by that substitution, if any.
  *                      It belongs to this original parent position, not a position in the child.
  *                      Producers storing an original constraint leave it empty.
  */
case class UniLitInfo(position: Int,
                      literal: Literal,
                      normalization: Option[LitNorm] = None)

/**
  * Additional information for unification steps where the substituted and deleted literals
  * can be tracked independently of interleaved simplification/decomposition steps.
  * @param subst
  * @param uniLits
  * @param literalTransformations
  * @param origTermSubst Original term substitution, retained for proof reconstruction
  * @param origTypeSubst Original type substitution, retained for proof reconstruction
  */
case class AddInfoUni(subst: UniSubst = UniSubst(),
                      uniLits: Seq[UniLitInfo] = Seq.empty,
                      literalTransformations: LiteralTransformation = LiteralTransformation(),
                      origTermSubst: Subst = Subst.id,
                      origTypeSubst: Subst = Subst.id)

/**
  * Additional Information for Unification processes like DetUniSimp, where operations are applied in an interlaced fashion.
  * In these cases, we need to track the substitution, as we need to reconstruct the clause after its application.
  *
  * @param origTermSubst Original term substitution
  * @param origTypeSubst Original type substitution
  * @param encSubst The enocded term substitution
  * @param literalTransformations Additional information detailing necessary implicitly applied Literal normalisazions
  */
case class AddInfoUniWithSubst(origTermSubst: Subst = Subst.id,
                               origTypeSubst: Subst = Subst.id,
                               encSubst: UniSubst = UniSubst(),
                               literalTransformations: LiteralTransformation = LiteralTransformation())
case class TaggedLit(originId: OriginId, lit: Literal)

sealed trait OriginId
case class Orig(idx: Int) extends OriginId
case class DecompOf(idx: Int, k: Int) extends OriginId

case class DecompInfo(OrigIdx: Int, hdTy: Type, LitTransf: Seq[LiteralInfo])
case class BranchState(lits: Vector[TaggedLit] = Vector.empty, // accumulated kept literals (tagged)
                        decomp: Vector[DecompInfo] = Vector.empty, // origIdx -> produced ids (in decomposed branch))
                        uniLits: Vector[UniLitInfo] = Vector.empty,
                       impTransf: LiteralTransformation = LiteralTransformation()
                      )
case class AddInfoDetUni(uniSubst: AddInfoUniWithSubst = AddInfoUniWithSubst(),
                         branchState: BranchState = BranchState())
case class LiteralInfo(flip: Boolean,
                       normalize: Option[LitNorm]) {
  def changeHappened: Boolean =
    flip || normalize.isDefined
}

/**
  * Infomration necessary for verifying unification steps.
  *
  * Note: The indices given here refer to the position of the literal in the child after substitution, but prior
  * to deletion of constraints and permutations etc. (relevant in case of DetUniSimp).
  *
  * @param flippedLits
  * @param normalizedEq
  */
case class LiteralTransformation(flippedLits: Seq[Int] = Seq.empty,
                                 normalizedEq: Seq[(Int, LitNorm)] = Seq.empty){
  def transforamtionsHappened = flippedLits.nonEmpty || normalizedEq.nonEmpty
}


case class FurtherInfo (val addInfoSimpRule: Option[String] = None,
                        val rwUnderBinder: Boolean = false,
                        unencodableCNF: Boolean = false,
                        cnfInfo: AddInfoCnf = AddInfoCnf(),
                        cnfConjInfo: Option[AddInfoCnfConj] = None,
                        // A false literal was deleted by comparing bodies beneath lambdas.
                        val simpUsedLambdaDistinctness: Boolean = false){
  /** Source decisions for a changed Miniscope result in the uncompressed proof. */
  var miniscopeTrace: Option[MiniscopeTrace] = None
  var edLitBeforeAfter: Seq[(Literal,Literal)] = Seq.empty
  var addInfoBoolExt: Set[(Literal,Seq[Literal])] = Set.empty
  var addInfoSimp: Seq[(Seq[Int],Int)] = Seq.empty
  /** None means that factoring reconstruction metadata was not recorded. */
  var addInfoEqFac: Option[AddInfoEqFac] = None
  var para: Option[AddInfoPara] = None
  var addInfoDefExp:Option[Literal] = None
  /** Source unfolding uses and immutable dependency entries; None means unrecorded. */
  var definitionExpansionTrace: Option[DefinitionExpansionTrace] = None
  var addInfoUniRule: (String,(Literal,Literal)) = ("",(Literal(LitFalse(),false),Literal(LitFalse(),false))) // todo for now I am doing it this way but maybe if i do not need this for other rules as well it would be better to use tuples
  //var addInfoUni: (Seq[(Int,Any,Int,Map[Int,String])],Seq[(Int,Any)]) = (Seq.empty,Seq.empty)
  var addInfoUni: AddInfoUni = AddInfoUni()
  var addInfoDetUni: AddInfoDetUni = AddInfoDetUni()
  var addInfoRw: Seq[AddInfoRewrite] = Seq.empty
  /** Raw clause after all rewrites, before literal ordering and normalization. */
  var addInfoRwFinalResult: Option[RawClause] = None
  var addInfoRwLiteralTransformation: LiteralTransformation = LiteralTransformation()
  var addInfoLiftEq: Seq[Seq[Int]] = Seq.empty
}


object ClauseAnnotation {
  import leo.modules.calculus.CalculusRule
  case class InferredFrom[A <: ClauseProxy](rule: leo.modules.calculus.CalculusRule, cws: Seq[(A, Output)], inferenceInfo: Option[Output] = None) extends ClauseAnnotation {
    def pretty: String = {
      val printInfo = inferenceInfo.map(_.apply()).filter(_.nonEmpty).map("," + _).getOrElse("")
      s"inference(${rule.name},[status(${rule.inferenceStatus.pretty.toLowerCase})$printInfo],[${
      cws.map { case (cw, add) => if (add == null) {
        cw.id
      } else {
        s"${cw.id}:[${add.apply()}]"
      }
      }.mkString(",")
    }])"
    }

    def fromRule: CalculusRule = rule
    def parents: Seq[A] = cws.map(_._1)
  }
  object InferredFrom {
    def apply[A <: ClauseProxy](rule: leo.modules.calculus.CalculusRule, cs: Seq[A]): ClauseAnnotation =
      InferredFrom(rule, cs.map((_, null)))

    def apply[A <: ClauseProxy](rule: leo.modules.calculus.CalculusRule, c: A): ClauseAnnotation =
      InferredFrom(rule, Seq((c,null)))
  }

  /**
    * A rule that compresses a linear sequence of CalculusRule Applications to
    * one singe application, queuing all of the Rules together.
    *
    */
  case class CompressedRule[A <: ClauseProxy](rules : Seq[(leo.modules.calculus.CalculusRule, Output)], annotation : ClauseAnnotation) extends ClauseAnnotation {
    final val pretty : String = {
      val sb : StringBuilder = new StringBuilder
      val remainingBrackets : StringBuilder = new StringBuilder
      val it = rules.iterator
      while(it.hasNext){
        val (rule, info) = it.next()
        remainingBrackets.append(')')
        sb.append("inference(")
        sb.append(rule.name)
        sb.append(",[status(")
        sb.append(rule.inferenceStatus.pretty.toLowerCase)
        sb.append(")]")
        if(info != null && info.apply() != "") remainingBrackets.insert(0, s":[${info.apply()}]")
        sb.append(", ")
      }
      sb.append(annotation.pretty)
      sb.append(remainingBrackets)
      sb.toString()
    }
    final val fromRule : CalculusRule = annotation.fromRule
    final def parents = annotation.parents
  }

  case object NoAnnotation extends ClauseAnnotation {
    final val pretty: String = ""
    final val fromRule: CalculusRule = null
    final def parents = Seq.empty
  }
  case class FromFile(fileName: String, formulaName: String) extends ClauseAnnotation {
    final def pretty: String = s"file('$fileName',${leo.modules.output.escapeTPTPName(formulaName)})"
    final val fromRule: CalculusRule = null
    final def parents = Seq.empty
  }
  case class FromSystem[A <: ClauseProxy](hint: String, parents: Seq[A], info: Option[Output] = None) extends ClauseAnnotation {
    val printInfo = if (info.isDefined) s",[${info.map(_.apply()).get}]" else ""
    val printParents = if (parents.nonEmpty) s",[${parents.map(_.id).mkString(",")}]" else ""
    final def pretty = s"introduced($hint$printInfo$printParents)"
    final val fromRule: CalculusRule = null
  }

  type ClauseProp = Int
  final val PropNoProp: ClauseProp = 0
  final val PropUnified: ClauseProp = 1
  final val PropBoolExt: ClauseProp = 2
  final val PropSOS: ClauseProp = 4
  final val PropNeedsUnification: ClauseProp = 8
  final val PropFuncExt: ClauseProp = 16
  final val PropShallowSimplified: ClauseProp = 32
  final val PropFullySimplified: ClauseProp = 64

  final def prettyProp(prop: ClauseProp): String = {
    val sb = new StringBuilder
    if (isPropSet(PropUnified, prop)) sb.append(" U ")
    if (isPropSet(PropBoolExt, prop)) sb.append(" BE ")
    if (isPropSet(PropSOS, prop)) sb.append(" SOS ")
    if (isPropSet(PropNeedsUnification, prop)) sb.append(" NU ")
    if (isPropSet(PropFuncExt, prop)) sb.append(" FE ")

    if (isPropSet(PropShallowSimplified, prop)) sb.append(" S- ")
    else if (isPropSet(PropFullySimplified, prop)) sb.append(" S+ ")

    sb.toString()
  }
}


//////////////////////////////////////////////
//////////////////////////////////////////////


/**
  * Marker type for the 'language level' of input problems. Used in the prover state to record
  * what kind of problem was given to the system. Can be one of:
  *   - [[Lang_Prop]] for CNF problems,
  *   - [[Lang_FO]] for FOF problems,
  *   - [[Lang_ManySortedFO]] for TFF problems,
  *   - [[Lang_HO]] for TH0 problems,
  *   - [[Lang_Mixed]] for mixed input problems (the maximal level is recorded as argument), and
  *   - [[Lang_Unknown]] for an (yet) unknown kind of problem (replaces null value).
  *
  * @author Alexander Steen
 */
sealed abstract class LanguageLevel extends TotalPreorder[LanguageLevel] with Pretty {
  def flatten: LanguageLevel = this
}
object LanguageLevel {
  final def fromFormulaType(formulaType: FormulaType): LanguageLevel = formulaType match {
    case leo.datastructures.TPTP.AnnotatedFormula.FormulaType.THF => Lang_HO
    case leo.datastructures.TPTP.AnnotatedFormula.FormulaType.TFF => Lang_ManySortedFO
    case leo.datastructures.TPTP.AnnotatedFormula.FormulaType.FOF => Lang_FO
    case leo.datastructures.TPTP.AnnotatedFormula.FormulaType.CNF => Lang_Prop
    case leo.datastructures.TPTP.AnnotatedFormula.FormulaType.TPI => Lang_Unknown
  }
}

case object Lang_Prop extends LanguageLevel {
  @tailrec final def compare(that: LanguageLevel): Int = that match {
    case Lang_Unknown => 1
    case Lang_Prop => 0
    case Lang_Mixed(greatest) => compare(greatest)
    case _ => -1
  }
  final def pretty: String = "propositional (TPTP CNF)"
}

case object Lang_FO extends LanguageLevel {
  @tailrec final def compare(that: LanguageLevel): Int = that match {
    case Lang_Unknown => 1
    case Lang_Prop => 1
    case Lang_FO => 0
    case Lang_ManySortedFO | Lang_HO => -1
    case Lang_Mixed(greatest) => compare(greatest)
  }
  final def pretty: String = "first-order (TPTP FOF)"
}

case object Lang_ManySortedFO extends LanguageLevel {
  @tailrec final def compare(that: LanguageLevel): Int = that match {
    case Lang_Prop | Lang_FO | Lang_Unknown => 1
    case Lang_ManySortedFO => 0
    case Lang_HO => -1
    case Lang_Mixed(greatest) => compare(greatest)
  }
  final def pretty: String = "typed first-order (TPTP TFF)"
}

case object Lang_HO extends LanguageLevel {
  @tailrec final def compare(that: LanguageLevel): Int = that match {
    case Lang_HO => 0
    case Lang_Mixed(greatest) => compare(greatest)
    case _ => 1
  }
  final def pretty: String = "higher-order (TPTP THF)"
}

final case class Lang_Mixed(greatest: LanguageLevel) extends LanguageLevel {
  def compare(that: LanguageLevel): Int = greatest.compare(that)

  def pretty: String = s"mixed-order [with most expressive language: ${greatest.pretty}]"
  override def flatten: LanguageLevel = greatest
}

case object Lang_Unknown extends LanguageLevel {
  final def compare(that: LanguageLevel): Int = that match {
    case Lang_Unknown => 0
    case _ => -1
  }
  def pretty: String = s"of unsupported format"
}


//////////////////////////////////////////////
//////////////////////////////////////////////
