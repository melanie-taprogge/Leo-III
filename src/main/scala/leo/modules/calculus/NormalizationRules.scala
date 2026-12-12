package leo.modules.calculus

import leo._
import leo.datastructures.Clause.asTerm
import leo.datastructures.Term.{:::>, TypeLambda, mkReal}
import leo.datastructures.Term.local._
import leo.datastructures.{Clause, Literal, Subst, Type, _}
import leo.modules.HOLSignature.{!===, &, ===, Choice, Exists, Forall, Impl, LitFalse, LitTrue, Not, TyForall, |||}
import leo.modules.output.{SZS_EquiSatisfiable, SZS_Theorem, SuccessSZS, ToTHF}

import scala.annotation.{switch, tailrec}
import scala.collection.immutable.BitSet
import scala.collection.mutable

/**
  * Created by lex on 5/12/16.
  */

////////////////////////////////////////////////////////////////
////////// Normalization
////////////////////////////////////////////////////////////////

final class RewriteState {
  var rewriteUnderBinderHappened: Boolean = false
  var beqondOuterQuantifiers: Boolean = false
  var skolemTerms: Vector[QuantStep] = Vector.empty
  var renamed: Boolean = false
}
object DefExpSimp extends CalculusRule {
  final val name = "defexp_and_simp_and_etaexpand"
  final val inferenceStatus = SZS_Theorem

  final def apply(t: Term)(implicit sig: Signature): Term = {
    val symb: Set[Signature.Key] = Set(sig("?").key, sig("&").key, sig("=>").key)
    Simp.normalize(t.δ_expand_upTo(symb).betaNormalize.etaExpand)
  }

  final case class ExpansionResult(simplified: Term, expanded: Term, rwUnderBinder: Boolean,
                                   trace: DefinitionExpansionTrace)

  final def apply_andTrack(t: Term)(implicit sig: Signature): (Term, Boolean, Term) = {
    val symb: Set[Signature.Key] = Set(sig("?").key, sig("&").key, sig("=>").key)
    finishExpansion(t.δ_expand_upTo(symb))
  }

  final def apply_andTrack(t: Term, context: DefinitionExpansionContext)
                         (implicit sig: Signature): (Term, Boolean, Term) = {
    val result = applyWithTrace(t, context)
    (result.simplified, result.rwUnderBinder, result.expanded)
  }

  final def applyWithTrace(t: Term, context: DefinitionExpansionContext)
                         (implicit sig: Signature): ExpansionResult = {
    context.checkSignature(sig)
    val symb: Set[Signature.Key] = Set(sig("?").key, sig("&").key, sig("=>").key)
    val uses = Vector.newBuilder[DefinitionUse]
    val raw = t.δ_expand_upTo(symb, Some(context), Position.root, Some(uses))
    val trace = DefinitionExpansionTrace(t, uses.result())
    val (simplified, rwUnderBinder, expanded) = finishExpansion(raw)
    ExpansionResult(simplified, expanded, rwUnderBinder, trace)
  }

  private def finishExpansion(raw: Term)(implicit sig: Signature): (Term, Boolean, Term) = {
    val expanded = raw.betaNormalize.etaExpand
    val (simplified, rwUnderBinder) = Simp.normalize_rwUnderBinder(expanded)
    (simplified, rwUnderBinder, expanded)
  }

  final def apply(cl: Clause)(implicit sig: Signature): Clause = {
    val litsIt = cl.lits.iterator
    var newLits: Seq[Literal] = Vector()
    while (litsIt.hasNext) {
      val lit = litsIt.next()
      if (lit.equational) {
        newLits = newLits :+ Simp(Literal.mkOrdered(apply(lit.left), apply(lit.right), lit.polarity)(sig)._1)
      } else {
        newLits = newLits :+ Simp(Literal(apply(lit.left), lit.polarity))
      }
    }
    Clause(newLits)
  }
}


// TODO: Encode origin of boolext clauses so that they are not paramodulated
// with its ancestor clause.

object PolaritySwitch extends CalculusRule {
  final val name = "polarity_switch"
  final val inferenceStatus = SZS_Theorem
  final def canApply(t: Term): Boolean = t match {
    case Not(_) => true
    case _ => false
  }
  final def canApply(l: Literal): Boolean = canApply(l.left) || canApply(l.right)

  final def apply(t: Term): Term = t match {
    case Not(t2) => t2
    case _ => t
  }

  final def apply(l: Literal): Literal = if (l.equational) {
    (l.left, l.right) match {
      case (Not(l2), Not(r2)) => Literal(l2, r2, l.polarity, l.oriented)
      case _ => l
    }
  } else {
    l.left match {
      case Not(l2) => Literal(l2, !l.polarity)
      case _ => l
    }
  }
}

/**
  * Created by mwisnie on 11.04.16.
  */

object CnfSkolem extends CalculusRule{
  final val name: String = "skolemize"
  final val inferenceStatus = SZS_EquiSatisfiable // todo: the remaining cnf becomes theorem now, right?

  // todo: move some of the implementation here?

}
object CnfConj extends CalculusRule{
  final val name: String = "cnfConj"
  final val inferenceStatus = SZS_Theorem

  @inline final def canApply(cls: Seq[Clause]): Boolean = cls.size > 1

  final def apply(cls0 : Seq[Clause]): (Clause, Set[(Clause, AddInfoCnfConj)]) = {
    import scala.collection.mutable.LinkedHashMap
    val unquantifiedClauses = cls0.map(c => CoreCNF.disjunctionOf(c.lits.map(Literal.asTerm(_))))
    val conjCl =  Clause(Literal(CoreCNF.conjunctionOf(unquantifiedClauses),true))

    val clauseCount = cls0.length
    val seen = LinkedHashMap.empty[Clause, AddInfoCnfConj]
    var idx = 0
    val it = cls0.iterator
    while (it.hasNext) {
      val c = it.next()
      if (!seen.contains(c)) seen += (c -> AddInfoCnfConj(idx, clauseCount))
      idx += 1
    }
    val uniqWithFirstIdx = seen.toSet

    (conjCl,uniqWithFirstIdx)
  }
}

/**
  * Created by mwisnie on 11.04.16.
  */
object  StepCNF extends CalculusRule {
  final val name: String = "cnf"
  final val inferenceStatus = SZS_Theorem

  trait CNF
  case class Alpha(l : Literal, r : Literal) extends CNF
  case class Beta(l : Literal, r : Literal) extends CNF
  case class One(l : Literal) extends CNF
  case class None(l : Literal) extends CNF


  final def canApply(l: Literal): Boolean = if (!l.equational) {
    l.left match {
      case Not(t) => true
      case s ||| t => true
      case s & t => true
      case s Impl t => true
      //      case s <=> t => true
      case Forall(ty :::> t) => true
      case Exists(ty :::> t) => true
      case _ => false
    }
  } else false

  final def canApply(ls : Seq[Literal]) : Boolean = ls exists canApply
  //FIXME: Do not duplicate free vars. See FullCNF for solution.
  final def apply(vargen : leo.modules.calculus.FreshVarGen,l : Literal)(implicit sig: Signature) : CNF = if(!l.equational){
    l.left match {
      case Not(t) => One(Literal(t, !l.polarity))
      case &(lt,rt) if l.polarity => Alpha(Literal(lt,true), Literal(rt,true))
      case &(lt,rt) if !l.polarity => Beta(Literal(lt,false), Literal(rt, false))
      case |||(lt,rt) if l.polarity => Beta(Literal(lt,true), Literal(rt, true))
      case |||(lt,rt) if !l.polarity => Alpha(Literal(lt,false), Literal(rt,false))
      case Impl(lt,rt) if l.polarity => Beta(Literal(lt,false), Literal(rt, true))
      case Impl(lt,rt) if !l.polarity => Alpha(Literal(lt,true), Literal(rt,false))
      case Forall(a@(ty :::> t)) if l.polarity => val newVar = vargen(ty); One(Literal(Term.mkTermApp(a, newVar).betaNormalize, true))
      case Forall(a@(ty :::> t)) if !l.polarity => val sko = leo.modules.calculus.skTermDefined(a, vargen.existingVars, vargen.existingTyVars,true)(sig)._1; One(Literal(Term.mkTermApp(a, sko).betaNormalize, false))
      case Exists(a@(ty :::> t)) if l.polarity => val sko = leo.modules.calculus.skTermDefined(a, vargen.existingVars, vargen.existingTyVars,false)(sig)._1; One(Literal(Term.mkTermApp(a, sko).betaNormalize, true))
      case Exists(a@(ty :::> t)) if !l.polarity => val newVar = vargen(ty); One(Literal(Term.mkTermApp(a, newVar).betaNormalize, false))
      case _ => None(l)
    }
  } else None(l)


  final def step(vargen : leo.modules.calculus.FreshVarGen, ls : Seq[Literal])(implicit sig: Signature) : Seq[Seq[Literal]] = {
    val (norm, l+:rest) = ls.span(l => !canApply(l))
    val c = norm ++ rest
    apply(vargen, l)(sig) match {
      case Alpha(a,b) =>  Seq(a +: c, b +: c)
      case Beta(a,b)  => Seq(a +: b +: c)
      case One(a)     => Seq(a +: c)
      case None(a)    => Seq(ls)
    }
  }

  /**
    * Searches the first Clause and the first Literal, that are not in cnf and applies one rule to them.
    *
    * @param vargen
    * @param ls Sequence of clauses
    * @return A sequence of the same clauses, where one literal was applied with cnf
    */
  final def apply(vargen : leo.modules.calculus.FreshVarGen, ls : Seq[Seq[Literal]])(implicit sig: Signature) : Seq[Seq[Literal]] = {
    val (norm, rest) = ls.span(ls1 => !canApply(ls1))
    rest match {
      case Seq()  => ls
      case (a +: c) => (c ++ step(vargen,a)(sig)) ++ norm
    }
  }

  final def exhaust(c : Clause)(implicit sig: Signature) : Seq[Clause] = {
    var ls = Seq(c.lits)
    val vargen = freshVarGen(c)
    while(ls exists canApply){
      ls = apply(vargen, ls)(sig)
    }
    ls.map(ls1 => Clause(ls1))
  }
}

object CoreCNF {
  type FVs = Seq[(Int, Type)]
  type TyFVS = Seq[Int]
  final case class RenamingConfig(
                                   cashExtracts: mutable.Map[Term, (Term, Boolean, Boolean)],
                                   threshold: Int
                                 )

  sealed trait CnfFragment
  final case class Ready(clauses: Seq[Seq[Literal]]) extends CnfFragment
  // Retain the immediate children before their recursive clausification.
  final case class Append(left: CnfFragment, right: CnfFragment,
                          before: Option[(Literal, Literal)] = None) extends CnfFragment
  final case class Product(left: CnfFragment, right: CnfFragment) extends CnfFragment


  sealed trait SkolemData
  final case class TermSkolemData(skolem: Term, fvs: FVs, tyFVs: TyFVS) extends SkolemData
  final case class TypeSkolemData(skolem: Type, tyFVs: TyFVS) extends SkolemData
  final case class Skolemized(
    before: Literal,
    after: Literal,
    data: SkolemData,
    body: CnfFragment,
    addInfo: Option[SkolemStep] = None
  ) extends CnfFragment

  final case class Renamed(before: Literal,
                           after: CnfFragment,
                          ) extends CnfFragment
  final case class MovedQuant(before: Literal,
                              after: Option[Literal],
                              body: CnfFragment,
                              addInfo: Option[GeneralizationStep] = None) extends CnfFragment

  private[calculus] final def `++_delayed`(left: CnfFragment, right: CnfFragment): CnfFragment =
    Append(left, right)

  private[calculus] final def mulitply_delayed(left: CnfFragment, right: CnfFragment): CnfFragment =
    (left, right) match {
      case (Ready(xs), Ready(ys)) => Ready(multiply(xs, ys))
      case _ => Product(left, right)
    }

  private[calculus] final def apply(vargen: leo.modules.calculus.FreshVarGen,
                                    renaming: Option[RenamingConfig], cl: Clause)
                                   (implicit sig: Signature): CnfResolution = {
    val it = cl.lits.iterator
    val delayedCNF = if (it.hasNext) {
      var acc = apply0(vargen.existingVars, vargen.existingTyVars, vargen, renaming, it.next())
      while (it.hasNext) {
        val nextFragment = apply0(vargen.existingVars, vargen.existingTyVars, vargen, renaming, it.next())
        acc = mulitply_delayed(acc, nextFragment)
      }
      acc
    } else Ready(Seq(Seq.empty))
    cnfFragment2Clause(cl, delayedCNF)
  }

  @inline
  final private[calculus] def apply0(fvs: FVs, tyFVs: TyFVS, vargen: leo.modules.calculus.FreshVarGen, renaming: Option[RenamingConfig], l: Literal)(implicit sig: Signature): CnfFragment = if (!l.equational) {
    renaming match {
      case Some(config) if FormulaRenaming.canApply(l, config.threshold) =>
        val (replLit, defl1, defl2) = FormulaRenaming.apply(l, config.cashExtracts)
        if (defl1 == null && defl2 == null) {
          Renamed(l, apply0(fvs, tyFVs, vargen, renaming, replLit))
        } else {
          assert(defl1 != null && defl2 != null, "Non consistent definition returend in formula renaming.")
          Renamed(l, Append(apply0(fvs, tyFVs, vargen, renaming, replLit),
            mulitply_delayed(apply0(fvs, tyFVs, vargen, renaming, defl1),
              apply0(fvs, tyFVs, vargen, renaming, defl2)),
            Some((replLit, Literal(|||(Literal.asTerm(defl1), Literal.asTerm(defl2)), true)))))
        }
      case _ =>
        def append(left: Literal, right: Literal): CnfFragment =
          Append(apply0(fvs, tyFVs, vargen, renaming, left),
            apply0(fvs, tyFVs, vargen, renaming, right), Some((left, right)))

        l.left match {
          case Not(t) => apply0(fvs, tyFVs, vargen, renaming, Literal(t, !l.polarity))
          case &(lt, rt) if l.polarity => append(Literal(lt, true), Literal(rt, true))
          case &(lt, rt) if !l.polarity => mulitply_delayed(apply0(fvs, tyFVs, vargen, renaming, Literal(lt, false)), apply0(fvs, tyFVs, vargen, renaming, Literal(rt, false)))
          case |||(lt, rt) if l.polarity => mulitply_delayed(apply0(fvs, tyFVs, vargen, renaming, Literal(lt, true)), apply0(fvs, tyFVs, vargen, renaming, Literal(rt, true)))
          case |||(lt, rt) if !l.polarity => append(Literal(lt, false), Literal(rt, false))
          case Impl(lt, rt) if l.polarity => mulitply_delayed(apply0(fvs, tyFVs, vargen, renaming, Literal(lt, false)), apply0(fvs, tyFVs, vargen, renaming, Literal(rt, true)))
          case Impl(lt, rt) if !l.polarity => append(Literal(lt, true), Literal(rt, false))
          case Forall(a@(ty :::> t)) if l.polarity =>
            if (false /*ty == o*/ ) { // present but inactive in the former fullCNF implementation
              `++_delayed`(apply0(fvs, tyFVs, vargen, renaming, Literal(Term.mkTermApp(a, LitTrue).betaNormalize.etaExpand, true)), apply0(fvs, tyFVs, vargen, renaming, Literal(Term.mkTermApp(a, LitFalse).betaNormalize.etaExpand, true)))
            } else {
              val v = vargen.next(ty)
              val litAfter = Literal(Term.mkTermApp(a, Term.mkBound(v._2, v._1)).betaNormalize.etaExpand, true)
              val next = apply0(v +: fvs, tyFVs, vargen, renaming, litAfter)
              MovedQuant(l, Some(litAfter), next, Some(MoveQuantStep(v, QuantUniv)))
            }

          case Forall(a@(ty :::> t)) if !l.polarity =>
            val sko = leo.modules.calculus.skTermDefined(a, fvs, tyFVs, true)
            val data = TermSkolemData(sko._1, fvs, tyFVs)
            val litAfter = Literal(Term.mkTermApp(a, sko._1).betaNormalize.etaExpand, false)
            val next = apply0(fvs, tyFVs, vargen, renaming, litAfter)
            Skolemized(l,litAfter,data,next,Some(sko._2))

          case Exists(a@(ty :::> t)) if l.polarity =>
            val sko = leo.modules.calculus.skTermDefined(a, fvs, tyFVs, false)
            val data = TermSkolemData(sko._1, fvs, tyFVs)
            val litAfter = Literal(Term.mkTermApp(a, sko._1).betaNormalize.etaExpand, true)
            val next = apply0(fvs, tyFVs, vargen, renaming, litAfter)
            Skolemized(l,litAfter,data,next,Some(sko._2))

          case Exists(a@(ty :::> t)) if !l.polarity =>
            if (false /*ty == o*/ ) { // present but inactive in the former fullCNF implementation
              `++_delayed`(apply0(fvs, tyFVs, vargen, renaming, Literal(Term.mkTermApp(a, LitTrue).betaNormalize.etaExpand, false)), apply0(fvs, tyFVs, vargen, renaming, Literal(Term.mkTermApp(a, LitFalse).betaNormalize.etaExpand, false)))
            } else {
              val v = vargen.next(ty)
              val litAfter = Literal(Term.mkTermApp(a, Term.mkBound(v._2, v._1)).betaNormalize.etaExpand, false)
              val next = apply0(v +: fvs, tyFVs, vargen, renaming, litAfter)
              MovedQuant(l, Some(litAfter), next, Some(MoveQuantStep(v, QuantExists)))
            }
          case TyForall(a@TypeLambda(t)) if l.polarity =>
            val ty = vargen.next()
            val litAfter = Literal(Term.mkTypeApp(a, Type.mkVarType(ty)).betaNormalize.etaExpand, true)
            val next = apply0(fvs, ty +: tyFVs, vargen, renaming, litAfter)
            MovedQuant(l, Some(litAfter), next, Some(MoveTypeQuantStep(ty)))

          case TyForall(a@TypeLambda(t)) if !l.polarity =>
            val sko = leo.modules.calculus.skType(tyFVs)
            val data = TypeSkolemData(sko,tyFVs)
            val litAfter = Literal(Term.mkTypeApp(a, sko).betaNormalize.etaExpand, false)
            val next = apply0(fvs, tyFVs, vargen, renaming, litAfter)
            Skolemized(l, litAfter, data, next)

          case _ => Ready(Seq(Seq(l)))
        }
    }
  } else {
    Ready(Seq(Seq(l)))
  }

  private[calculus] final def multiply[A](l: Seq[Seq[A]], r: Seq[Seq[A]]): Seq[Seq[A]] = {
    var acc: Seq[Seq[A]] = Vector()
    val itl = l.iterator
    while (itl.hasNext) {
      val llist = itl.next()
      val itr = r.iterator
      while (itr.hasNext) {
        val rlist = itr.next()
        acc = acc :+ (llist ++ rlist)
      }
    }
    acc
  }

  // References are 0 for the input and 1-based indices into the ordered step list.
  sealed trait CnfStep {
    def after: Clause
    def parent: Int
  }
  final case class CnfSegment(after: Clause, parent: Int, addInfo: AddInfoCnf) extends CnfStep
  final case class Projection(after: Clause, parent: Int, selection: AddInfoCnfConj) extends CnfStep
  final case class Skolemization(after: Clause, parent: Int, data: SkolemData,
                                position: ClausePosition, addInfo: AddInfoCnf) extends CnfStep

  final case class CnfResolution(clauses: Seq[Clause], steps: Seq[CnfStep], clauseParents: Seq[Int])

  private sealed trait CnfAction
  private final case class Generalize(addInfo: GeneralizationStep) extends CnfAction
  private final case class Skolemize(data: SkolemData, addInfo: Option[SkolemStep]) extends CnfAction
  private case object Rename extends CnfAction

  private final case class NextCnfEvent(afterFormula: Term,
                                        remainingFragment: CnfFragment,
                                        position: Position,
                                        action: CnfAction)

  /** Combine source-ordered metadata consumed within one residual CNF segment. */
  private def mergeCnfInfo(left: AddInfoCnf, right: AddInfoCnf): AddInfoCnf =
    AddInfoCnf(renameHappend = left.renameHappend || right.renameHappend,
      addInfoQuants = left.addInfoQuants ++ right.addInfoQuants)

  final def cnfFragment2Clause(input: Clause, delayedCNF: CnfFragment): CnfResolution = {
    val steps = mutable.ArrayBuffer.empty[CnfStep]
    val clauses = Vector.newBuilder[Clause]
    val clauseParents = Vector.newBuilder[Int]

    def emit(step: CnfStep): Int = {
      steps += step
      steps.size
    }

    // Only descend through exposed conjunctions, never through a Product or binder.
    def conjuncts(fragment: CnfFragment, before: Option[Literal] = None): Seq[(CnfFragment, Option[Literal])] = fragment match {
      // Summarize adjacent conjunction-producing operations, stopping at
      // disjunctions and quantifier/renaming markers.
      case Append(left, right, Some((beforeLeft, beforeRight))) =>
        conjuncts(left, Some(beforeLeft)) ++ conjuncts(right, Some(beforeRight))
      case Append(left, right, None) if before.isEmpty => conjuncts(left) ++ conjuncts(right)
      case Ready(cs) if before.isEmpty && cs.size > 1 => cs.map(c => (Ready(Seq(c)), None))
      case _ => Vector((fragment, before))
    }

    def reconstruct(initial: Clause, initialFragment: CnfFragment, initialParent: Int): Unit = {
      var currentClause = initial
      var parent = initialParent
      var fragment = initialFragment
      var cnfInfo = AddInfoCnf()

      /** If the currentClause differs from the given clause, emit a CNFStep and set the
        * given clause as currentClause */
      def finishSegment(after: Clause): Unit = {
        if (currentClause != after) {
          parent = emit(CnfSegment(after, parent, cnfInfo))
          currentClause = after
        }
        cnfInfo = AddInfoCnf()
      }

      while (true) {
        val parts = conjuncts(fragment)

        // if we encounter top-level conjunctions, prepare for the emission of a projection-step
        if (parts.size > 1) {
          val children = parts.map {
            case (_, Some(before)) => Clause(before)
            case (Ready(Seq(lits)), None) => Clause(lits)
            case (part, None) => Clause(Literal(pendingFormula(part), true))
          }
          // Canonicalize the conjunction before applying the existing indexed selection.
          val conjunction = Clause(Literal(conjunctionOf(children.map(c =>
            disjunctionOf(c.lits.map(Literal.asTerm(_))))), true))
          finishSegment(conjunction)
          val conjunctionParent = parent
          parts.zip(children).zipWithIndex.foreach { case (((part, _), child), index) =>
            // emit the projection step
            val selected = emit(Projection(child, conjunctionParent, AddInfoCnfConj(index, parts.size)))
            // continue processing each branch individually
            reconstruct(child, part, selected)
          }
          return
        }

        val (beforeFormula, consumed, info, next) = extractNext(fragment)
        cnfInfo = mergeCnfInfo(cnfInfo, info)
        next match {
          case Some(event) =>
            event.action match {
              case Rename =>
                cnfInfo = cnfInfo.copy(renameHappend = true)
              case Generalize(quantInfo) =>
                val eventBefore = Clause(Literal(beforeFormula, true))
                val eventAfter = Clause(Literal(event.afterFormula, true))
                val position = ClausePosition(eventBefore, 0, Literal.leftSide, event.position)
                val occurrence = GeneralizationOccurrence(position, eventAfter)
                cnfInfo = cnfInfo.copy(addInfoQuants = cnfInfo.addInfoQuants :+
                  quantInfo.withOccurrence(occurrence))
              case Skolemize(data, addInfo) =>
                val eventBefore = Clause(Literal(beforeFormula, true))
                val eventAfter = Clause(Literal(event.afterFormula, true))
                finishSegment(eventBefore)
                val position = ClausePosition(currentClause, 0, Literal.leftSide, event.position)
                val skolemInfo = addInfo.map(_.copy(position = Some(position)))
                parent = emit(Skolemization(eventAfter, parent, data, position,
                  AddInfoCnf(addInfoQuants = skolemInfo.toVector)))
                currentClause = eventAfter
            }
            fragment = event.remainingFragment

          case None =>
            val finalLiterals = flatten(consumed)
            val finalClauses = finalLiterals.map(lits => Clause(lits))
            if (!(finalClauses.size == 1 && finalClauses.head == currentClause))
              finishSegment(Clause(Literal(formulaOf(finalLiterals), true)))
            if (finalClauses.size > 1) {
              // Distribution exposes its conjuncts only after the Boolean segment.
              fragment = Ready(finalLiterals)
            } else {
              clauses ++= finalClauses
              clauseParents ++= finalClauses.map(_ => parent)
              return
            }
        }
      }
    }

    reconstruct(input, delayedCNF, 0)
    CnfResolution(clauses.result(), steps.toVector, clauseParents.result())
  }

  // Stop at the next renaming or quantifier event.
  // Complete before/after contexts and event positions are assembled on the return path.
  private def extractNext(fragment: CnfFragment): (Term, CnfFragment, AddInfoCnf, Option[NextCnfEvent]) = {

    def extractBinary(left: CnfFragment, right: CnfFragment,
                      connective: (Term, Term) => Term,
                      rebuild: (CnfFragment, CnfFragment) => CnfFragment): (Term, CnfFragment, AddInfoCnf, Option[NextCnfEvent]) = {
      val (leftFormula, consumedLeft, leftInfo, leftEvent) = extractNext(left)
      leftEvent match {
        case Some(event) =>
          val rightFormula = pendingFormula(right)
          (connective(leftFormula, rightFormula), rebuild(consumedLeft, right), leftInfo, Some(event.copy(
            afterFormula = connective(event.afterFormula, rightFormula),
            remainingFragment = rebuild(event.remainingFragment, right),
            position = event.position.preprendArgPos(1)
          )))
        case None =>
          val (rightFormula, consumedRight, rightInfo, rightEvent) = extractNext(right)
          (connective(leftFormula, rightFormula), rebuild(consumedLeft, consumedRight), mergeCnfInfo(leftInfo, rightInfo), rightEvent.map(event => event.copy(
            afterFormula = connective(leftFormula, event.afterFormula),
            remainingFragment = rebuild(consumedLeft, event.remainingFragment),
            position = event.position.preprendArgPos(2)
          )))
      }
    }

    fragment match {
      case Ready(clauses) => (formulaOf(clauses), fragment, AddInfoCnf(), None)
      case Skolemized(before, after, data, body, lpData) =>
        val binderPath = if (before.polarity) Position.root else Position.root.argPos(1)
        (Literal.asTerm(before), fragment, AddInfoCnf(),
          Some(NextCnfEvent(Literal.asTerm(after), body, binderPath, Skolemize(data, lpData))))
      case Renamed(before, after) =>
        (Literal.asTerm(before), fragment, AddInfoCnf(),
          Some(NextCnfEvent(pendingFormula(after), after, Position.root, Rename)))
      case MovedQuant(before, Some(after), body, Some(quantInfo)) =>
        val binderPath = if (before.polarity) Position.root else Position.root.argPos(1)
        (Literal.asTerm(before), fragment, AddInfoCnf(),
          Some(NextCnfEvent(Literal.asTerm(after), body, binderPath, Generalize(quantInfo))))
      case MovedQuant(_, _, body, quantInfo) =>
        // Without local reconstruction evidence retain the previous consuming
        // behavior, including any variable metadata that is available.
        val (formula, consumed, info, next) = extractNext(body)
        (formula, consumed, info.copy(addInfoQuants = quantInfo.toVector ++ info.addInfoQuants), next)
      case Append(left, right, _) =>
        extractBinary(left, right, &, (l, r) => Append(l, r))
      case Product(left, right) =>
        extractBinary(left, right, |||, Product.apply)
    }
  }

  private def pendingFormula(fragment: CnfFragment): Term = {

    fragment match {
      case Ready(clauses) => formulaOf(clauses)
      case Append(_, _, Some((left, right))) => &(Literal.asTerm(left), Literal.asTerm(right))
      case Append(left, right, None) => &(pendingFormula(left), pendingFormula(right))
      case Product(left, right) => |||(pendingFormula(left), pendingFormula(right))
      case Skolemized(before, _, _, _, _) => Literal.asTerm(before)
      case Renamed(before, _) => Literal.asTerm(before)
      case MovedQuant(before, _, _, _) => Literal.asTerm(before)
    }
  }

  // Match the right-nested conjunction used by Lambdapi's list-based conjunction elimination.
  private[calculus] def conjunctionOf(terms: Seq[Term]): Term = terms match {
    case Seq() => LitTrue()
    case _ => terms.reduceRight((left, right) => &(left, right))
  }

  // Match the right-nested disjunction used by the Lambdapi clause encoding.
  private[calculus] def disjunctionOf(terms: Seq[Term]): Term = terms match {
    case Seq() => LitFalse()
    case _ => terms.reduceRight((left, right) => |||(left, right))
  }

  private def formulaOf(clauses: Seq[Seq[Literal]]): Term = {
    conjunctionOf(clauses.map(lits => disjunctionOf(lits.map(Literal.asTerm))))
  }

  private def flatten(fragment: CnfFragment): Seq[Seq[Literal]] = {
    fragment match {
      case Ready(clauses) => clauses
      case Append(left, right, _) => flatten(left) ++ flatten(right)
      case Product(left, right) => multiply(flatten(left), flatten(right))
      case Skolemized(_, _, _, _, _) =>
        throw new IllegalStateException("Cannot flatten a CNF fragment with an unconsumed Skolemization marker.")
      case Renamed(_, after) => flatten(after)
      case MovedQuant(_, _, body, _) => flatten(body)
    }
  }
}


object RenameCNF extends CalculusRule {
  final val name : String = "cnf"
  final val inferenceStatus = SZS_EquiSatisfiable

  @inline
  final def canApply(l : Literal) : Boolean = FullCNF.canApply(l)

  final def canApply(cl: Clause): Boolean = cl.lits.exists(canApply)

  final def apply(vargen: leo.modules.calculus.FreshVarGen,
                  cashExtracts: mutable.Map[Term, (Term, Boolean, Boolean)],
                  cl: Clause, THRESHHOLD: Int = 0)(implicit sig: Signature): CoreCNF.CnfResolution =
    CoreCNF.apply(vargen, Some(CoreCNF.RenamingConfig(cashExtracts, THRESHHOLD)), cl)
}

/**
  * Created by mwisnie on 4/4/16.
  */
object FullCNF extends CalculusRule {
  final val name: String = "cnf"
  final val inferenceStatus = SZS_EquiSatisfiable


  final def canApply(l: Literal): Boolean = if (!l.equational) {
    l.left match {
      case Not(_) => true
      case _ ||| _ => true
      case _ & _ => true
      case _ Impl _ => true
      case Forall(_ :::> _) => true
      case Exists(_ :::> _) => true
      case TyForall(TypeLambda(_)) => true
      case _ => false
    }
  } else false

  final def canApply(cl: Clause): Boolean = if (Clause.empty(cl)) false
  else {
    val litIt = cl.lits.iterator
    while (litIt.hasNext) {
      val lit = litIt.next()
      if (canApply(lit)) return true
    }
    false
  }

  final def apply(vargen: leo.modules.calculus.FreshVarGen, cl: Clause)
                 (implicit sig: Signature): CoreCNF.CnfResolution =
    CoreCNF.apply(vargen, None, cl)
}


object LiftEq extends CalculusRule {
  final val name = "lifteq"
  final val inferenceStatus = SZS_Theorem

  type Lift = Int
  final val NO_LIFT: Lift = 0
  final val NEG_LIFT: Lift = -1
  final val POS_LIFT: Lift = 1

  final def canApply(t: Term): Lift = t match {
    case ===(_,_) => POS_LIFT
    case !===(_,_) => NEG_LIFT
    case _ => NO_LIFT
  }
  final def canApply(lit: Literal): Lift = if (lit.equational) NO_LIFT else canApply(lit.left)

  type PosLiftLits = Seq[Literal]
  type NegLiftLits = Seq[Literal]
  type OtherLits = Seq[Literal]
  final def canApply(cl: Clause): (Boolean, PosLiftLits, NegLiftLits, OtherLits) = {
    val (can, posLiftLits, negLiftLits, otherLits, _) = canApplyAndTrack(cl)
    (can, posLiftLits, negLiftLits, otherLits)
  }

  final def canApplyAndTrack(cl: Clause): (Boolean, PosLiftLits, NegLiftLits, OtherLits, Seq[Seq[Int]]) = {
      var can = false
      var posLiftLits: PosLiftLits = Vector()
      var negLiftLits: NegLiftLits = Vector()
      var otherLits: OtherLits = Vector()
      var posLiftLits_inx: Seq[Int] = Vector()
      var negLiftLits_inx: Seq[Int] = Vector()
      var otherLits_inx: Seq[Int] = Vector()

      val lits = cl.lits.iterator
      var indx = -1
      while (lits.hasNext) {
        indx = indx +1
        val l = lits.next()
        val canLift = canApply(l)
        if (canLift == POS_LIFT) {
          posLiftLits = posLiftLits :+ l
          posLiftLits_inx = posLiftLits_inx :+ indx
          can = true
        } else if (canLift == NEG_LIFT) {
          negLiftLits = negLiftLits :+ l
          negLiftLits_inx = negLiftLits_inx :+ indx
          can = true
        } else {
          otherLits = otherLits :+ l
          otherLits_inx = otherLits_inx :+ indx
        }
      }
      (can, posLiftLits, negLiftLits, otherLits, Seq(posLiftLits_inx, negLiftLits_inx, otherLits_inx))
    }

  final def apply(posLiftLits: PosLiftLits, negLiftLits: NegLiftLits, otherLits: OtherLits)(implicit sig: Signature): Seq[Literal] = {
    posLiftLits.map(l => apply(POS_LIFT, l.left, l.polarity)(sig)) ++ negLiftLits.map(l => apply(NEG_LIFT, l.left, l.polarity)(sig)) ++ otherLits
  }

  final def apply(lift: Lift, t: Term, polarity: Boolean)(implicit sig: Signature): Literal = {
    assert(lift != NO_LIFT)
    val (l,r) = if (lift == POS_LIFT) {
      ===.unapply(t).get
    } else {
      // lift == NEG_LIFT
      !===.unapply(t).get
    }
    assert(l.isBetaNormal, s"${l.pretty(sig)} // ${l.toString}")
    assert(r.isBetaNormal, s"${r.pretty(sig)} // ${r.toString}")
    if (lift == POS_LIFT) {
      Literal.mkOrdered(l,r,polarity)(sig)._1
    } else {
      // lift == NEG_LIFT
      Literal.mkOrdered(l,r,!polarity)(sig)
    }._1

  }
}


object ReplaceLeibnizEq extends CalculusRule {
  final val name = "replace_leibeq"
  final val inferenceStatus = SZS_Theorem
  type Polarity = Boolean


  def canApply(cl: Clause)(implicit sig: Signature): (Boolean, Map[Int, Term]) = {
    import leo.datastructures.Term.{Bound, TermApp}
    var gbTermMap: Map[Int, Term] = Map()
    var flexHeadSet: Set[Int] = Set()
    val litIt = cl.lits.iterator
    while(litIt.hasNext) {
      val lit = litIt.next()
      if (lit.flexHead) {
        val (head,args) = TermApp.unapply(lit.left).get
        assert(head.isVariable)
        if (args.size == 1) {
          val (headType, headIndex) = Bound.unapply(head).get
          val arg = args.head
            if (lit.polarity) {
              flexHeadSet = flexHeadSet + headIndex
            } else {
              if (gbTermMap contains headIndex) {
                val curEntry = gbTermMap(headIndex)
                if (arg.compareTo(curEntry)(sig) == CMP_LT) {
                  gbTermMap = gbTermMap + (headIndex -> arg)
                }
              } else {
                gbTermMap = gbTermMap + (headIndex -> arg)
              }

            }

        }
      }
    }
    val resMap = gbTermMap.view.filterKeys(k => flexHeadSet.contains(k)).toMap
    (resMap.nonEmpty, resMap)
  }

  def apply(cl: Clause, bindings: Map[Int, Term])(implicit sig: Signature): (Clause, Subst) = {
    val gbMap = bindings.view.mapValues(t => Term.mkTermAbs(t.ty, ===(t.substitute(Subst.shift(1)), Term.mkBound(t.ty, 1)))).toMap
    val subst = Subst.fromMap(gbMap)
    val newLits = cl.lits.map(_.substituteOrdered(subst)(sig)._1)
    (Clause(newLits), subst)
  }
}

object ReplaceAndrewsEq extends CalculusRule {
  final val name = "replace_andrewseq"
  final val inferenceStatus = SZS_Theorem

  def canApply(cl: Clause): (Boolean, Map[Int, Type]) = {
    import leo.datastructures.Term.{Bound, TermApp}
    var varMap: Map[Int, Type] = Map.empty

    val litIt = cl.lits.iterator
    while(litIt.hasNext) {
      val lit = litIt.next()
      Out.finest(s"[DefEq][AEq][canApply] lit = ${lit.pretty}")
      if (lit.flexHead && !lit.polarity) {
        Out.finest(s"[DefEq][AEq][canApply] lit is negative flexHead")
        val (head,args) = TermApp.unapply(lit.left).get
        assert(head.isVariable)
        if (args.size == 2) {
          Out.finest("[DefEq][AEq][canApply] head has two arguments")
          val (_, headIndex) = Bound.unapply(head).get
          val (arg1,arg2) = (args.head,args.tail.head)
          if (arg1 == arg2) {
            Out.finest("[DefEq][AEq][canApply] arguments are equal, lit = [X t t]^f")
//            if (!(arg1.looseBounds contains headIndex)) {
//              if (!varMap.contains(headIndex)) {
                assert(!varMap.contains(headIndex) || varMap(headIndex) == arg1.ty)
                varMap = varMap + (headIndex -> arg1.ty)
//              }
//            }
          }

        }
      }
    }

    (varMap.nonEmpty, varMap)
  }

  def apply(cl: Clause, vars: Map[Int, Type])(implicit sig: Signature): (Clause, Subst) = {
    val gbMap = vars.view.mapValues {ty => Term.λ(ty,ty)(===(Term.mkBound(ty,2), Term.mkBound(ty,1)))}.toMap
    val subst = Subst.fromMap(gbMap)
    val newLits = cl.lits.map(_.substituteOrdered(subst)(sig)._1)
    (Clause(newLits), subst)
  }
}

object RewriteSimp extends CalculusRule {
  final val name = "rewrite"
  final val inferenceStatus = SZS_Theorem

//  /**
//    * Apply a rewrite using `rewriteRule` on a specific literal in `ìntoClause`.
//    * @param replaceBy The term which is placed at `intoPosition`
//    * @param intoClause The clause the rewrite is applied on
//    * @param intoIndex The literal index, at which the rewrite is performed
//    * @param intoSide The side of the literal what is rewritten
//    * @param intoPosition The position of the subterm in the literal which is rewritten
//    */
//  def apply(replaceBy: Term,
//            intoClause: Clause, intoIndex: Int, intoSide: Literal.Side, intoPosition: Position): Clause = {
//    assert(intoClause.lits.isDefinedAt(intoIndex))
//    val lit = intoClause.lits(intoIndex)
//    val (replaceIn, otherSide) = Literal.getSidesOrdered(lit, intoSide)
//    val replaced = replaceIn.replaceAt(intoPosition, replaceBy)
//    val newLit = Literal(replaced, otherSide, lit.polarity)
//    Clause(intoClause.lits.updated(intoIndex, newLit))
//  }


  /**
    * An IntoConfiguration assigns a side of a literal `l` a pair (p,t) which denotes that at positions p in the respective side
    * of `l` a rewrite takes place, replacing `s` by `t`, where `s` is the subterm of the respective side of `l` at position p.
    *
    * We assume that the set P = {(p_i,t_i)} only contains non-overlapping most general positions in the sense
    * that if P constains an element (p,_) then there is no element (p',_) in P such that p' is a sub position of p.
    */
  type IntoConfiguration = Map[Literal.Side, Set[(Position, Term)]]

  /**
    * Replace all occurrences
    *
    * @param intoClause The clause in which the rewrite takes place
    * @param intoConfigurations The configuration of the rewrite procedure: See [[IntoConfiguration]] for details and important restrictions.
    *                           For each literal at index i that is rewritten, an entry i -> conf is required in `intoConfiguration`.
    */
  def apply(intoClause: Clause, intoConfigurations: Map[Int, IntoConfiguration])(implicit sig: Signature): Clause = {
    var lits = intoClause.lits
    val litIndices = intoConfigurations.keySet
    val litIndicesIt = litIndices.iterator
    while (litIndicesIt.hasNext) {
      val litIndex = litIndicesIt.next()
      val lit = intoClause.lits(litIndex)
      val confs = intoConfigurations(litIndex)
      // assume that all positions do not intersect, we only have most general positions  in this set
      val (left,right) = (lit.left, lit.right)

      // (1) left normalization
      val leftConfs = confs.getOrElse(Literal.leftSide, Set())
      val newLeft = leftConfs.foldLeft(left) {case (curTerm, (pos, replaceBy)) => curTerm.replaceAt(pos, replaceBy)}

      // (2) right normalization
      val rightConfs = confs.getOrElse(Literal.rightSide, Set())
      val newRight = rightConfs.foldLeft(right) {case (curTerm, (pos, replaceBy)) => curTerm.replaceAt(pos, replaceBy)}

      val newLit = Literal.mkOrdered(newLeft, newRight, lit.polarity)(sig)._1
      lits = lits.updated(litIndex, newLit)
    }

    Clause(lits)
  }

}

object ACSimp extends CalculusRule {
  final val name = "ac_simp"
  final val inferenceStatus = SZS_Theorem

  def lt(a: Term, b: Term): Boolean = {
    import leo.datastructures.Term.{Bound, Symbol}
    (a,b) match {
      case (Bound(_,i1), Bound(_, i2)) => i1 < i2
      case (Bound(_,_), _) => true
      case (Symbol(k1), Symbol(k2)) => k1 < k2
      case (Symbol(_), Bound(_,_)) => false
      case (Symbol(_), _) => true
      case (_, Bound(_,_)) => false
      case (_, Symbol(_)) => false
      case (_,_) => a.size < b.size

    }
  }

  def apply(t: Term, acSymbols: Set[Signature.Key]): Term = {
    acSymbols.foldLeft(t){case (term,symbol) => apply(term, symbol)}
  }

  def apply(t: Term, acSymbol: Signature.Key): Term = {
    import leo.datastructures.Term.{:::>, TermApp, TypeLambda, ∙, Symbol}
    t match {
      case (ty :::> body) => Term.mkTermAbs(ty, apply(body, acSymbol))
      case TypeLambda(body) => Term.mkTypeAbs(apply(body, acSymbol))
      case TermApp(f, args) => {
        f match {
          case Symbol(id) if id == acSymbol =>
            val acArgRes = apply0(args, acSymbol, Set()).toSeq.sortWith(lt)
            val newArgs = acArgRes.tail.foldRight(acArgRes.head) {case (arg,term) => Term.mkTermApp(f, Vector(arg, term))}
            //        Term.mkTermApp(f, newArgs)
            newArgs
          case _ => Term.mkTermApp(f, args.map(apply(_, acSymbol)))
        }
      }
      case (f ∙ args) => Term.mkApp(f, args.map {case arg => arg.fold({case t => Left(apply(t, acSymbol))}, {case ty => Right(ty)})})
      case _ => t
    }
  }

  def apply0(symbolArgs: Seq[Term], acSymbol: Signature.Key, collectedArgs: Set[Term]): Set[Term] = {
    import leo.datastructures.Term.{TermApp, Symbol}

    if (symbolArgs.isEmpty) collectedArgs
    else {
      val (hdArg, restArgs) = (symbolArgs.head, symbolArgs.tail)
      hdArg match {
        case TermApp(Symbol(id), moreArgs) if id == acSymbol => apply0(restArgs, acSymbol, collectedArgs ++ apply0(moreArgs, acSymbol, Set()))
        case a => apply0(restArgs, acSymbol, collectedArgs + a)
      }
    }
  }

  def apply(lit: Literal, allACSymbols: Set[Signature.Key])(implicit sig: Signature): Literal = {
    val leftAC = lit.left.symbols.distinct intersect allACSymbols
    if (lit.equational) {
      val newLeft = if (leftAC.isEmpty) lit.left else apply(lit.left, leftAC)
      val rightAC = lit.right.symbols.distinct intersect allACSymbols
      val newRight = if (rightAC.isEmpty) lit.right else apply(lit.right, rightAC)
      if (newLeft == lit.left && newRight == lit.right) lit
      else Literal.mkOrdered(newLeft, newRight, lit.polarity) ._1// TODO: Orient?
    } else {
      if (leftAC.isEmpty) lit
      else {
        val norm = apply(lit.left, leftAC)
        if (norm != lit.left)
          Literal(norm, lit.polarity)
        else
          lit
      }
    }
  }

  def apply(cl: Clause, acSymbols: Set[Signature.Key])(implicit sig: Signature): Clause = {
    Clause(cl.lits.map(apply(_, acSymbols)(sig)))
  }
}


object DomainConstraintInstances extends CalculusRule {
  override def name: String = "domainConstraint"
  override def inferenceStatus: SuccessSZS = SZS_Theorem  // TODO what is the status?

  final def apply(c : Clause, domain : Map[Type, Set[Term]], maxInstances : Int)(implicit sig : Signature) : Set[Clause] = {
    var currentInstances = 1
    var clauses = Set(c)
    // consider only variables with domain constraints
    val varToInstance = c.implicitlyBound.filter(v => domain.contains(v._2))
    if(varToInstance.isEmpty) return Set(c)
    // Sort for amount of minimal terms to instanciate to maximize the amount of vaiables eliminated until maxInstances is reached
    val vars = varToInstance.sortBy(v => domain(v._2).size).iterator
    while(vars.hasNext) {
      val (i, ty) = vars.next()
      val terms : Set[Term] = domain(ty)
      if(maxInstances > 0 && currentInstances * terms.size > maxInstances) return clauses
      else {
        // Go over all clauses
        clauses = clauses.flatMap(
          c => terms.map(
            t =>
              // Substitute all literals
              // TODO Ordered here or later?
              // TODO not stable, if variables are remerged
              c.mapLit(l => l.substitute(Subst.singleton(i, t)))
          ))
      }
      currentInstances += terms.size
    }
    clauses
  }
}


object SimplifyReflect extends CalculusRule {
  val name: String = "simplifyReflect"
  val inferenceStatus: SuccessSZS = SZS_Theorem

  def canApplyPos(cl: Clause, lit: Literal, posUnit: Literal): Boolean = {
    assert(!lit.polarity)
    assert(posUnit.polarity)
    isEqualOrMatchable(cl, lit, posUnit)
    // TODO: This could also work on subterms
  }

  def canApplyNeg(cl: Clause, lit: Literal, negUnit: Literal): Boolean = {
    assert(lit.polarity)
    assert(!negUnit.polarity)
    isEqualOrMatchable(cl, lit, negUnit)
  }

  private final def isEqualOrMatchable(cl: Clause, lit: Literal, unit: Literal): Boolean = {
    if (lit.left.ty != unit.left.ty) return false
    if (lit.unsignedEquals(unit)) true
    else {
      if (unit.fv.nonEmpty) {
        val (unitLeft, unitRight) = (unit.left.lift(Clause.maxImplicitlyBound(cl)), unit.right.lift(Clause.maxImplicitlyBound(cl)))
        val (litLeft, litRight) = (lit.left, lit.right)
        val vargen = freshVarGen(cl)
        vargen.addVars(unitLeft.fv); vargen.addVars(unitRight.fv)
        val match1 = Matching.applyList(vargen.copy, Seq((unitLeft, litLeft), (unitRight, litRight)))
        if (match1.nonEmpty) {
          true
        } else {
          val match2 = Matching.applyList(vargen.copy, Seq((unitLeft, litRight), (unitRight, litLeft)))
          if (match2.nonEmpty) true
          else false
        }
      } else false
    }
  }
}

object Simp extends CalculusRule {
  final val name = "simp"
  final val inferenceStatus = SZS_Theorem

  final private def eqSimp(l: Literal)(implicit sig: Signature): Literal = {
    if (!l.equational) {
      Literal(normalize(l.left), l.polarity)
    } else {
      val normLeft = normalize(l.left)
      val normRight = normalize(l.right)
      (normLeft, normRight) match {
        case (a,b) if a == b => Literal(LitTrue(), l.polarity)
        case _ => Literal.mkLit(normLeft, normRight, l.polarity, l.oriented)
      }
    }
  }

  final private def eqSimp_rwUnderBinder(l: Literal)(implicit sig: Signature): (Literal, Boolean) = {
    if (!l.equational) {
      val (simpLit, rwUnderBinder) = normalize_rwUnderBinder(l.left)
      (Literal(simpLit, l.polarity), rwUnderBinder)
    } else {
      val (normLeft,rwUnderBinderLeft) = normalize_rwUnderBinder(l.left)
      val (normRight,rwUnderBinderRight) = normalize_rwUnderBinder(l.right)
      val rwUnderBinder = rwUnderBinderLeft || rwUnderBinderRight
      (normLeft, normRight) match {
        case (a, b) if a == b => (Literal(LitTrue(), l.polarity),rwUnderBinder)
        case _ => (Literal.mkLit(normLeft, normRight, l.polarity, l.oriented), rwUnderBinder)
      }
    }
  }

  final private def eqSimp_andTrack(l: Literal)(implicit sig: Signature): (Literal, Seq[(Seq[Int], Int)]) = {
    if (!l.equational) {
      val (norm, addInfo) = normalize_andTrack(l.left)
      (Literal(norm, l.polarity), addInfo)
    } else {
      val (normLeft, addInfoLeft) = normalize_andTrack(l.left)
      val (normRight, addInfoRight) = normalize_andTrack(l.right)
      (normLeft, normRight) match {
        case (a, b) if a == b => (Literal(LitTrue(), l.polarity),addInfoLeft ++ addInfoRight :+ (Seq.empty,31)) //todo: make sure this is right
        case _ => (Literal.mkLit(normLeft, normRight, l.polarity, l.oriented),addInfoLeft ++ addInfoRight)
      }
    }
  }

  private final val CANNOTAPPLY = 0
  private final val VARLEFT = 1
  private final val VARRIGHT = 2
  final private def solvedUniEq(lit: Literal): (Int, Int) = {
    if (lit.uni) {
      val left = lit.left
      val right = lit.right
      val leftIsVariable = getVariableModuloEta(left)
      if (leftIsVariable > 0) {
        if(!right.looseBounds.contains(leftIsVariable)) (VARLEFT, leftIsVariable) else (CANNOTAPPLY, -1)
      } else {
        val rightIsVariable = getVariableModuloEta(right)
        if (rightIsVariable > 0) {
          if(!left.looseBounds.contains(rightIsVariable)) (VARRIGHT, rightIsVariable) else (CANNOTAPPLY, -1)
        } else (CANNOTAPPLY, -1)
      }
    } else (CANNOTAPPLY, -1)
  }

  final def apply(lit: Literal)(implicit sig: Signature): Literal = PolaritySwitch(eqSimp(lit))

  final def apply_infoUnderBinder(lit: Literal)(implicit sig: Signature): (Literal, Boolean) = {
    val (simpTerm, rewrittenUnderBinder) = eqSimp_rwUnderBinder(lit)
    (PolaritySwitch(simpTerm),rewrittenUnderBinder)
  }

  final def apply_andTrack(lit: Literal)(implicit sig: Signature): (Literal, Seq[(Seq[Int], Int)]) = {
    val (simpTerm, addInfo) = eqSimp_andTrack(lit)
    (PolaritySwitch(simpTerm), addInfo)
  }

  /** Only directly use this method if you really know what you are doing.
    * It applies destructive equality resolution and thus needs to be applied to the clause as a whole.
    * Applying this method only to a subset of literals of a clause is in general unsound.
    * Use apply(clause) instead to make sure you simplify clauses as a whole. */
  final def apply(lits: Seq[Literal])(implicit sig: Signature): Seq[Literal] = {
    var newLits: Seq[Literal] = Vector.empty
    var curSubst: Subst = Subst.id
    val litIt = lits.iterator
    while (litIt.hasNext) {
      val lit0 = litIt.next().substituteOrdered(curSubst)._1
      val lit = apply(lit0)(sig)

      if (!Literal.isFalse(lit)) {
        if (!newLits.contains(lit)) {
          val (maybeSolvedUniEq, idx) = solvedUniEq(lit)
          if (maybeSolvedUniEq == CANNOTAPPLY) {
            newLits = newLits :+ lit
          } else {
            val term = if (maybeSolvedUniEq == VARLEFT) lit.right else lit.left
            val subst = Subst.singleton(idx, term)
            curSubst = curSubst.comp(subst)
          }
        }
      }
    }
    if (curSubst != Subst.id) {
      Out.debug(s"It happend!")
      Out.debug(s"Old lits: ${Clause(lits).pretty(sig)}")
      Out.debug(s"Subst: ${curSubst.normalize.pretty}")
      newLits = newLits.map(l => l.substituteOrdered(curSubst.normalize)._1)
      Out.debug(s"New lits post: ${Clause(newLits).pretty(sig)}")
    }

    val prefvs = newLits.flatMap(_.fv).distinct
    val fvs = prefvs.map(_._1).distinct.sortWith {case (a,b) => a > b}
    val tyFVs = lits.flatMap(_.tyFV).distinct.sortWith {case (a,b) => a > b}

    Out.finest(s"PREFVS:\n\t${prefvs.map(f => s"${f._1}:${f._2.pretty}").mkString("\n\t")}")
    Out.finest(s"FVS:\n\t${fvs.map(_.toString).mkString("\n\t")}")
    Out.finest(s"TYFVS:\n\t${tyFVs.mkString("\n\t")}")

    assert(prefvs.size == fvs.size, "Duplicated free vars with different types")

    // normalize free variables
    val maybeTySubst = normalizeTyFVs(tyFVs)
    val maybeSubst = normalizeFVs(fvs)
    (maybeSubst, maybeTySubst) match {
      case (Some(s), Some(ts)) => newLits.map(_.applyRenamingSubstitution(s.applyTypeSubst(ts), ts))
      case (Some(s), None) => newLits.map(_.applyRenamingSubstitution(s))
      case (None, Some(ts)) => newLits.map(_.applyRenamingSubstitution(Subst.id, ts))
      case _ => newLits
    }
  }

  final def apply(cl: Clause)(implicit sig: Signature): Clause = Clause(apply(cl.lits)(sig))

  final def shallowSimp(lits: Seq[Literal])(implicit sig: Signature): Seq[Literal] = {
    var newLits: Seq[Literal] = Vector.empty
    val litIt = lits.iterator
    while (litIt.hasNext) {
      val lit0 = litIt.next()
      val lit = apply(lit0)(sig)
      if (!Literal.isFalse(lit)) {
        if (!newLits.contains(lit)) {
          newLits = newLits :+ lit
        }
      }
    }
    newLits
  }

  /** Return simplified literals, rewriting-under-binders information, and whether
    * deleting a false literal used distinctness beneath lambdas.
    */
  final def shallowSimp_rwUnderBinder(lits: Seq[Literal])(implicit sig: Signature): (Seq[Literal], Boolean, Boolean) = {
    var newLits: Seq[Literal] = Vector.empty
    val litIt = lits.iterator
    var rewrittenUnderBinder = false
    var usedLambdaDistinctness = false
    while (litIt.hasNext) {
      val lit0 = litIt.next()
      val (lit, rewrittenUnderBinder0) = apply_infoUnderBinder(lit0)(sig)
      if (rewrittenUnderBinder0) rewrittenUnderBinder = true
      val (isFalse, lambdaDistinctness) = Literal.isFalseWithInfo(lit)
      if (lambdaDistinctness) usedLambdaDistinctness = true
      if (!isFalse) {
        if (!newLits.contains(lit)) {
          newLits = newLits :+ lit
        }
      }
    }
    (newLits, rewrittenUnderBinder, usedLambdaDistinctness)
  }

  final def shallowSimp_andTrack(lits: Seq[Literal])(implicit sig: Signature): (Seq[Literal], Seq[(Seq[Int], Int)]) = {
    var newLits: Seq[Literal] = Vector.empty
    var addInfo:  Seq[(Seq[Int], Int)] = Seq.empty
    val litIt = lits.iterator
    while (litIt.hasNext) {
      val lit0 = litIt.next()
      val (lit, addInfoLit) = apply_andTrack(lit0)(sig)
      if (!Literal.isFalse(lit)) {
        if (!newLits.contains(lit)) {
          newLits = newLits :+ lit
          addInfo = addInfo ++ addInfoLit
        }
      }
    }
    (newLits, addInfo)
  }

  final def shallowSimp(cl: Clause)(implicit sig: Signature): Clause = {
    Clause(shallowSimp(cl.lits)(sig))
  }

  final def shallowSimp_rwUnderBinder(cl: Clause)(implicit sig: Signature): (Clause, Boolean, Boolean) = {
    val (simpLits, rewrittenUnderBinder, usedLambdaDistinctness) = shallowSimp_rwUnderBinder(cl.lits)(sig)
    (Clause(simpLits),rewrittenUnderBinder,usedLambdaDistinctness)
  }

  final def shallowSimp_andTrack(cl: Clause)(implicit sig: Signature): (Clause, Seq[(Seq[Int], Int)]) = {
    val (simpLits, addInfo) = shallowSimp_andTrack(cl.lits)(sig)
    (Clause(simpLits), addInfo)
  }

  final def detUniInferences(cl: Clause)(implicit sig: Signature): Seq[(Clause, AddInfoDetUni)] = {
    val taggedLits = cl.lits.zipWithIndex.map { case (l, i) => TaggedLit(Orig(i), l) }.toVector
    val (posLits, negLits) = taggedLits.partition(_.lit.polarity)
    //val (posLits, negLits) = (cl.posLits, cl.negLits)
    // val taggedNegLits = negLits.zipWithIndex.map { case (l, i) => TaggedLit(Orig(i), l) }.toVector
    val init = BranchState(Vector.empty) //val init = BranchState(Vector.empty, BitSet.empty, Vector.empty)
    val (branches, subst) = detUniInferences0(negLits, Vector(init), Subst.id)(sig)
    //val (processedNegLits,subst) = detUniInferences0(taggedNegLits, Vector(init), Subst.id)(sig)
    val processedNegLits = branches
    val normSubst = subst.normalize
    val substPosLits = posLits.map(lit => lit.copy(lit = lit.lit.substituteOrdered(normSubst)._1))
    val numPosLits = posLits.length
    // todo: so far we lack the info for the positive literals!
    val res = processedNegLits.map{nLits =>
      val addInfoFinal = if (true) {
        // todo: replace condition with flag
        val encSubst = ToTHF.apply_andTrack(normSubst, Subst.id, cl.implicitlyBound, cl.typeVars)(sig)._2
        val shiftedImpTransf = if (numPosLits == 0) nLits.impTransf
          else nLits.impTransf.copy(flippedLits = nLits.impTransf.flippedLits.map{_ + numPosLits}, normalizedEq = nLits.impTransf.normalizedEq.map{nLit => (nLit._1 + numPosLits,nLit._2)})
      AddInfoUniWithSubst(normSubst,Subst.id,encSubst,shiftedImpTransf)
    } else AddInfoUniWithSubst()
      (Clause(substPosLits.map(_.lit) ++ nLits.lits.map(_.lit)), AddInfoDetUni(addInfoFinal,BranchState(substPosLits ++ nLits.lits,nLits.decomp)))}
    leo.modules.myAssert(res.map(_._1).forall(Clause.wellTyped),
      s"Not well typed: ${res.map(_._1).filterNot(Clause.wellTyped).map(_.pretty(sig)).mkString("\n")}"
    )
    res
  }
  private final def detUniInferences0(literals: Seq[TaggedLit], acc: Vector[BranchState], partialSubst: TermSubst)(sig: Signature): (Seq[BranchState], TermSubst) = {
    leo.modules.myAssert(acc.forall(_.lits.map(_.lit).forall(Literal.wellTyped)),
      s"Not well typed: ${acc.filterNot(_.lits.map(_.lit).forall(Literal.wellTyped)).map(_.lits.map(_.lit.pretty(sig)).mkString(",")).mkString("\n")}"
    )
    if (literals.isEmpty) (acc,partialSubst)
    else {
      val hd = literals.head
      val left = hd.lit.left; val right = hd.lit.right
      val (leftBody, leftAbstractions) = collectLambdas(left)
      val (rightBody, rightAbstractions) = collectLambdas(right)
      assert(leftAbstractions == rightAbstractions, s"Abstraction count does not match:\n\t${left.pretty(sig)}\n\t${right.pretty(sig)}")
      val canApplyDelete = HuetsPreUnification.DeleteRule.canApply((leftBody, rightBody))
      if (canApplyDelete) {
        leo.Out.finest(s"[UniLitSimp] Can apply Delete on ${hd.lit.pretty(sig)}")
//        val delId = hd.originId match {
//          case Orig(idx) => idx
//          case DecompOf(idx, _) => idx // fallback, should be unreachable
//        }
        //val newAcc = acc.map(a => a.copy(deleted = a.deleted + delId))
        detUniInferences0(literals.tail, acc, partialSubst)(sig)
      } else {
        val canApplyBind = HuetsPreUnification.BindRule.canApply(leftBody, rightBody, leftAbstractions.size)
        if (canApplyBind != HuetsPreUnification.BindRule.CANNOT_APPLY) {
          leo.Out.finest(s"[UniLitSimp] Can apply Bind on ${hd.lit.pretty(sig)}")
          val subst = HuetsPreUnification.BindRule.apply((left, right), leftAbstractions.size, canApplyBind)
          leo.Out.finest(s"[UniLitSimp] Bind subst: ${subst.pretty}")
          val newPartialSubst = partialSubst.comp(subst)
          val (transformations, newTail) = literals.tail.foldLeft((LiteralTransformation(), Vector.empty[TaggedLit])) { case ((infos, acc), tl) =>
            val (newLit, info) = tl.lit.substituteOrdered(subst)(sig)
            val tlId = tl.originId match {
              case Orig(idx) => idx
              case DecompOf(idx, _) => idx // fallback, should be unreachable
            }
            val infos2 = if (info.flip) infos.copy(infos.flippedLits :+ tlId)
            else if (info.normalize.isDefined) infos.copy(normalizedEq = infos.normalizedEq :+ (tlId, info.normalize.get))
            else infos
            (infos2, acc :+ tl.copy(lit = newLit))
            }
          val hdId = hd.originId match {
            case Orig(idx) => idx
            case DecompOf(idx, _) => idx // fallback, should be unreachable
          }
          val newAcc = acc.map{a =>
            var litTransfAcc: LiteralTransformation = transformations
            val newLits = a.lits.map{tl =>
              val tlId = tl.originId match {
                case Orig(idx) => idx
                case DecompOf(idx, _) => idx // fallback, should be unreachable
              }
              val litAndTransf = tl.lit.substituteOrdered(subst)(sig)
              if (litAndTransf._2.flip) {
                litTransfAcc = litTransfAcc.copy(flippedLits = litTransfAcc.flippedLits :+ tlId)
              }
              else if (litAndTransf._2.normalize.isDefined) {
                val infoWithIdx = (tlId,litAndTransf._2.normalize.get)
                litTransfAcc = litTransfAcc.copy(normalizedEq = litTransfAcc.normalizedEq :+ infoWithIdx)
              }
              tl.copy(lit = litAndTransf._1)
            } //todo: handle these tracking operations uniformly and also track for positive literals
            a.copy(lits = newLits, uniLits = a.uniLits :+ UniLitInfo(hdId,hd.lit),impTransf = litTransfAcc)}
          detUniInferences0(newTail, newAcc, newPartialSubst)(sig)
        } else {
          val canApplyDecomp = HuetsPreUnification.DecompRule.canApply((leftBody, rightBody), leftAbstractions.size)
          if (canApplyDecomp._1 && canApplyDecomp._3.isDefined) {
            leo.Out.finest(s"[UniLitSimp] Can apply Decomp on ${hd.lit.pretty(sig)}")
            if (canApplyDecomp._2.isDefined) {
              val tySubst = canApplyDecomp._2.get
              if (tySubst == Subst.id) {
                // not need to apply tySubst
                val newEqs = HuetsPreUnification.DecompRule((leftBody, rightBody), leftAbstractions)
                val hdId = hd.originId match {
                  case Orig(idx) => idx
                  case DecompOf(idx, _) => idx // fallback, should be unreachable
                }
                val newLits = newEqs.zipWithIndex.map {case ((l,r), idx) =>
                  val newId =  DecompOf(hdId,idx) // fallback, should be unreachable
                  val newLit = Literal.mkNegOrdered(l,r)(sig)
                  (TaggedLit(newId,newLit._1),newLit._2)
                }

                val branchKeepHd = acc.map(a => a.copy(lits = a.lits :+ hd))
                val branchAddEqs = acc.map(a => a.copy(lits = a.lits ++ newLits.map(_._1), decomp = a.decomp :+ DecompInfo(hdId,canApplyDecomp._3.get,newLits.map(_._2))))
                detUniInferences0(literals.tail, branchKeepHd ++ branchAddEqs, partialSubst)(sig)
              } else {
                detUniInferences0(literals.tail, acc.map(a => a.copy(lits = a.lits :+ hd)), partialSubst)(sig)
                // TODO
              }
            } else {
              leo.Out.finest(s"[UniLitSimp] Could apply Decomp but typed are non-unifiable")
              detUniInferences0(literals.tail, acc.map(a => a.copy(lits = a.lits :+ hd)), partialSubst)(sig)
            }
          } else {
            detUniInferences0(literals.tail, acc.map(a => a.copy(lits = a.lits :+ hd)), partialSubst)(sig)
          }
        }
      }
    }
  }

  final def uniLitSimp(l: Seq[Literal])(implicit sig: Signature): (TypeSubst, Seq[Literal]) = {
    leo.modules.myAssert(l.forall(a => !a.polarity))
    val (subst, simpRes) = uniLitSimp0(Vector.empty, l.map(lit => (lit.left, lit.right)).toVector, Subst.id)(sig)
    val simpResAsLits = simpRes.map(eq => Literal.mkNegOrdered(eq._1, eq._2)(sig)._1)
    (subst, simpResAsLits)
  }
  /** Given a unification literal `l` where `l = [a,b]^f`
    * this method returns a sequence of literals (l_i) where each l_i is a (nested)
    * argument to applications of possibly common head symbols in a and b (Decomp rule).
    */
  final def uniLitSimp(l: Literal)(implicit sig: Signature): (TypeSubst, Seq[Literal]) = {
    assert(!l.polarity)
    val (subst, simpRes) = uniLitSimp0(Vector.empty, Vector((l.left, l.right)), Subst.id)(sig)
    val simpResAsLits = simpRes.map(eq => Literal.mkNegOrdered(eq._1, eq._2)(sig)._1)
    (subst, simpResAsLits)
  }
  final def uniLitSimp(left: Term, right: Term)(implicit sig: Signature): (TypeSubst, Seq[Literal]) = {
    val (subst, simpRes) = uniLitSimp0(Vector.empty, Vector((left, right)), Subst.id)(sig)
    val simpResAsLits = simpRes.map(eq => Literal.mkNegOrdered(eq._1, eq._2)(sig)._1)
    (subst, simpResAsLits)
  }

  @tailrec
  private final def uniLitSimp0(processed: Seq[(Term, Term)], unprocessed: Seq[(Term, Term)], subst: TypeSubst)(sig: Signature): (TypeSubst, Seq[(Term, Term)]) = {
    if (unprocessed.isEmpty) (subst, processed)
    else {
      val hd = unprocessed.head
      leo.Out.finest(s"[UniLitSimp] Next unsolved: ${hd._1.pretty(sig)} = ${hd._2.pretty(sig)}")
      val left = hd._1.etaExpand; val right = hd._2.etaExpand
      if (left == right) {
        leo.Out.finest(s"[UniLitSimp] Triv")
        uniLitSimp0(processed, unprocessed.tail, subst)(sig)
      } else {
        val (leftBody, leftAbstractions) = collectLambdas(left)
        val (rightBody, rightAbstractions) = collectLambdas(right)
        assert(leftAbstractions == rightAbstractions, s"Abstraction count does not match:\n\t${left.pretty(sig)}\n\t${right.pretty(sig)}")
        val canApplyDecomp = HuetsPreUnification.DecompRule.canApply((leftBody, rightBody), leftAbstractions.size)
        if (canApplyDecomp._1) {
          leo.Out.finest(s"[UniLitSimp] Can apply Decomp")
          if (canApplyDecomp._2.isDefined) {
            val tySubst = canApplyDecomp._2.get
            if (tySubst == Subst.id) {
              // not need to apply tySubst
              val newEqs = HuetsPreUnification.DecompRule((leftBody, rightBody), leftAbstractions)
              val newUnprocessed = newEqs ++ unprocessed.tail
              uniLitSimp0(processed, newUnprocessed, subst.comp(tySubst))(sig)
            } else {
              val newEqs = HuetsPreUnification.DecompRule((leftBody.typeSubst(tySubst), rightBody.typeSubst(tySubst)), leftAbstractions.map(_.substitute(tySubst)))
              leo.Out.finest(s"type unification can be solved: ${tySubst.pretty}")
              val newUnprocessed = newEqs ++ unprocessed.tail.map{case (l,r) => (l.typeSubst(tySubst), r.typeSubst(tySubst))}
              uniLitSimp0(processed.map{case (l,r) => (l.typeSubst(tySubst), r.typeSubst(tySubst))}, newUnprocessed, subst.comp(tySubst))(sig)
            }
          } else {
            leo.Out.finest(s"[UniLitSimp] Could apply Decomp but typed are non-unifiable")
            uniLitSimp0(hd +: processed, unprocessed.tail, subst)(sig)
          }
        } else {
          leo.Out.finest(s"[UniLitSimp] Cannot apply Decomp")
          uniLitSimp0(hd +: processed, unprocessed.tail, subst)(sig)
        }
      }
    }
  }

  //////////////////////////////////
  //// New Simplification implementation (May 2019)
  //// Hopefully a bit faster as it has a little fewer unapply checks and recursive calls.
  //////////////////////////////////
  final def normalize(t: Term): Term = {
    // termSimp(t)
    import leo.modules.procedures.{Simplification, GroundArithmeticEval}
    val arith = GroundArithmeticEval.apply(t)
    val simp = Simplification.apply(arith)

    val result = simp
    if (t.sharing) Term.insert(result)
    else result
  }

  final def normalize_rwUnderBinder(t: Term): (Term, Boolean) = {
    // termSimp(t)
    import leo.modules.procedures.{Simplification, GroundArithmeticEval}
    val arith = GroundArithmeticEval.apply(t)
    val (simp, rewrittenUnderBinder) = Simplification.apply_rwUnderBinder(arith)

    val result = simp
    if (t.sharing) (Term.insert(result), rewrittenUnderBinder)
    else (result, rewrittenUnderBinder)
  }

  final def normalize_andTrack(t: Term): (Term, Seq[(Seq[Int], Int)]) = {
    // termSimp(t)
    import leo.modules.procedures.{Simplification, GroundArithmeticEval}
    val arith = GroundArithmeticEval.apply(t)
    val (simp, addInfo) = Simplification.track(arith)

    val result = simp
    if (t.sharing) (Term.insert(result), addInfo)
    else (result, addInfo)
  }

  /**
    * Exhaustively applies the simplification rules of `simp` to `t`.
    *
    * @param t The term to be simplified
    * @return A term `r` that is semantically equivalent to `t` (i.e. has the same interpretation as before).
    */
  @inline private[this] final def termSimp(t: Term): Term = {
    val result = termSimp0(t.betaNormalize).betaNormalize // TODO: We dont actually need betaNF here,
    // but some code requires result to be beta normal and the term doesnt know if
    // its betanormal unless it was created by .betaNormalize
    if (t.sharing) Term.insert(result)
    else result
  }
  @tailrec private[this] final def gcd(a: BigInt, b: BigInt): BigInt = if (b == 0) a.abs else gcd(b, a % b)
  private[this] final def normalizeReal(wholePart: BigInt, decimalPlaces: BigInt, exponent: BigInt): Term = {
//    val decimalPlacesWithoutTrailingZeroes = if (decimalPlaces != 0) decimalPlaces.toString.reverse.dropWhile(_ == '0').reverse.toInt else 0
//    val decimalPlacesWithoutTrailingZeroesLength = decimalPlacesWithoutTrailingZeroes.toString.length
//    val wholePartAsString = wholePart.toString
//    if (wholePartAsString.length > 3) {
//      val (newWholePart, newRest) = wholePartAsString.splitAt(3)
//      val newDecimalPlaces = decimalPlaces.toString.prependedAll(newRest)
//    }
    mkReal(wholePart, decimalPlaces, exponent)
  }

  private[this] final def termSimp0(t: Term): Term = {
    import leo.modules.HOLSignature.<=>
    import leo.datastructures.Term.{Symbol, ∙, Rational, Real}
    t match {
      case ty :::> body     => mkTermAbs(ty, termSimp0(body))
      case TypeLambda(body) => mkTypeAbs(termSimp0(body))
      case f ∙ args         => f match {
        case Symbol(id) =>
          val argsLength = args.size
          (argsLength: @switch) match {
            case 3 =>
              (id: @switch) match {
                /* three arguments because of additional type argument */
                case ===.key =>
                  //                val tyArg = args.head.right.get
                  val left = args(1).left.get
                  val right = args(2).left.get
                  val leftSimp = termSimp0(left)
                  val rightSimp = termSimp0(right)
                  (leftSimp, rightSimp) match {
                    case (LitTrue(), _)   => rightSimp // FIXME The following four cases are extensional!
                    case (_, LitTrue())   => leftSimp
                    case (LitFalse(), _)  => rightSimp match {
                      case Not(body) => body
                      case _ => Not(rightSimp)
                    }
                    case (_, LitFalse())  => leftSimp match {
                      case Not(body) => body
                      case _ => Not(leftSimp)
                    }
                    case (l,r)            =>
                      if (l == r) LitTrue
                      else        ===(l,r)
                  }
                case _ =>
                  val argsSimp = simpList(args)
                  mkApp(f, argsSimp)
              }
            case 2 =>
              (id: @switch) match {
                case &.key =>
                  val left = args.head.left.get
                  val right = args(1).left.get
                  val leftSimp = termSimp0(left)
                  val rightSimp = termSimp0(right)
                  (leftSimp, rightSimp) match {
                    case (s1, t1) if s1 == t1     => s1
                    case (s1, Not(t1)) if s1 == t1  => LitFalse
                    case (Not(s1), t1) if s1 == t1  => LitFalse
                    case (s1, LitTrue())            => s1
                    case (LitTrue(), t1)            => t1
                    case (_, LitFalse())           => LitFalse
                    case (LitFalse(), _)           => LitFalse
                    case (s1, t1)                 => &(s1,t1)
                  }
                case |||.key =>
                  val left = args.head.left.get
                  val right = args(1).left.get
                  val leftSimp = termSimp0(left)
                  val rightSimp = termSimp0(right)
                  (leftSimp, rightSimp) match {
                    case (s1,t1) if s1 == t1      => s1
                    case (s1, Not(t1)) if s1 == t1   => LitTrue
                    case (Not(s1),t1) if s1 == t1   => LitTrue
                    case (_, LitTrue())            => LitTrue
                    case (LitTrue(), _)            => LitTrue
                    case (s1, LitFalse())           => s1
                    case (LitFalse(), t1)           => t1
                    case (s1, t1)                 => |||(s1,t1)
                  }
                case Impl.key =>
                  val left = args.head.left.get
                  val right = args(1).left.get
                  val leftSimp = termSimp0(left)
                  val rightSimp = termSimp0(right)
                  (leftSimp, rightSimp) match {
                    case (s1, t1) if s1 == t1 => LitTrue
                    case (_, LitTrue())        => LitTrue
                    case (s1, LitFalse())       =>
                      s1 match {
                        case Not(s2) => s2
                        case _ => Not(s1)
                      }
                    case (LitTrue(), t1)        => t1
                    case (LitFalse(), _)       => LitTrue
                    case (s1,t1)                => Impl(s1,t1)
                  }
                case <=>.key =>
                  val left = args.head.left.get
                  val right = args(1).left.get
                  val leftSimp = termSimp0(left)
                  val rightSimp = termSimp0(right)
                  (leftSimp, rightSimp) match {
                    case (s1, t1) if s1 == t1   => LitTrue
                    case (s1, LitTrue())        => s1
                    case (LitTrue(), t1)        => t1
                    case (s1, LitFalse())       => s1 match {
                      case Not(s2) => s2
                      case _ => Not(s1)
                    }
                    case (LitFalse(), t1)       => t1 match {
                      case Not(t2) => t2
                      case _ => Not(t1)
                    }
                    case (s1, t1)               => &(Impl(s1,t1),Impl(t1,s1))
                  }
                /* forall exists here because of additional type argument */
                case Forall.key =>
                  val body = args(1).left.get
                  val bodySimp = termSimp0(body)
                  bodySimp match {
                    case _ :::> absBody =>
                      if (!absBody.looseBounds.contains(1)) {
                        absBody.lift(-1)
                      } else {
                        Forall(bodySimp)
                      }
                    case _ => Forall(bodySimp)
                  }
                case Exists.key =>
                  val body = args(1).left.get
                  val bodySimp = termSimp0(body)
                  bodySimp match {
                    case _ :::> absBody =>
                      if (!absBody.looseBounds.contains(1)) {
                        absBody.lift(-1)
                      } else {
                        Exists(bodySimp)
                      }
                    case _ => Exists(bodySimp)
                  }
                case _ =>
                  val argsSimp = simpList(args)
                  mkApp(f, argsSimp)
              }
            case 1 =>
              (id: @switch) match {
                case Not.key =>
                  val body = args.head.left.get
                  val bodySimp = termSimp0(body)
                  bodySimp match {
                    case LitTrue()  => LitFalse
                    case LitFalse() => LitTrue
                    case Not(body2) => body2
                    case _          => Not(bodySimp)
                  }
                case _ =>
                  val argsSimp = simpList(args)
                  mkApp(f, argsSimp)
              }
            case _ =>
              val argsSimp = simpList(args)
              mkApp(f, argsSimp)
          }
        case Rational(n, d) =>
          assert(args.isEmpty, "Applied arguments to a rational [termSimp0]")
          val sign: Int = d.sign.toInt
          val greatestCommonDivisor: BigInt = gcd(n ,d).abs * sign
          mkRational(n / greatestCommonDivisor, d / greatestCommonDivisor)
        case Real(w,d,e) =>
          assert(args.isEmpty, "Applied arguments to a real [termSimp0]")
          normalizeReal(w,d,e)
        case _          =>
          val argsSimp = simpList(args)
          if (f.isAtom) {
            mkApp(f, argsSimp)
          } else {
            val fSimp = termSimp0(f)
            mkApp(fSimp, argsSimp)
          }
      }
    }
  }

  @inline private[this] final def simpList(args: Seq[Either[Term, Type]]): Seq[Either[Term , Type]] = {
    if (args.isEmpty) args
    else {
      var result: Seq[Either[Term, Type]] = Vector.empty
      val argsIt = args.iterator
      while (argsIt.hasNext) {
        val arg = argsIt.next()
        if (arg.isLeft) {
          val t = arg.left.get
          result = result :+ Left(termSimp0(t))
        } else {
          result = result :+ arg
        }
      }
      result
    }
  }
}

/**
  * Moves Quantifiers as far into the
  * term as possible
  */
object Miniscope extends CalculusRule {
  import leo.datastructures.Term._
  import leo.modules.HOLSignature._

  type QUANT_LIST = Vector[MiniscopeBinder]
  type QUANT_ITERATOR = Iterator[MiniscopeBinder]

  private final case class PushResult(retained: Vector[MiniscopeBinder],
                                      leftQuants: QUANT_LIST,
                                      leftSubst: Subst,
                                      rightQuants: QUANT_LIST,
                                      rightSubst: Subst,
                                      decisions: Vector[MiniscopePushDecision])

  type PUSH_TYPE = Int
  @inline final val BOTH : PUSH_TYPE = 3
  @inline final val NONE : PUSH_TYPE = 0
  @inline final val LEFT : PUSH_TYPE = 1
  @inline final val RIGHT : PUSH_TYPE = 2

  final val inferenceStatus = SZS_Theorem
  final val name = "miniscope"

  final def apply(t : Term, pol : Boolean)(implicit sig: Signature): Term = {
    applyWithTrace(t, pol)._1
  }

  /** Run the ordinary Miniscope traversal while retaining its source decisions. */
  final def applyWithTrace(t: Term, pol: Boolean)(implicit sig: Signature): (Term, MiniscopeTrace) = {
    val observations = Vector.newBuilder[MiniscopeObservation]
    val result = apply0(t, pol, Vector.empty, Position.root, observations)
    (result, MiniscopeTrace(observations.result()))
  }

  /**
    *
    * Performs miniscoping.
    * quants is a stack of removed quantifiers. Its storedUniversal member
    * retains the previous polarity-adjusted Boolean used by quantToTerm.
    *
    * @param t The term to miniscope
    * @param pol The current polarity
    * @param quants The current quantifier
    * @param sig the signature
    * @return a miniscoped term
    */
  private def apply0(t : Term, pol : Boolean, quants : QUANT_LIST,
                     sourcePosition: Position,
                     observations: scala.collection.mutable.Builder[MiniscopeObservation, Vector[MiniscopeObservation]])
                    (implicit sig : Signature): Term = {
    t match {
      case Exists(ty :::> body) =>
        val binder = MiniscopeBinder(sourcePosition, sourceUniversal = false, storedUniversal = !pol, typ = ty)
        apply0(body, pol, quants :+ binder, sourcePosition.argPos(2).abstrPos, observations)
      case Forall(ty :::> body) =>
        val binder = MiniscopeBinder(sourcePosition, sourceUniversal = true, storedUniversal = pol, typ = ty)
        apply0(body, pol, quants :+ binder, sourcePosition.argPos(2).abstrPos, observations)
      case Not(a) =>
        quants.indices.foreach { ordinal =>
          observations += MiniscopeCrossNegation(sourcePosition, ordinal)
        }
        Not(apply0(a, !pol, quants, sourcePosition.argPos(1), observations))
      case (a & b) =>
        val pushed = pushQuants(a, b, quants, pol, pol)
        recordPushDecisions(sourcePosition, quants.size, pushed.decisions, observations)
        val amini = apply0(a.substitute(pushed.leftSubst).betaNormalize, pol,
          pushed.leftQuants, sourcePosition.argPos(1), observations)
        val bmini = apply0(b.substitute(pushed.rightSubst).betaNormalize, pol,
          pushed.rightQuants, sourcePosition.argPos(2), observations)
        prependQuantList(&(amini, bmini), pol, pushed.retained.iterator)
      case (a ||| b) =>
        val pushed = pushQuants(a, b, quants, pol, !pol)
        recordPushDecisions(sourcePosition, quants.size, pushed.decisions, observations)
        val amini = apply0(a.substitute(pushed.leftSubst).betaNormalize, pol,
          pushed.leftQuants, sourcePosition.argPos(1), observations)
        val bmini = apply0(b.substitute(pushed.rightSubst).betaNormalize, pol,
          pushed.rightQuants, sourcePosition.argPos(2), observations)
        prependQuantList(|||(amini, bmini), pol, pushed.retained.iterator)
      case Impl(a, b) =>
        val pushed = pushQuants(a, b, quants, pol, !pol)
        recordPushDecisions(sourcePosition, quants.size, pushed.decisions, observations)
        val amini = apply0(a.substitute(pushed.leftSubst), !pol,
          pushed.leftQuants, sourcePosition.argPos(1), observations)
        val bmini = apply0(b.substitute(pushed.rightSubst), pol,
          pushed.rightQuants, sourcePosition.argPos(2), observations)
        prependQuantList(Impl(amini, bmini), pol, pushed.retained.iterator)
      case other =>
        prependQuantList(other, pol, quants.reverseIterator)
    }
  }

  /** Decisions are tested inner-to-outer; ordinals name the outer-to-inner prefix. */
  private def recordPushDecisions(sourcePosition: Position,
                                  pendingCount: Int,
                                  decisions: Vector[MiniscopePushDecision],
                                  observations: scala.collection.mutable.Builder[MiniscopeObservation, Vector[MiniscopeObservation]]): Unit = {
    decisions.zipWithIndex.foreach { case (decision, testedIndex) =>
      val ordinal = pendingCount - 1 - testedIndex
      decision.movement match {
        case MiniscopeNoPush => observations += MiniscopeStopAtConnective(sourcePosition, ordinal)
        case movement => observations += MiniscopePushAtConnective(sourcePosition, ordinal, movement)
      }
    }
  }

  /**
    *
    * @param left The left side of the operator
    * @param right The right side of the operator
    * @param quants The quantifiers seen to this point
    * @param pol the current polarity
    * @param and if(true) op = AND else op = OR
    * @return
    */
  @inline private final def pushQuants(left : Term, right : Term, quants : QUANT_LIST, pol : Boolean, and : Boolean) : PushResult = {
    val it = quants.reverseIterator
    var leftQ : QUANT_LIST = Vector() // Quantifiers pushed left
    var leftSubst : Seq[Int] = Seq()  // Substitution (reversed) removed Quants left
    var rightQ : QUANT_LIST = Vector()  // Quantifiers pushed right
    var rightSubst : Seq[Int] = Seq()  // Substitution (reversed) removed Quants right
    val decisions = Vector.newBuilder[MiniscopePushDecision]
    var loop = 1
    while(it.hasNext){
      val q = it.next()
      val (occurrences, push) = testPush(left, right, loop, q.storedUniversal, and)
      val movement = push match {
        case NONE => MiniscopeNoPush
        case LEFT => MiniscopePushLeft
        case RIGHT => MiniscopePushRight
        case BOTH => MiniscopePushBoth
      }
      decisions += MiniscopePushDecision(q, loop,
        (occurrences & LEFT) == LEFT, (occurrences & RIGHT) == RIGHT, movement)
      if(push != 0) {
        if ((push & LEFT) == LEFT) leftQ = q +: leftQ // Push the quantifier left if possible
        val nFrontl = leftQ.size
        leftSubst = (if(nFrontl > 0) nFrontl else 1) +: leftSubst      // Update indizes

        if((push & RIGHT) == RIGHT) rightQ = q +: rightQ
        val nFrontr = rightQ.size
        rightSubst = (if(nFrontr > 0) nFrontr else 1)  +: rightSubst
      } else {
        val lSub = revListToSubst(leftSubst, leftQ.size)
        val rSub = revListToSubst(rightSubst, rightQ.size)
        return PushResult((Iterator(q) ++ it).toVector, leftQ, lSub, rightQ, rSub,
          decisions.result())
      }
      loop += 1
    }
    PushResult(Vector.empty, leftQ, revListToSubst(leftSubst, leftQ.size),
      rightQ, revListToSubst(rightSubst, rightQ.size), decisions.result())
  }

  @inline private final def revListToSubst(preSubst : Seq[Int], shift : Int) = {
    var s : Subst = Subst.shift(shift)
    val it = preSubst.iterator
    while(it.hasNext){
      s = BoundFront(it.next()) +: s
    }
    s
  }

  @inline private final def testPush(left : Term, right : Term, bound : Int, quant : Boolean, and : Boolean) : (PUSH_TYPE, PUSH_TYPE) = {
    var result = 0
    if (left.looseBounds.contains(bound)) result |= 1
    if (right.looseBounds.contains(bound)) result |= 2

    val push = if((!quant && and || quant && !and) && result == 3) 0 else result
    (result, push)
  }


  /**
    * @param quants Reverse Iterator of the quantifier prefix
    */
  private def prependQuantList(t : Term, pol : Boolean, quants : QUANT_ITERATOR) : Term = {
    var itTerm : Term = t
    while(quants.hasNext){
      val binder = quants.next()
      itTerm = quantToTerm(binder.storedUniversal, pol)(\(binder.typ)(itTerm))
    }
    itTerm
  }

  private def quantToTerm(quant : Boolean, pol : Boolean) : HOLUnaryConnective = {
    val realQuant = if(pol) quant else !quant
    if(realQuant) Forall else Exists
  }
}
