package leo

import leo.datastructures.Clause.asTerm

import java.io.{PrintWriter, StringWriter}
import leo.datastructures.{Literal, _}
import leo.modules.calculus.CalculusRule
import leo.modules.output.{DataformSZS, Output, StatusSZS, ToTHF}
import leo.modules.proof_object.CompressProof

import scala.annotation.elidable
import scala.collection.immutable.HashSet

/**
  * Utility methods for printing debug and similar information
  *
  * @author Max Wisniewski, Alexander Steen
  * @since 12/1/14
  */
package object modules {
  class SZSException(val status : StatusSZS, message : String = "", val debugMessage: String = "", cause : Throwable = null) extends RuntimeException(message, cause)

  case class SZSResult(status : StatusSZS, problem: String, furtherInfo: String = "") extends Output {
    override def apply(): String = if (furtherInfo == null || furtherInfo == "") {
      s"% SZS status ${status.apply()} for $problem"
    } else {
      s"% SZS status ${status.apply()} for $problem : $furtherInfo"
    }
  }

  case class SZSOutput(dataform : DataformSZS, problem: String, content: String, furtherInfo: String = "") extends Output {
    override def apply(): String = if (furtherInfo == null || furtherInfo == "") {
      s"% SZS output start ${dataform.apply()} for $problem\n" +
        content + "\n" +
        s"% SZS output end ${dataform.apply()} for $problem"
    } else {
      s"% SZS output start ${dataform.apply()} for $problem : $furtherInfo\n" +
        content + "\n" +
        s"% SZS output end ${dataform.apply()} for $problem"
    }
  }

  /////////////////////////////////////////////////////////////
  /// Signature queries
  /////////////////////////////////////////////////////////////

  def printSignature(s: Signature): Unit = {
    Out.output(signatureAsString(s))
  }

  def printUserDefinedSignature(sig: Signature): Unit = {
    Out.output(s"Name\t|\tId\t|\tType/Kind\t|\tDef.\t|\tProperties")
    Out.output(userDefinedSignatureAsString(sig))
  }

  def signatureAsString(s: Signature): String = {
    import leo.datastructures.Signature.{lexStatus,multStatus}
    val sb = new StringBuilder()
    sb.append(s"Name\t|\tId\t|\tType/Kind\t|\tDef.\t|\tProperties\n")
    s.allConstants.foreach { c => {
      val c1 = s(c)
      sb.append(s"${c1.name}\t|\t")
      sb.append(s"${c1.key}\t|\t")
      c1.ty foreach { ty => sb.append(s"${ty.pretty(s)}\t|\t")}
      c1.kind foreach { kind => sb.append(s"${kind.pretty}\t|\t")}
      if (c1.hasDefn)
        sb.append(s"${c1._defn.pretty(s)}\t|\t")
      else
        sb.append(s"---\t|\t")
      if (c1.status == lexStatus) sb.append("lex,")
      if (c1.status == multStatus) sb.append("mult,")
      if (c1.isASymbol) sb.append("A,")
      if (c1.isCSymbol) sb.append("C,")
      if (isPropSet(Signature.PropSkolemConstant, c1.flag)) sb.append("SK, ")
      if (isPropSet(Signature.PropFixed, c1.flag)) sb.append("Fix, ")
      if (isPropSet(Signature.PropChoice, c1.flag)) sb.append("Choice fun, ")
      if (c1.isExternal) sb.append("Ext")
      sb.append("\n")
    }
    }
    sb.toString()
  }

  def userDefinedSignatureAsString(s: Signature): String = {
    import leo.datastructures.Signature.{lexStatus,multStatus}
    val sb = new StringBuilder()
    s.allUserConstants.foreach { c => {
      val c1 = s(c)
      sb.append(s"${c1.name}\t|\t")
      sb.append(s"${c1.key}\t|\t")
      c1.ty foreach { ty => sb.append(s"${ty.pretty(s)}\t|\t")}
      c1.kind foreach { kind => sb.append(s"${kind.pretty}\t|\t")}
      if (c1.hasDefn)
        sb.append(s"${c1._defn.pretty(s)}\t|\t")
      else
        sb.append(s"---\t|\t")
      if (c1.status == lexStatus) sb.append("lex,")
      if (c1.status == multStatus) sb.append("mult,")
      if (c1.isASymbol) sb.append("A,")
      if (c1.isCSymbol) sb.append("C,")
      if (isPropSet(Signature.PropSkolemConstant, c1.flag)) sb.append("SK, ")
      if (isPropSet(Signature.PropFixed, c1.flag)) sb.append("Fix, ")
      if (isPropSet(Signature.PropChoice, c1.flag)) sb.append("Choice fun, ")
      if (c1.isExternal) sb.append("Ext")
      sb.append("\n")
    }
    }
    sb.toString()
  }

  def userConstantsForProof(sig: Signature): String = {
    val sb: StringBuilder = new StringBuilder()
    sig.allUserConstants.foreach { key =>
      val name = sig.apply(key).name
      sb.append(ToTHF(key)(using sig))
      sb.append("\n")
    }
    sb.dropRight(1).toString()
  }

  /** Required user symbols as a set. Cycles are logged but tolerated. */
  def saturatedUserSignature(symbolsInProof: Set[Signature.Key])(implicit sig: Signature): Set[Signature.Key] =
    collectUserSignature(symbolsInProof, rejectCycles = false).toSet

  /** Required user symbols, with every dependency before its users and stable name ordering
    * between independent symbols. Skip directly self-referential bodies as in δ_expand_upTo.
    * Other cycles are logged and rejected.
    */
  def orderedUserSignature(symbolsInProof: Set[Signature.Key],
                           extraDependencies: Map[Signature.Key, Set[Signature.Key]] = Map.empty)
                          (implicit sig: Signature): Vector[Signature.Key] =
    collectUserSignature(symbolsInProof, rejectCycles = true, extraDependencies)

  private def collectUserSignature(symbolsInProof: Set[Signature.Key], rejectCycles: Boolean,
                                   extraDependencies: Map[Signature.Key, Set[Signature.Key]] = Map.empty)
                                  (implicit sig: Signature): Vector[Signature.Key] = {
    val userSymbols = sig.allUserConstants
    var visited = Set.empty[Signature.Key]
    var active = Set.empty[Signature.Key]
    val ordered = Vector.newBuilder[Signature.Key]

    def visitAll(symbols: Set[Signature.Key]): Unit =
      symbols.iterator.filter(userSymbols.contains).toVector.sortBy(key => sig(key).name).foreach(saturate)

    def saturate(sym: Signature.Key): Unit = {
      if (active.contains(sym)) {
        val message = s"Cyclic definition dependency at symbol '${sig(sym).name}'"
        Out.warn(message)
        if (rejectCycles) throw new IllegalArgumentException(message)
      } else if (userSymbols.contains(sym) && !visited.contains(sym)) {
        visited += sym
        active += sym
        val info = sig(sym)
        if (info.hasType) visitAll(info._ty.symbols)
        val includeDefinition = if (rejectCycles) info.hasNonSelfReferentialDefn else info.hasDefn
        if (includeDefinition) {
          visitAll(info._defn.symbols.distinct)
          visitAll(info._defn.typeSymbols)
        }
        visitAll(extraDependencies.getOrElse(sym, Set.empty))
        active -= sym
        ordered += sym
      }
    }

    visitAll(symbolsInProof)
    ordered.result()
  }

  def userSignatureToTPTP(symbolsInProof: Set[Signature.Key], definitionsInProof: Set[Signature.Key] = Set.empty)(implicit sig: Signature): String = {
    val sb: StringBuilder = new StringBuilder()
    val relevantSymbols: Set[Signature.Key] = saturatedUserSignature(symbolsInProof)

    val (userTypes, otherSymbols) = relevantSymbols.partition(key => sig(key).hasKind)
    // first print all user types (sorts)
    userTypes.foreach { key =>
      sb.append(ToTHF(key))
      sb.append("\n")
    }
    // then print all type declarations
    otherSymbols.foreach { key =>
      sb.append(ToTHF(key, typeOnly = true))
      sb.append("\n")
    }
    // then print definitions
    otherSymbols.foreach { key =>
      if (sig(key).hasDefn && !definitionsInProof.contains(key)) {
        sb.append(ToTHF.definitionToTPTP(key))
        sb.append("\n")
      }
    }
    sb.dropRight(1).toString()
  }


  /////////////////////////////////////////////////////////////
  /// Proof printing and associated methods
  /////////////////////////////////////////////////////////////
  type Proof = Seq[ClauseProxy]

  final def compressedProofOf(important : Set[CalculusRule])(cl: ClauseProxy) : Proof = {
    var sf : Set[ClauseProxy] = new HashSet[ClauseProxy]
    var proof : Proof = Vector()
    def compress(cl : ClauseProxy) : ClauseProxy = CompressProof.compressAnnotation(cl.asInstanceOf[AnnotatedClause])(CompressProof.lastImportantStep(important))

    def derivationProof(f: ClauseProxy): Unit = {
      if (!sf.exists(c => c.id == f.id)) {
        sf = sf + f
        f.annotation.parents.foreach(f => derivationProof(compress(f)))
        proof = f +: proof
        //        f.annotation match {
        //          case InferredFrom(_, fs) =>
        //            fs.foreach(f => derivationProof(f._1))
        //              proof = f +: proof
        //          case _ =>
        //              proof = f +: proof
        //        }
      }
    }
    derivationProof(compress(cl))
    proof.reverse
  }

  final def proofOf(cl: ClauseProxy): Proof = {
    var sf : Set[ClauseProxy] = new HashSet[ClauseProxy]
    var proof : Proof = Vector()

    def derivationProof(f: ClauseProxy): Unit = {
      if (!sf.exists(c => c.id == f.id)) {
        sf = sf + f
        f.annotation.parents.foreach(f => derivationProof(f))
        proof = f +: proof
        //        f.annotation match {
        //          case InferredFrom(_, fs) =>
        //            fs.foreach(f => derivationProof(f._1))
        //              proof = f +: proof
        //          case _ =>
        //              proof = f +: proof
        //        }
      }
    }
    derivationProof(cl)
    proof.reverse
  }

  final def proofToTPTP(proof: Proof)(implicit sig: Signature): String = {
    if (Configuration.isSet("DEBUG"))
      proof.map(_.pretty(sig)).mkString("\n")
    else {
      def skolemParent(annotation: ClauseAnnotation): Option[Long] = annotation match {
        case ClauseAnnotation.InferredFrom(leo.modules.calculus.CnfSkolem, parents, _) if parents.nonEmpty =>
          Some(parents.head._1.id)
        case ClauseAnnotation.CompressedRule(_, underlying) => skolemParent(underlying)
        case _ => None
      }
      val skolemParents = proof.flatMap(cl => skolemParent(cl.annotation)).toSet
      proof.map(cl => mkTPTP(cl, skolemParents.contains(cl.id))(sig)).mkString("\n")
    }
  }

  private def mkTPTP(cl : ClauseProxy, uniqueBinderNames: Boolean)(sig: Signature) : String = {
    try{
      ToTHF.withAnnotation(cl, uniqueBinderNames)(using sig)
    } catch {
      case e : Throwable => leo.Out.warn(s"Could not translate: ${cl.pretty}.\n Error: ${e.toString}"); cl.pretty
    }
  }

  final def symbolsInProof(p: Proof): Set[Signature.Key] = {
    p.flatMap(cl => cl.cl.lits.flatMap(l => l.left.symbols.distinct ++ l.right.symbols.distinct)).toSet
  }

  final def typeSymbolsInProof(proof: Proof): Set[Signature.Key] = {
    proof.iterator.flatMap { step =>
      val binders = step.cl.implicitlyBound.iterator.flatMap { case (_, ty) => ty.symbols }
      val literals = step.cl.lits.iterator.flatMap(lit => lit.left.typeSymbols ++ lit.right.typeSymbols)
      binders ++ literals
    }.toSet
  }

  final def symbolsInProofAnnotations(proof: Proof): Set[Signature.Key] = {
    def outputs(annotation: ClauseAnnotation): Iterator[Output] = annotation match {
      case ClauseAnnotation.InferredFrom(_, parents, info) => parents.iterator.map(_._2) ++ info.iterator
      case ClauseAnnotation.CompressedRule(rules, underlying) => rules.iterator.map(_._2) ++ outputs(underlying)
      case ClauseAnnotation.FromSystem(_, _, info) => info.iterator
      case _ => Iterator.empty
    }
    proof.iterator.flatMap(step => outputs(step.annotation)).filter(_ != null).flatMap(_.referencedSymbols).toSet
  }

  final def numbersInProof(p: Proof): Set[Term] = {
    p.flatMap(cl => cl.cl.lits.flatMap(l => l.left.numbers.distinct ++ l.right.numbers.distinct)).toSet
  }

  /** Omit only definitions actually printed as proof formulas, not their dependencies. */
  final def definedSymbolsInProof(proof: Proof)(implicit sig: Signature): Set[Signature.Key] =
    proof.iterator.filter(step => step.role == Role_Definition && Clause.unit(step.cl)).flatMap { step =>
      val literal = step.cl.lits.head
      if (!literal.equational || !literal.polarity) None
      else Term.Symbol.unapply(literal.left).filter(key =>
        sig(key).hasDefn && literal.right == sig(key)._defn)
    }.toSet

  final def axiomsInProof(p: Proof): Set[ClauseProxy] = {
    p.filter(_.role == Role_Axiom).toSet
  }

  final def conjInProof(p: Proof): Boolean = {
    p.exists(c => c.role == Role_Conjecture || c.role == Role_NegConjecture)
  }


  /////////////////////////////////////////////////////////////
  /// Other stuff.
  /////////////////////////////////////////////////////////////

  @inline final def termToClause(t: Term, polarity: Boolean = true): Clause = {
    Clause(Vector(Literal.mkLit(t, polarity)))
  }


  def stackTraceAsString(e: Throwable): String = {
    val sw = new StringWriter()
    e.printStackTrace(new PrintWriter(sw))
    sw.toString
  }

  @elidable(elidable.FINE) final def myAssert(condition: => Boolean): Unit = {assert(condition)}
  @elidable(elidable.FINE) final def myAssert(condition: => Boolean, msg: => String): Unit = {assert(condition, msg)}
}
