package leo.modules.output.LPoutput.NewLpDatastructures

import leo.datastructures.{Signature, isPropSet}
import leo.modules.output.LPoutput.NewLpDatastructures.Stmt._
import leo.modules.output.LPoutput.NewLpDatastructures.LpTerm._
import leo.modules.output.LPoutput.NewLpDatastructures.LpProofScript._
import leo.modules.output.LPoutput.NewLpDatastructures.lpEncSig._
import leo.modules.output.LPoutput.NewLpDatastructures.nameGeneration.{nameInt, nameRational, nameReal}
import leo.modules.output.LPoutput.NewLpDatastructures.tptpConstMappings.{leoBinders, leoTypedConnectives, leoUntypedConnectives}
import leo.modules.output.LPoutput.OldLpDatastructures.lpDatastructures.PrettyConfig

//////////////////////////////////////////
// Utility for pretty printing Lambdai
// Statements, Terms and Types
//////////////////////////////////////////

/** Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic) */
final case class RenderOptions(sigPrefix: Boolean = true, formulaPrefix: Boolean = true, monomorphic: Boolean = true,
                               explicitTypes: Boolean = false)

object Renderer {

  // ** Printing of Statements

  /**
    * Print Lambdapi statements (declarations, definitions, rules)
    *
    * @param s     original statement
    * @param sig Lambdapi Signature
    * @param ro Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic)
    * @return The statement as a string
    * */
  def stmt(s: Stmt, sig: LpSig, ro: RenderOptions = RenderOptions()): String = s match {
    case Declaration(n, params, res, imps) =>
      val imp = if (imps.isEmpty) "" else s" ${imps.map { case (n, t) => s"[${n.value} : ${ty(t, ro, sig)}]" }.mkString(" ")}"
      val par = if (params.isEmpty) "" else s" ${params.map { case (n, t) => s"(${n.value} : ${ty(t, ro, sig)})" }.mkString(" ")}"
      s"symbol ${n.value}$imp$par: ${ty(res, ro, sig)};\n"

    case Definition(n, params, tyOpt, body, imps, mods) =>
      val mod = if (mods.isEmpty) "" else mods.map {
        case Opaque => "opaque "
      }.mkString("")
      val imp = if (imps.isEmpty) "" else s" ${imps.map { case (n, t) => s"[${n.value} : ${ty(t, ro, sig)}]" }.mkString(" ")}"
      val par = if (params.isEmpty) "" else s" ${params.map { case (n, t) => s"(${n.value} : ${ty(t, ro, sig)})" }.mkString(" ")}"
      val colonTy = tyOpt.fold("")(t => s": ${ty(t, ro, sig)}")
      val eq = body match {
        case DefBody.LpTermBody(t0) => " " + renderTerm(t0, ro, sig) + ";"
        case DefBody.ProofBody(p) =>
          val proofScript = indent(proofBody(p, ro, sig, terminateLegacy = true))
          "\n" + "begin\n" + proofScript + "\nend;"
      }
      s"${mod}symbol ${n.value}$imp$par$colonTy ≔$eq\n"

    case Rule(h, vars, rhs) =>
      val vs = if (vars.isEmpty) "" else " " + vars.map(_.value).mkString(" ")
      s"rule ${renderTerm(h, ro, sig)}$vs ↪ ${renderTerm(rhs, ro, sig)};\n"
  }

  /** Render new and legacy script fragments in their original order.
    * The caller supplies the enclosing `begin/end` or local `have` braces and indentation.
    *
    * @param terminateLegacy true for top-level definitions, where the final legacy
    *                        fragment needs a separator before `end`; false preserves
    *                        its existing optional separator before a local closing brace
    */
  private def proofBody(body: LpProofScript.Body, ro: RenderOptions, sig: LpSig,
                        terminateLegacy: Boolean = false): String = body.zipWithIndex.map {
    // New tactics already include their terminating semicolon in `proof`.
    case (Left(step), _) => proof(step, ro, sig)
    case (Right(script), index) =>
      // Reuse the legacy printer for nested proofs and the caller's symbol prefixes.
      val config = PrettyConfig(ro.sigPrefix, ro.formulaPrefix, Some((key, qualify) =>
        qname(sig.typeNames(key), ro.copy(sigPrefix = ro.sigPrefix && qualify))), Some(name =>
        if (sig.orig.exists(name) && isPropSet(Signature.PropSkolemConstant, sig.orig(name).flag))
          qname(sig.termNames(sig.orig(name).key), ro)
        else name), if (sig.portableNames) Some((key, qualify) =>
          qname(sig.termNames(key), ro.copy(sigPrefix = ro.sigPrefix && qualify))) else None)
      val rendered = script.pretty(config)
      // Legacy fragments omit their final separator inside a local have.
      // Fragments need separators before subsequent fragments or top-level `end`.
      val needsSeparator = terminateLegacy || index < body.size - 1
      // Empty fragments contribute no tactic; already-terminated fragments need no extra ';'.
      if (needsSeparator && rendered.trim.nonEmpty && !rendered.trim.endsWith(";")) rendered + ";"
      else rendered
  }.mkString("\n")

  /**
    * Print Lambdapi proof scripts
    *
    * @param p   proof script to be encoded
    * @param ro  Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic)
    * @param sig Lambdapi Signature
    * @return The proof script as a string
    * */
  def proof(p: LpProofScript, ro: RenderOptions, sig: LpSig): String = {
    p match {
    case Refine(t, subs) =>
      val proofScript = if (subs.isEmpty) "" else s"\n${curly(subs.map(step => indent(proof(step, ro, sig))).mkString("\n"))}"
      s"refine ${renderTerm(t, ro, sig)}$proofScript;"
    case Have(n, ty0, pr) =>
      val proofScript = curly(proofBody(pr, ro, sig))
      s"have ${n.value} : ${ty(ty0, ro, sig)}\n" + indent(proofScript) + ";"
    case Rewrite(pattern, rule, side) =>
      val sside = side match {
        case Side.Left => " left ";
        case Side.Right => " "
      }
      val pat = pattern.fold("") { p =>
        val inside = if (p.searchInside) "in " else ""
        s".[$inside${termP(p.hole, ro, 0, sig)} in ${termP(p.LpTerm, ro, 0, sig)}] "
      }
      s"rewrite$sside$pat${renderTerm(rule, ro, sig)};"
    case Reflexivity => "reflexivity;"
    case Simplify(ns,onlyBeta,typeSymbols,termSymbols) =>
      val maybeRuleOff = if (onlyBeta) " rule off " else ""
      val names = ns.map(_.value) ++ typeSymbols.map(typeName(_, ro, sig)) ++
        termSymbols.map(ref => renderTerm(LpTerm.Const[Level.Meta](ref), ro, sig))
      s"simplify ${names.mkString(" ")}$maybeRuleOff;"
    case Repeat(step) => s"repeat ${proof(step, ro, sig).stripSuffix(";")};"
    case OrElse(first, second) =>
      s"orelse ${proof(first, ro, sig).stripSuffix(";")} ${proof(second, ro, sig).stripSuffix(";")};"
    case Try(step) => s"try ${proof(step, ro, sig).stripSuffix(";")};"
    case Eval(tac) => s"eval ${renderTerm(tac, ro, sig)};"
    case Comment(com) => s"// $com;"
    case Admit => s"admit;"
    case Assume(vars) => s"assume ${vars.map(_.value).mkString(" ")};"
    case SetType(name, value) => s"set ${name.value} ≔ ${olTy(value, ro, sig)};"
  }
  }

  // ** Printing of terms

  /**
    * Print encoded Meta-level terms
    *
    * @param t   Lambdapi Object-level type
    * @param ro  Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic)
    * @param sig Lambdapi Signature
    * @return The type as a string
    * */
  def renderTerm(t: LpTerm[Level.Meta], ro: RenderOptions, sig: LpSig): String = {
    t match {
      case Var(n, _) => n.value
      case Const(SymRef.LP(qn)) => qname(qn, ro)
      case Const(SymRef.Leo(id)) => qname(sig.termNames(id), ro)
      case Lam(binding, body) =>
        val bodyStr = renderTerm(body, ro, sig)
        val (n, t0) = binding
        val dec = t0 match {
          case Some(t00) => s"(${n.value} : ${ty(t00, ro, sig)})"
          case None => n.value
        }
        s"(λ $dec, $bodyStr)"
      case Let((name, domain), value, body) =>
        s"(let ${name.value} : ${ty(domain, ro, sig)} ≔ ${renderTerm(value, ro, sig)} in ${renderTerm(body, ro, sig)})"
      case App(f, args) =>
        val (imps, exps) = args.partition(arg => arg.isInstanceOf[Arg.Implicit[_]] || arg.isInstanceOf[Arg.ImplicitTypeArg[_]])
        val is = if (imps.isEmpty) "" else " " + imps.map {
          case Arg.Implicit(t1) => s"[${renderTerm(t1, ro, sig)}]"
          case Arg.ImplicitTypeArg(t1) => s"[${olTy(t1, ro, sig)}]"
        }.mkString(" ")
        val es = if (exps.isEmpty) "" else " " + exps.map {
          case Arg.Explicit(t1) => renderTerm(t1, ro, sig)
          case Arg.ExplicitTypeArg(t1) => olTy(t1, ro, sig)

        }.mkString(" ")
        s"(${renderTerm(f, ro, sig)}$is$es)"
      case Wildcard() => "_"
      case Obj(t) => termP(t, ro, Prec.Atom, sig)
      case TptpInt(n) => qname(QName.in(Prefix.Sig, nameInt(n)), ro)
      case LpString(t) => s"\"${renderTerm(t,  ro, sig)}\""
      case LpInt(n) => n.toString()
      case RewritePattern(pattern, hole, searchInside) =>
        val inside = if (searchInside) "in " else ""
        s".[$inside${termP(hole, ro, Prec.Atom, sig)} in ${termP(pattern, ro, Prec.Atom, sig)}]"
      case LpList(els) => if (els.isEmpty) "□" else s"(${els.map(renderTerm(_, ro, sig)).mkString(" ⸬ ")} ⸬ □)"
    }
  }

  /**
    * Print object-logical encoded terms
    *
    * @param t  Lambdapi Object-level term
    * @param ro  Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic)
    * @param ctx the Prec of the environemnt
    * @param sig Lambdapi Signature
    * @return The object level term as a string
    * */
  def termP(t: LpTerm[Level.Obj], ro: RenderOptions, ctx: Int, sig: LpSig): String = {
    t match {

      // ** Binary connectives
      case LogicConst.And(l, r) =>
        val ls = termP(l, ro, Prec.And, sig)
        val rs = termP(r, ro, Prec.And, sig)
        bin(andStr, Prec.And, ls, rs, ctx)
      case LogicConst.Or(l, r) =>
        val ls = termP(l, ro, Prec.Or, sig)
        val rs = termP(r, ro, Prec.Or, sig)
        bin(orStr, Prec.Or, ls, rs, ctx)
      case LogicConst.Imp(l, r) =>
        val ls = termP(l, ro, Prec.Imp, sig)
        val rs = termP(r, ro, Prec.Imp - 1, sig)
        bin(impStr, Prec.Imp, ls, rs, ctx)
      case LogicConst.Eq(a, l, r) =>
        if (ro.explicitTypes)
          typedApplication(eqStr, a, Seq(Arg.Explicit(l), Arg.Explicit(r)), ro, ctx, sig)
        else {
          val ls = termP(l, ro, Prec.Eq + 1, sig)
          val rs = termP(r, ro, Prec.Eq + 1, sig)
          bin(eqStr, Prec.Eq, ls, rs, ctx)
        }

      // ** Unary connectives
      case LogicConst.Not(x) =>
        val xs = termP(x, ro, Prec.Not, sig)
        paren(ctx > Prec.Not, s"$negStr $xs")

      // ** TPTP connectives abstracted away in the Lambdapi encoding
      case LogicConst.InEq(t, l, r) =>
        termP(LogicConst.Not(LogicConst.Eq(t, l, r)),ro, ctx, sig)

      // ** Binders
      // Prefer a supplied domain to a lambda annotation when both are present.
      case LpTerm.App(LpTerm.Const(SymRef.Leo(i)), Arg.ExplicitTypeArg(a) +: args)
        if ro.explicitTypes && leoBinders.contains(i) =>
        typedApplication(qname(sig.termNames(i), ro), a, args, ro, ctx, sig)
      case LpTerm.App(LpTerm.Const(SymRef.Leo(i)), Seq(Arg.Explicit(LpTerm.Lam((n, Some(a)), body))))
        if leoBinders.contains(i) =>
        binderApplication(qname(sig.termNames(i), ro), (n, a), body, ro, ctx, sig)
      case LpTerm.App(LpTerm.Const(SymRef.Leo(i)),
        Seq(Arg.ExplicitTypeArg(_), Arg.Explicit(LpTerm.Lam((n, Some(a)), body))))
        if leoBinders.contains(i) =>
        binderApplication(qname(sig.termNames(i), ro), (n, a), body, ro, ctx, sig)

      // ** Placeholder
      case Wildcard() => "_"

      // ** Variables
      case LpTerm.Var(n, _) => n.value

      // ** Unapplied connectives
      case LpTerm.Const(SymRef.Leo(i)) if (leoTypedConnectives ++ leoUntypedConnectives ++ leoBinders).contains(i) =>
        val ifs = qname(sig.termNames(i), ro)
        s"($ifs)"

      // ** generic Constants
      case LpTerm.Const(SymRef.Leo(i)) =>
        val name = sig.termNames(i)
        qname(name, ro)
      case LpTerm.Const(SymRef.LP(qn)) => qname(qn, ro)

      // ** Lambda abstraction
      case LpTerm.Lam(bind, body) =>
        val (n, t0) = bind
        val dec = t0 match {
          case Some(t00) => s"(${n.value} : ${ty(t00, ro, sig)})"
          case None => n.value
        }
        paren(ctx > Prec.Min, s"λ $dec, ${termP(body, ro, Prec.Min, sig)}")

        // ** partially applied connectives
      case LpTerm.App(LpTerm.Const(SymRef.Leo(i)), args) if leoBinders.keySet.toSeq.contains(i) =>
        val ifs = qname(sig.termNames(i), ro)
        val encArgs: Seq[String] = args match {
          case Nil => Seq()
          // Keep complete predicate applications implicit in the ordinary mode.
          case Seq(Arg.ExplicitTypeArg(_), predicate @ Arg.Explicit(_)) =>
            renderArgs(Seq(predicate), ro, sig)
          case Arg.ExplicitTypeArg(t) +: remArgs => s"[${olTy(t, ro, sig)}]" +: renderArgs(remArgs,ro,sig)
          case _ => renderArgs(args, ro, sig)
        }
        paren(ctx > Prec.App, s"($ifs) ${encArgs.mkString(" ")}")
      case LpTerm.App(LpTerm.Const(SymRef.Leo(i)), args) if leoTypedConnectives.keySet.toSeq.contains(i) =>
        val ifs0 = qname(sig.termNames(i), ro)
        val parenF = s"($ifs0)"
        val encArgs: Seq[String] = args match {
          case Nil => Seq()
          case Arg.ExplicitTypeArg(t) +: remArgs => s"[${olTy(t, ro, sig)}]" +: renderArgs(remArgs, ro, sig)
          case _ => renderArgs(args, ro, sig)
        }
        paren(ctx > Prec.App, s"$parenF ${encArgs.mkString(" ")}")
      case LpTerm.App(LpTerm.Const(SymRef.Leo(i)), args) if leoUntypedConnectives.keySet.toSeq.contains(i) =>
        val ifs0 = qname(sig.termNames(i), ro)
        val parenF = s"($ifs0)"
        val encArgs = renderArgs(args, ro, sig)
        paren(ctx > Prec.App, s"$parenF ${encArgs.mkString(" ")}")

        // ** generic application
       case LpTerm.App(f, args) =>
        val ifs = termP(f, ro, Prec.App, sig)
        val encArgs = renderArgs(args, ro, sig)
        paren(ctx > Prec.App, s"$ifs ${encArgs.mkString(" ")}")

        // ** numbers
      case TptpInt(n) => qname(QName.in(Prefix.Sig,nameInt(n)),ro)
      case TptpRational(n0, n1) => qname(QName.in(Prefix.Sig,nameRational(n0, n1)),ro)
      case TptpReal(n0, n1, n2) => qname(QName.in(Prefix.Sig,nameReal(n0, n1, n2)),ro)
      case LpInt(n) => n.toString()
      case LpList(els) => if (els.isEmpty) "□" else s"(${els.map(termP(_, ro, Prec.Not, sig)).mkString(" ⸬ ")} ⸬ □)"
    }
  }

  private object Prec {
    val Atom = 100
    val App = 90
    val Not = 80
    val Eq = 70
    val Imp = 40
    val Or = 50
    val And = 60
    val Min = 0
  }

  /** Enclose term in parenthesis if necessary */
  private def paren(need: Boolean, s: String) = if (need) s"($s)" else s

  /**
    * Enclose binary-connective term in parenthesis if necessary
    *
    * @param op  the binary operator as a string
    * @param pOp the Prec of the operator
    * @param ctx the Prec of the environemnt
    * @param lhs the term on the left as a string
    * @param rhs the term on the right as a string
    * @return The binary formula as a string enclosed in parenthesis if necessary
    * */
  private def bin(op: String, pOp: Int, lhs: String, rhs: String, ctx: Int) = paren(ctx >= pOp, s"$lhs $op $rhs")


  /** Print a logical symbol with its recorded implicit domain supplied explicitly. */
  private def typedApplication(symbol: String, domain: OlMonoType, args: Seq[Arg[Level.Obj]],
                               ro: RenderOptions, ctx: Int, sig: LpSig): String = {
    val arguments = renderArgs(args, ro, sig)
    val suffix = if (arguments.isEmpty) "" else " " + arguments.mkString(" ")
    paren(ctx > Prec.App, s"($symbol) [${olTy(domain, ro, sig)}]$suffix")
  }

  /** Use a lambda's recorded domain when no separate type argument was supplied. */
  private def binderApplication(symbol: String, binder: (Name, LpType), body: LpTerm[Level.Obj],
                                ro: RenderOptions, ctx: Int, sig: LpSig): String = binder._2 match {
    case LpType.El(domain) if ro.explicitTypes =>
      val predicate = LpTerm.Lam[Level.Obj](binder._1 -> Some(binder._2), body)
      typedApplication(symbol, domain, Seq(Arg.Explicit(predicate)), ro, ctx, sig)
    case _ =>
      val (name, domain) = binder
      s"($symbol(λ (${name.value} : ${ty(domain, ro, sig)}), ${termP(body, ro, Prec.Min, sig)}))"
  }

  /** Helper for printing an individual argument */
  private def renderArg(arg: Arg[Level.Obj], ro: RenderOptions, sig: LpSig) = {
    arg match {
      case Arg.Implicit(t) => s"[${termP(t, ro, 0, sig)}]"
      case Arg.Explicit(t) => termP(t, ro, Prec.Atom, sig)
      case Arg.ImplicitTypeArg(ty) => s"[${olTy(ty, ro, sig)}]"
      case Arg.ExplicitTypeArg(ty) => olTy(ty, ro, sig)
    }
  }

  /** Helper for printing a sequence of arguments */
  private def renderArgs(args: Seq[Arg[Level.Obj]], ro: RenderOptions, sig: LpSig) = {
    args.map(ar => renderArg(ar, ro, sig))
  }

  /** Helper for printing a name with potential prefixes */
  def qname(q: QName, ro: RenderOptions): String = q.file match {
    case Some(p) =>
      p match {
        case Prefix.Sig => if (ro.sigPrefix) s"S.${q.local.value}" else q.local.value
        case Prefix.Formula => if (ro.formulaPrefix) s"F.${q.local.value}" else q.local.value
      }
    case _ => q.local.value
  }

  /** Helper for adding indents to a string */
  private def indent(s: String): String = s.linesIterator.map("\t" + _).mkString("\n")

  /** Helper for enclosing a term in curly brackets */
  private def curly(s: String): String = s"{" + s + "}"


  // ** Printing of Types

  /**
    * Print encoded Meta-level types
    *
    * @param t   Lambdapi Object-level type
    * @param ro  Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic)
    * @param sig Lambdapi Signature
    * @return The type as a string
    * */
  def ty(t: LpType, ro: RenderOptions, sig: LpSig): String = t match {
    case LpType.LpSet => "Set"
    case LpType.El(ol) => s"$elStr ${olTy(ol, ro, sig)}"
    case LpType.ElScheme(scheme) => s"τₛ (${schemeTy(scheme, ro, sig)})"
    case LpType.Pi(bs, body) =>
      val b = bs.map {
        case `Var`(n, Some(t)) => s"(${n.value} : ${ty(t, ro, sig)})"
        case `Var`(n, None) => s"${n.value}"
      }.mkString(", Π ")
      s"Π $b, ${ty(body, ro, sig)}"
    case LpType.Arrow(a, b) => s"(${ty(a, ro, sig)} → ${ty(b, ro, sig)})"
    case LpType.Prf(a) => s"$prfStr ${termP(a, ro, Prec.Atom, sig)}"
    case LpType.Old(st) => st
  }

  private def schemeTy(scheme: OlPolyType, ro: RenderOptions, sig: LpSig): String = scheme match {
    case OlPolyType.LiftedMono(body) => s"↑ ${olTy(body, ro, sig)}"
    case OlPolyType.TyQuant(binders, body) =>
      binders.foldRight(s"↑ ${olTy(body, ro, sig)}") { (binder, tail) =>
        s"`∀ₛ ${binder.name.value}, $tail"
      }
  }

  /**
    * Print encoded Object-level types
    *
    * @param t   Lambdapi Object-level type
    * @param ro  Render Options dictating prefixing and level of implicitness of typing (depending on weather the problem is monomorphic)
    * @param sig Lambdapi Signature
    * @return The type as a string
    * */
  private def olTy(ol: OlMonoType, ro: RenderOptions, sig: LpSig): String = ol match {
    case OlMonoType.Base(ref) => typeName(ref, ro, sig)
    case OlMonoType.TyVar(n) => n.value
    case OlMonoType.Fun(args) => s"(${args.map(olTy(_, ro, sig)).mkString(s" $tyConStr ")})"
    case OlMonoType.TyApp(head, args) =>
      (typeName(head, ro, sig) +: args.map(olTy(_, ro, sig))).mkString("(", " ", ")")
  }

  private def typeName(ref: SymRef, ro: RenderOptions, sig: LpSig): String = ref match {
    case SymRef.LP(name) => qname(name, ro)
    case SymRef.Leo(id) => qname(sig.typeNames(id), ro)
  }
}


