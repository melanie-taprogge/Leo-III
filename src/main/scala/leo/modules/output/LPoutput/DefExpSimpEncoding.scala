package leo.modules.output.LPoutput

import leo.Out
import leo.datastructures.{Clause, ClauseProxy, Literal}
import leo.modules.output.LPoutput.EncodeResult.{Encoded, NotEncodable}
import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.output.LPoutput.NewLpDatastructures.LpProofScript._
import leo.modules.output.LPoutput.NewModularEncoding.ProofTermUtil.proofName
import leo.modules.output.LPoutput.SimplificationEncoding.{simplificationNeedsArithmeticTactic, simplificationTactic}
import leo.modules.saturatedUserSignature

object DefExpSimpEncoding {
  /** Ordinary exports verify expansion by conversion; GDV retains explicit equality rewriting.
    * Both paths preserve the separate optional simplification bridge.
    */
  def encode(child: ClauseProxy,
             parent: ClauseProxy,
             parentProof: LpTerm[Level.Obj],
             sig: LpSig,
             transparentDefinitions: Boolean = true): EncodeResult = {
    val keysWithDefn = if (transparentDefinitions) List.empty else {
      val allSymbols = saturatedUserSignature(Clause.symbols(parent.cl).distinct)(sig.orig)
      val keys = allSymbols.filter(key => sig.orig(key).hasDefn).toList
      if (keys.length > 5) {
        // Preserve the legacy cutoff and its existing unsupported diagnostic.
        Out.lp_debug_info(s"Skipping DefExp with more than 20 definitions (${keys.length})")
        return NotEncodable("Skipping DefExp with more than 50 definitions")
      }
      keys
    }

    val reducedTerm = child.furtherInfo.addInfoDefExp.getOrElse(
      throw new Exception("LP-Encoding: Trying to encode DefExSimp but reduced Term derived by Leo-III is not defined"))
    val encChild = TermEncoding.term2LP(Clause.asTerm(child.cl), Map.empty)
    val encExpanded = TermEncoding.term2LP(Literal.asTerm(reducedTerm), Map.empty)

    val (expansionSteps, expandedProof) = if (keysWithDefn.nonEmpty) {
      val encParent = TermEncoding.term2LP(Clause.asTerm(parent.cl), Map.empty)
      val name = Name("defExpStep")
      val assumption = Name("h")
      val rewrites: Seq[LpProofScript] = keysWithDefn.map { key =>
        Rewrite(None, LpTerm.Const[Level.Meta](SymRef.LP(nameDefn(key, sig))))
      }
      val unfold = Repeat(rewrites.reduceRight((first, second) => OrElse(first, second)))
      val body = Seq(unfold, Assume(Seq(assumption)), Refine(LpTerm.Obj(proofName(assumption))))
      (Seq(implication(name, encParent, encExpanded, body)),
        lpTermBuilder.app(proofName(name), Seq(parentProof)))
    } else (Seq.empty[LpProofScript], parentProof)

    val (simplificationSteps, resultProof) = if (encExpanded != encChild) {
      val name = Name("SimpApp")
      val arithmetic = simplificationNeedsArithmeticTactic(Seq(reducedTerm), child.cl.lits)
      (Seq(implication(name, encExpanded, encChild, Seq(simplificationTactic(arithmetic)))),
        lpTermBuilder.app(proofName(name), Seq(expandedProof)))
    } else (Seq.empty[LpProofScript], expandedProof)

    Encoded(expansionSteps ++ simplificationSteps :+ Refine(LpTerm.Obj(resultProof)))
  }

  private def implication(name: Name,
                          before: LpTerm[Level.Obj],
                          after: LpTerm[Level.Obj],
                          body: Seq[LpProofScript]): Have =
    Have(name, LpType.Prf(LogicConst.Imp(before, after)), body.map(Left(_)))
}
