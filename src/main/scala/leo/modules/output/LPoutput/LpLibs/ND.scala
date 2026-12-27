package leo.modules.output.LPoutput.LpLibs

import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.output.LPoutput.NewLpDatastructures.Level
import leo.modules.output.LPoutput.NewLpDatastructures.lpEncSig._
object ND {

  //todo: do naming uniformly

  object Names {

    // ** Names as Strings
    // Standard Library Axioms
    val witnessStr = "el"
    val emStr = "em"

    // proven standard library theorems
    val eqSymStr = "=_sym"

    val allAscii = Seq(witnessStr, emStr, eqSymStr)

    // ND rules
    val lpLorelimS: SymRef  = SymRef.LP(QName.local("∨ₑ"))
    val lpLorIntro1S: SymRef  = SymRef.LP(QName.local("∨ᵢ₁"))
    private[ND] val lpLorIntro2S: SymRef = SymRef.LP(QName.local("∨ᵢ₂"))
    private[ND] val lpLorIntroMultiS: SymRef = SymRef.LP(QName.local("∨ᵢₙ"))
    private[ND] val lpLorElimMultiS: SymRef = SymRef.LP(QName.local("∨ₑₙ"))
    val lpTopIntro: SymRef  = SymRef.LP(QName.local("⊤ᵢ"))
    // ...


    // axioms
    // excluded middle
    val lpEmS: SymRef  = SymRef.LP(QName.local(emStr))
    // double negation elimination
    val lpDneS: SymRef  = SymRef.LP(QName.local("¬¬ₑ"))
    // non-emptiness of sets
    private[ND] val lpWitnessConS: SymRef = SymRef.LP(QName.local(witnessStr))

    // symmetry of equality
    private[ND] val eqSymS: SymRef = SymRef.LP(QName.local(eqSymStr))
    private[ND] val notExistsS: SymRef = SymRef.LP(QName.local("¬∃"))

  }

  object Terms {
    import Names._

    def lpDne[L <: Level]: LpTerm.Const[L] =
      LpTerm.Const[L](lpDneS)
    def lpWitnessCon[L <: Level]: LpTerm.Const[L] =
      LpTerm.Const[L](lpWitnessConS)
    def eqSym[L <: Level]: LpTerm.Const[L] =
      LpTerm.Const[L](eqSymS)

    def notExists[L <: Level]: LpTerm.Const[L] =
      LpTerm.Const[L](notExistsS)

    def topIntro[L <: Level]: LpTerm.Const[L] =
      LpTerm.Const[L](lpTopIntro)

    // ...
  }

  object Inst {
    import  Terms._


    /** Typed applications of the existing disjunction lemmas. The three blocks
      * in introduceDisjunction are the prefix, the proved block, and the suffix;
      * their order agrees with the list-based clause representation.
      */
    def excludedMiddle(proposition: LpTerm[Level.Obj]): LpTerm[Level.Obj] =
      lpTermBuilder.app(LpTerm.Const[Level.Obj](Names.lpEmS), Seq(proposition))

    def eliminateDisjunction(proof: LpTerm[Level.Obj],
                              leftBranch: LpTerm[Level.Obj],
                              rightBranch: LpTerm[Level.Obj]): LpTerm[Level.Obj] =
      lpTermBuilder.app(LpTerm.Const[Level.Obj](Names.lpLorelimS), Seq(proof, leftBranch, rightBranch))

    def introduceDisjunction(prefix: Seq[LpTerm[Level.Obj]],
                              proved: Seq[LpTerm[Level.Obj]],
                              suffix: Seq[LpTerm[Level.Obj]],
                              proof: LpTerm[Level.Obj]): LpTerm[Level.Obj] =
      lpTermBuilder.app(LpTerm.Const[Level.Obj](Names.lpLorIntroMultiS),
        Seq(LpTerm.LpList(prefix), LpTerm.LpList(proved), LpTerm.LpList(suffix), proof))

    def introduceRightDisjunct(proof: LpTerm[Level.Obj]): LpTerm[Level.Obj] =
      lpTermBuilder.app(LpTerm.Const[Level.Obj](Names.lpLorIntro2S), Seq(proof))

    def eliminateClauseLiteral(index: Int,
                                clause: Seq[LpTerm[Level.Obj]],
                                proof: LpTerm[Level.Obj],
                                literalBranch: LpTerm[Level.Obj],
                                remainingBranch: LpTerm[Level.Obj]): LpTerm[Level.Obj] =
      lpTermBuilder.app(LpTerm.Const[Level.Obj](Names.lpLorElimMultiS),
        Seq(LpTerm.LpInt[Level.Obj](index), LpTerm.LpList(clause), proof, literalBranch, remainingBranch))

    /*
    def lpWitness(ty : OlType): LpTerm[Level.Obj] = {
      LpTerm.App[Level.Meta](lpWitnessCon,Seq(Arg.ExplicitTypeArg(ty)))
    }

     */
  }

}

