package leo.modules.output.LPoutput.OldLpDatastructures

import leo.modules.output.LPoutput.OldLpDatastructures.lpDatastructures._

object LPSignature {

  case object lpEm extends lpNameRef{
    override def name: lpConstantTerm = lpConstantTerm("em")
  }

  case object lpLorelim extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("∨ₑ")
  }

  case object lpLorIntro1 extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("∨ᵢ₁")

    
  }

  case object lpLorIntro2 extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("∨ᵢ₂")

    
  }
  case object lpLorIntroMulti extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("∨ᵢₙ")

    def instanciate(c0: Seq[lpOlTerm], c1: Seq[lpOlTerm], c2: Seq[lpOlTerm]): lpFunctionApp = lpFunctionApp(name, Seq(lpList(c0), lpList(c1), lpList(c2)))

  }

  case object lpLorElimMulti extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("∨ₑₙ")

    def instanciate(n : Int, c: Seq[lpOlTerm], r: Option[lpOlTerm]): lpFunctionApp = {
      val impArgs : Seq[lpOlTerm] = if (r.isDefined) Seq(r.get) else Seq()
      lpFunctionApp(name, Seq(lpNum(n), lpList(c)),impArgs)
    }

    
  }


  case object eqImp extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("=⇒")
  }

  case object lpDne extends lpNameRef {
    // symbol dne x : π(¬ ¬ x) → π x
    // todo: add proof encoding
    override def name: lpConstantTerm = lpConstantTerm("¬¬ₑ")
  }

  case object lpPropExt extends lpNameRef {
    override def name: lpConstantTerm = lpConstantTerm("propExt")
  }
  
}
