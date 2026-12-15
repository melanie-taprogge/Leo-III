package leo.modules.output.LPoutput.NewLpDatastructures

import leo.Out
import leo.datastructures.Signature.Key
import leo.datastructures.{Clause, Literal, RawClause, RawEqLiteral, RawLiteral, RawNonEqLiteral, Term, Type}
import leo.datastructures.Type._
import leo.datastructures.Term._
import leo.modules.HOLSignature._
import leo.modules.output.LPoutput.EncodeResult.NotEncodable
import leo.modules.output.LPoutput.LpLibs.ND.Terms.lpWitnessCon
import leo.modules.output.LPoutput.OldLpDatastructures.Encodings.collectLambdasLP
import leo.modules.output._
import leo.modules.output.ToTHF.collectForallTys
import leo.modules.output.LPoutput.NewLpDatastructures.LpTerm._
import leo.modules.output.LPoutput.NewLpDatastructures.LpType.{El, LpSet}
import leo.modules.output.LPoutput.NewLpDatastructures.OlMonoType.{Base, Fun, TyApp, TyVar}
import leo.modules.output.LPoutput.NewLpDatastructures.OlPolyType.{LiftedMono, TyQuant}
import leo.modules.output.LPoutput.{nameDefn, nameSkDef}


//////////////////////////////////////////
// Utility for translating Leo-III
// datastrucutres to the Lambdapi encoding
//////////////////////////////////////////

/** Type-variable counterpart of the term-variable map used during translation.
  * Declarations preserve unspecified parameters. Replay instead supplies the
  * available clause scopes and translates any missing free parameter as ι.
  * Explicit type quantifiers are handled separately by TermEncoding's binder
  * stack, before this context is consulted.
  */
final case class TypeVariableContext(instances: Map[Int, OlMonoType], replaceUnknown: Boolean) {
  def resolve(scope: Int): OlMonoType = instances.getOrElse(scope,
    if (replaceUnknown) HolBaseTypes.I else OlMonoType.TyVar(TypeEncoding.tyVar2LP(scope)))

  /** Only retained variables need binders. A concrete instance is already a
    * type expression, not another parameter of the translated replay clause.
    */
  def binders(scopes: Seq[Int]): Seq[OlMonoType.TyVar] =
    scopes.map(resolve).collect { case variable: OlMonoType.TyVar => variable }.distinct
}

object TypeVariableContext {
  val unrestricted: TypeVariableContext = TypeVariableContext(Map.empty, replaceUnknown = false)

  def forClause(clause: Clause): TypeVariableContext =
    TypeVariableContext(clause.typeVars.map(scope =>
      scope -> OlMonoType.TyVar(TypeEncoding.tyVar2LP(scope))).toMap, replaceUnknown = true)
}

object TypeEncoding {

  // ** Encoding of types

  //todo: does it really make sense to already assign a name here or should we just keep numbers?
  /** Assign name to bound type variables */
  @inline private def nameTyVar(scope: Int) = Name(s"T${intToName(scope - 1)}")

  /** Assign name to bound type variables */
  @inline def tyVar2LP(tv: Int): Name = nameTyVar(tv)

  def polyType2LP(ty: Type): OlPolyType = polyType2LP(ty, Set.empty)

  def polyType2LP(ty: Type, occupiedTypeNames: Set[String]): OlPolyType = ty match {
    case PolyType(_) =>
      val (tyAbsCount, bodyTy) = collectForallTys(0, ty)
      val namesByIndex = (1 to tyAbsCount).map(tyVar2LP)
      val binders = namesByIndex.map { name =>
        TyVar(Name(LpSig.freshIfNeeded(name.value, occupiedTypeNames)))
      }
      // Leo's index 1 is innermost, while the scheme prefix is outermost first.
      val renaming = namesByIndex.zip(binders.reverse).toMap
      TyQuant(binders, Substitution.substMonoType(type2LP(bodyTy), renaming))
    case _ => LiftedMono(type2LP(ty))
  }

  /** Translate (Object-logical HOL) types to the Lambdapi Encoding */
  def type2LP(ty: Type): OlMonoType = type2LP(ty, TypeVariableContext.unrestricted)

  def type2LP(ty: Type, typeVars: TypeVariableContext): OlMonoType =
    type2LP(ty, typeVars.resolve _)

  private[NewLpDatastructures] def type2LP(ty: Type, resolveTypeIndex: Int => OlMonoType): OlMonoType = {
    ty match {
      case BaseType(id) =>
        Base(SymRef.Leo(id))
      case ComposedType(id, args) =>
        val encHd = SymRef.Leo(id)
        val encArgs = args.map(type2LP(_, resolveTypeIndex))
        TyApp(encHd,encArgs)
      case BoundType(scope) =>
        resolveTypeIndex(scope)
      case tl -> tr =>
        val encodeTl = type2LP(tl, resolveTypeIndex)
        val encodeTr = type2LP(tr, resolveTypeIndex)
        Fun(Seq(encodeTl, encodeTr))
      case ProductType(tys) =>
        throw new Error(s"ProductType not yet encoded, unable to do ${ty.pretty}")
      //todo
      case PolyType(_) =>
//        TyQuant
        throw new Error(s"Error in LP Encoding: Found quantified type outside of prefix position")
      //todo
    }
  }

  /**
    * Translate (Object-logical HOL) types with prenex-quantification to the Lambdapi Encoding
    *
    * @note This is currently only used for the sake of declaring polymorphic builtin math operators of the TPTP and will fail in the general case
    * */
  def polyType2Lp(ty: Type): LpType = {
    ty match {
      case PolyType(_) => val (tyAbsCount, bodyTy) = collectForallTys(0, ty)
        val variables = (1 to tyAbsCount).map(i => Var[Level.Meta](tyVar2LP(i), Some(LpType.LpSet)))
        val encBody = type2LP(bodyTy)
        LpType.Pi(variables, LpType.El(encBody))
      case _ => LpType.El(type2LP(ty))
    }
  }

  /** Helper for Decomp steps:
    * safe encoder of types that does not throw on poly types but just regurns a Not encodable mesage
    */
  def safeEncTy(ty: Type, typeVars: TypeVariableContext = TypeVariableContext.unrestricted): Either[NotEncodable, OlMonoType] = {
    ty match {
      case ProductType(_) =>
        Left(NotEncodable("Error: trying to encode ProductType"))
      case PolyType(_) =>
        Left(NotEncodable("Error: trying to encode quantified Type"))
      case _ => Right(type2LP(ty, typeVars))
    }
  }

  def safeEncTypes(tys: Seq[Type], typeVars: TypeVariableContext = TypeVariableContext.unrestricted): Either[NotEncodable, Vector[OlMonoType]] = {
    tys.foldLeft[Either[NotEncodable, Vector[OlMonoType]]](Right(Vector.empty)) {
      case (Left(err), _) => Left(err)
      // else, continue
      case (Right(acc), nextTy) =>
        safeEncTy(nextTy, typeVars) match {
          case Left(error) => Left(error)
          case Right(encTy) => Right(acc :+ encTy)
        }
    }
  }
}

object TermEncoding {
  import TypeEncoding.{type2LP, tyVar2LP}

  /** Check the eta side condition for one encoded binder. */
  private def occursFree(term: LpTerm[Level.Obj], name: Name): Boolean = term match {
    case LpTerm.Var(variable, _) => variable == name
    case LpTerm.Lam((binder, _), body) => binder != name && occursFree(body, name)
    case LpTerm.App(head, args) =>
      occursFree(head, name) || args.exists {
        case Arg.Explicit(argument) => occursFree(argument, name)
        case Arg.Implicit(argument) => occursFree(argument, name)
        case _ => false
      }
    case LpTerm.LpList(elements) => elements.exists(occursFree(_, name))
    case _ => false
  }

  /** Contract the lambda being constructed. */
  private def contractEta(abstraction: LpTerm.Lam[Level.Obj]): LpTerm[Level.Obj] = {
    val LpTerm.Lam((name, _), body) = abstraction
    body match {
      case LpTerm.App(head, args) if args.nonEmpty =>
        args.last match {
          case Arg.Explicit(LpTerm.Var(`name`, _))
            if !occursFree(head, name) && !args.dropRight(1).exists {
              case Arg.Explicit(argument) => occursFree(argument, name)
              case Arg.Implicit(argument) => occursFree(argument, name)
              case _ => false
            } =>
            if (args.length == 1) head else LpTerm.App(head, args.dropRight(1))
          case _ => abstraction
        }
      case _ => abstraction
    }
  }

  /** After fresh beta reduction, normalize the resulting term.*/
  private def normalizeAfterBeta(term: LpTerm[Level.Obj], preserveLambda: Boolean = false): LpTerm[Level.Obj] = term match {
    case LpTerm.Lam(binder, body) =>
      val abstraction = LpTerm.Lam[Level.Obj](binder, normalizeAfterBeta(body))
      if (preserveLambda) abstraction else contractEta(abstraction)

    // The encoder retains a lambda supplied explicitly to a quantifier.
    case LpTerm.App(head, Seq(Arg.Explicit(argument)))
      if head == LogicConst.cAll || head == LogicConst.cEx || head == LogicConst.cCh ||
        head == LogicConst.cTypeForall =>
      LpTerm.App(head, Seq(Arg.Explicit(normalizeAfterBeta(argument, preserveLambda = true))))

    case LpTerm.App(head, Seq(typeArgument @ Arg.ExplicitTypeArg(_), Arg.Explicit(argument)))
      if head == LogicConst.cAll || head == LogicConst.cEx || head == LogicConst.cCh =>
      LpTerm.App(head, Seq(typeArgument, Arg.Explicit(normalizeAfterBeta(argument, preserveLambda = true))))

    case LpTerm.App(head, args) =>
      val reducedHead = normalizeAfterBeta(head)
      val reducedArgs = args.map {
        case Arg.Explicit(argument) => Arg.Explicit(normalizeAfterBeta(argument))
        case Arg.Implicit(argument) => Arg.Implicit(normalizeAfterBeta(argument))
        case typeArgument => typeArgument
      }
      betaApplyIfPossible(reducedHead, reducedArgs)

    case LpTerm.LpList(elements) => LpTerm.LpList(elements.map(normalizeAfterBeta(_)))
    case _ => term
  }

  /** Reduce one application after translating its function and arguments. */
  private def betaApplyIfPossible(function: LpTerm[Level.Obj], args: Seq[Arg[Level.Obj]]): LpTerm[Level.Obj] = {
    (function, args.headOption) match {
      case (LpTerm.Lam(_, _), Some(Arg.Explicit(_) | Arg.Implicit(_))) =>
        normalizeAfterBeta(lpTermBuilder.betaApply(function, args))
      case _ => LpTerm.App(function, args)
    }
  }

  // ** Encoding of terms

  /** Translate a sequence of variables to Lambdapi (assigns names and translated types) */
  @inline def vars2Lp(boundVars: Seq[(Int, Type)], bVars: Map[Int, String],
                       typeVars: TypeVariableContext = TypeVariableContext.unrestricted): Seq[Var[Level.Obj]] =
    boundVars.map(v => var2Lp(v._1, v._2, bVars, typeVars))

  //todo: already assign names here?

  /** Translate a single variable to Lambdapi (assigns names and translated types) */
  def var2Lp(scope: Int, typ: Type, bVars: Map[Int, String],
             typeVars: TypeVariableContext = TypeVariableContext.unrestricted): Var[Level.Obj] =
    var2Lp(scope, type2LP(typ, typeVars), bVars)

  private def var2Lp(scope: Int, encodedType: OlMonoType, bVars: Map[Int, String]): Var[Level.Obj] = {
    assert(bVars.contains(scope), s"Error in Lambdapi encoding: Trying to encode var of scope $scope that is not in bVars Map ($bVars)")
    Var(Name(bVars(scope)), Some(El(encodedType)))
  }

  private def encodeArgs(args: Seq[Either[Term, Type]], encodeTerm: Term => LpTerm[Level.Obj],
                         encodeType: Type => OlMonoType): List[Arg[Level.Obj]] =
    args.iterator.map[Arg[Level.Obj]] {
      case Left(termArg) => Arg.Explicit(encodeTerm(termArg))
      case Right(tyArg) => Arg.ExplicitTypeArg(encodeType(tyArg))
    }.toList

  /** Translate a sequence of arguments to Lambdapi and mark them as explicit. */
  @inline def args2LP(args: Seq[Either[Term, Type]], bVars: Map[Int, String], supressReduction: Boolean = false,
                     replaceUnknownVars: Boolean = false,
                     typeVars: TypeVariableContext = TypeVariableContext.unrestricted): List[Arg[Level.Obj]] =
    encodeArgs(args, term2LP(_, bVars, supressReduction, replaceUnknownVars, typeVars), type2LP(_, typeVars))

  //todo: handle replacing unknown Vars differently... -> have a step that both does that and adjusts the numbers of the remaining variables -> check how this is done in Leo
  @inline def bVarGen(bVars: Map[Int, String], ty: Type, replaceUnknownVars: Boolean)={
    val candidate = if (replaceUnknownVars && bVars.nonEmpty) intToName(bVars.keysIterator.max) else intToName(bVars.size)
    // Filtered clause maps retain their original names, so their size or largest
    // index no longer guarantees that the preferred binder name is unoccupied.
    (LpSig.freshIfNeeded(candidate, bVars.valuesIterator.toSet), ty)
  }

  /**
    * Translate (Object-logical HOL) terms to the Lambdapi Encoding
    *
    * @param t                 term to be translated
    * @param bVars             mapping of variable ids to assigned names
    * @param suppressReduction Boolean indicating weather reduction (for isntance of eta expanded terms) should be suppressed
    * @return The encoded Object-level term
    * */
  def term2LP(t: Term, bVars: Map[Int, String], suppressReduction: Boolean = false, replaceUnknownVars: Boolean = false,
              typeVars: TypeVariableContext = TypeVariableContext.unrestricted): LpTerm[Level.Obj] =
    encodeScopedTerm(t, bVars, suppressReduction, replaceUnknownVars, Nil, typeVars)

  private[NewLpDatastructures] def encodeScopedTerm(t: Term, bVars: Map[Int, String], suppressReduction: Boolean,
                                                    replaceUnknownVars: Boolean, typeBinders: List[Name],
                                                    typeVars: TypeVariableContext = TypeVariableContext.unrestricted): LpTerm[Level.Obj] = {
    // Explicit type binders are innermost first, followed by implicit clause type variables.
    def resolveTypeIndex(index: Int): OlMonoType =
      typeBinders.lift(index - 1).map(TyVar).getOrElse(typeVars.resolve(index - typeBinders.size))

    def encodeType(ty: Type): OlMonoType = type2LP(ty, resolveTypeIndex _)

    def encodeTerm(term: Term, termVars: Map[Int, String] = bVars): LpTerm[Level.Obj] =
      encodeScopedTerm(term, termVars, suppressReduction, replaceUnknownVars, typeBinders, typeVars)

    t match {
      // Constant symbols
      case Symbol(id) =>
        Const(SymRef.Leo(id))

      // Numbers
      case Integer(n) =>
        val encodedInt = TptpInt[Level.Obj](n)
        encodedInt
      case Rational(n, m) =>
        val encodedRat = TptpRational[Level.Obj](n, m)
        encodedRat
      case Real(n, m, l) =>
        val encodedReal = TptpReal[Level.Obj](n, m, l)
        encodedReal

      case Bound(ty, scope) if (replaceUnknownVars && !bVars.contains(scope)) =>
        val encType = encodeType(ty)
        LpTerm.App[Level.Obj](lpWitnessCon, Seq(Arg.ExplicitTypeArg(encType))) //todo: constructor for witness

      // todo: Variables using DB indices
      case Bound(_, scope) =>
        var2Lp(scope, encodeType(t.ty), bVars)

      // Preserve explicit quantifier abstractions; apply bare predicates directly.
      case Forall(_) =>
        t match {
          case Forall(bVarTy :::> body) =>
            val newBVar = bVarGen(bVars,bVarTy,replaceUnknownVars)//(intToName(bVars.size), bVarTy)
            val encBody = encodeTerm(body, fusebVarListwithMap(Seq(newBVar), bVars))
            val quantifiedVar = {
              val encType = encodeType(bVarTy)
              (Name(newBVar._1), El(encType))
            }
            LogicConst.Forall(quantifiedVar, encBody)
          case Forall(argument) =>
            LogicConst.Forall(encodeType(argument.ty._funDomainType),
              encodeTerm(argument))
        }
      case Exists(_) =>
        t match {
          case Exists(bVarTy :::> body) =>
            val newBVar = bVarGen(bVars,bVarTy,replaceUnknownVars)//(intToName(bVars.size), bVarTy) //makeBVarList(Seq(bVarTys), bVars.size)
            val encBody = encodeTerm(body, fusebVarListwithMap(Seq(newBVar), bVars))
            val quantifiedVar = {
              val encType = encodeType(bVarTy)
              (Name(newBVar._1), El(encType))
            }
            LogicConst.Exists(quantifiedVar, encBody)
          case Exists(argument) =>
            LogicConst.Exists(encodeType(argument.ty._funDomainType),
              encodeTerm(argument))
        }
      case Choice(_) | Epsilon(_) =>
        val selector: HOLUnaryConnective = if (Epsilon.unapply(t).isDefined) Epsilon else Choice
        t match {
          case selector(bVarTy :::> body)  =>
            val newBVar = bVarGen(bVars,bVarTy,replaceUnknownVars)//(intToName(bVars.size), bVarTy) //makeBVarList(Seq(bVarTys), bVars.size)
            val encBody = encodeTerm(body, fusebVarListwithMap(Seq(newBVar), bVars))
            val quantifiedVar = {
              val encType = encodeType(bVarTy)
              (Name(newBVar._1), El(encType))
            }
            LogicConst.Choice(quantifiedVar, encBody)
          case selector(argument) =>
            LogicConst.Choice(encodeType(argument.ty._funDomainType),
              encodeTerm(argument))
        }

      case TyForall(TypeLambda(body)) =>
        val occupiedNames = bVars.valuesIterator.toSet ++ typeBinders.map(_.value)
        val name = Name(LpSig.freshIfNeeded(s"T${typeBinders.size}", occupiedNames))
        val encodedBody = encodeScopedTerm(body, bVars, suppressReduction, replaceUnknownVars, name :: typeBinders, typeVars)
        LogicConst.TypeForall(name, encodedBody)

      // special cases abstracted away in LP translation
      // todo: maybe handle in additional step explicitly? (i.e. add definitions and expand them)
      case tr <= tl =>
        val encodedTl = encodeTerm(tl)
        val encodedTr = encodeTerm(tr)
        LogicConst.Imp(encodedTl, encodedTr)
      case tl <=> tr =>
        val encodedTl = encodeTerm(tl)
        val encodedTr = encodeTerm(tr)
        LogicConst.And(LogicConst.Imp(encodedTl, encodedTr),LogicConst.Imp(encodedTr, encodedTl))
      case tl ~& tr =>
        val encodedTl = encodeTerm(tl)
        val encodedTr = encodeTerm(tr)
        LogicConst.Or(LogicConst.Not(encodedTl), LogicConst.Not(encodedTr))
      case tl ~||| tr =>
        val encodedTlL = encodeTerm(tl)
        val encodedTrR = encodeTerm(tr)
        LogicConst.Not(LogicConst.Or(encodedTlL, encodedTrR))
      case tl <~> tr =>
        val encodedTl = encodeTerm(tl)
        val encodedTr = encodeTerm(tr)
        LogicConst.Not(LogicConst.And(
          LogicConst.Imp(encodedTl, encodedTr),
          LogicConst.Imp(encodedTr, encodedTl)
        ))

      // term abstraction in terms
      case ty :::> body =>
        val newBVar = bVarGen(bVars, ty, replaceUnknownVars)
        val encBody = encodeTerm(body, fusebVarListwithMap(Seq(newBVar), bVars))
        val encType = encodeType(newBVar._2)
        val abstraction = Lam((Name(newBVar._1), Some(El(encType))), encBody)
        if (suppressReduction) abstraction else contractEta(abstraction)

      case TypeLambda(_) =>
        throw new Exception("Error in Lambdapi encoding: Unencoded Type Lambda")

      case f ∙ args =>
        val translatedF = encodeTerm(f)
        val arguments = encodeArgs(args, encodeTerm(_), encodeType)
        if (suppressReduction) App(translatedF, arguments)
        else betaApplyIfPossible(translatedF, arguments)

      // Others should be invalid
      case _ => throw new IllegalArgumentException("Unexpected term format during conversion to LP")
    }
  }
}

  // ** Translation of clauses

object ClauseEncoding {
  import TypeEncoding.type2LP
  import TypeEncoding.tyVar2LP
  import TermEncoding.term2LP

  /**
    * Translate clause-variables to Lambdapi
    *
    * @param fvs Sequence of free variables of the original clause
    * @return - Sequence of encoded variables
    *         - a mapping of the variable-ids to their associated names
    * */
  final def clauseVars2LP(fvs: Seq[(Int, Type)]): (Seq[Var[Level.Obj]], Map[Int, String]) = {
    val fvCount = fvs.size
    var boundVars: Seq[Var[Level.Obj]] = Seq.empty
    var resultBindingMap: Map[Int, String] = Map()

    var curImplicitlyQuantified = fvs
    var i = 0
    while (i < fvCount) {
      val (scope, ty) = curImplicitlyQuantified.head
      val name = intToName(fvCount - i - 1)
      val encType = type2LP(ty)
      boundVars = boundVars :+ Var(Name(name), Some(El(encType)))
      resultBindingMap = resultBindingMap + (scope -> name)

      curImplicitlyQuantified = curImplicitlyQuantified.tail
      i = i + 1
    }
    (boundVars, resultBindingMap)
  }

  /**
    * Translate Leo-III literals to the Lambdapi Encoding.
    * Equational literals are encoded as object-level equation and negative polarity
    * of a literla is enocded asobject-level negation.
    *
    * @param lit   original literal
    * @param bVarMap mapping of variable ids to assigned names
    * @return The encoded clause as a lambdapi clause object (lpClauseInst)
    * @note Built-in equality and the meta-equality of equational literals are not
    *       differentiated in the encoding
    * */
  def lit2Lp(lit: Literal, bVarMap: Map[Int, String], surpressReduction: Boolean = false, replaceUnknownVars: Boolean = false,
             typeVars: TypeVariableContext = TypeVariableContext.unrestricted): lpLiteralInst = {
    if (lit.equational) {
      val (left, right) = (lit.left, lit.right)
      val lefEnc = term2LP(left, bVarMap, surpressReduction, replaceUnknownVars, typeVars)
      val rigEnc = term2LP(right, bVarMap, surpressReduction, replaceUnknownVars, typeVars)
      val encTyTl = type2LP(left.ty, typeVars)
      val eqTerm = LogicConst.Eq(encTyTl, lefEnc, rigEnc)
      if (lit.polarity) {
        lpLiteralInst(eqTerm,true,true)
      } else {
        lpLiteralInst(LogicConst.Not(eqTerm),false,true)
      }
    } else {
      val termEnc = term2LP(lit.left, bVarMap, surpressReduction, replaceUnknownVars, typeVars)
      if (lit.polarity) {
        lpLiteralInst(termEnc,true,false)
      } else {
        lpLiteralInst(LogicConst.Not(termEnc),false,false)
      }
    }
  } // todo: potentially pattern match to also make literals negative that leo thinks are positive but have a leading negation?

  /** Encode a sequence of Leo-III literals to Lambdapi */
  @inline def lits2Lp(lits: Seq[Literal], bVarMap: Map[Int, String], replaceUnknownVars: Boolean = false,
                      suppressReduction: Boolean = false,
                      typeVars: TypeVariableContext = TypeVariableContext.unrestricted): Seq[lpLiteralInst] = {
    lits.map(lit => lit2Lp(lit, bVarMap, surpressReduction = suppressReduction,
      replaceUnknownVars = replaceUnknownVars, typeVars = typeVars))
  }

  /**
    * Translate Leo-III clauses to the Lambdapi Encoding
    *
    * @param cl original clause
    * @return The encoded clause as a lambdapi clause object (lpClauseInst)
    * */
  final def clause2LP(cl: Clause): lpClauseInst = {
    val (_, bVarMap) = clauseVars2LP(cl.implicitlyBound)
    clause2LP(cl, bVarMap)
  }

  /** Translate a clause using a term-variable map shared with related clauses. */
  final def clause2LP(cl: Clause, bVarMap: Map[Int, String],
                      suppressReduction: Boolean = false,
                      typeVars: TypeVariableContext = TypeVariableContext.unrestricted): lpClauseInst = {
    val typeBinders = typeVars.binders(cl.typeVars.reverse).map(Right(_))
    val termBinders = TermEncoding.vars2Lp(cl.implicitlyBound, bVarMap, typeVars).map(Left(_))
    val literals = lits2Lp(cl.lits, bVarMap, suppressReduction = suppressReduction, typeVars = typeVars)
    lpClauseInst(literals, typeBinders ++ termBinders)
  }

}

/** Translation of raw clauses that must retain pre-normalization literal shape. */
object RawClauseEncoding {
  import TypeEncoding.{type2LP, tyVar2LP}
  import TermEncoding.{term2LP, vars2Lp}

  def lit2Lp(lit: RawLiteral, bVarMap: Map[Int, String], suppressReduction: Boolean = false,
             typeVars: TypeVariableContext = TypeVariableContext.unrestricted): lpLiteralInst = lit match {
    case RawEqLiteral(left, right, polarity) =>
      lpLiteralInst.equality(
        type2LP(left.ty, typeVars),
        term2LP(left, bVarMap, suppressReduction, typeVars = typeVars),
        term2LP(right, bVarMap, suppressReduction, typeVars = typeVars),
        polarity
      )
    case RawNonEqLiteral(term, polarity) =>
      val encodedTerm = term2LP(term, bVarMap, suppressReduction, typeVars = typeVars)
      lpLiteralInst(
        if (polarity) encodedTerm else LogicConst.Not(encodedTerm),
        polarity,
        eq = false
      )
  }

  def clause2Lp(clause: RawClause, bVarMap: Map[Int, String], suppressReduction: Boolean = false,
                 typeVars: TypeVariableContext = TypeVariableContext.unrestricted): lpClauseInst = {
    val encodedLits = clause.lits.map(lit2Lp(_, bVarMap, suppressReduction, typeVars))
    val typeBinders = typeVars.binders(clause.typeVars.reverse).map(Right(_))
    val termBinders = vars2Lp(clause.implicitlyBound, bVarMap, typeVars).map(Left(_))
    lpClauseInst(encodedLits, typeBinders ++ termBinders)
  }
}

// ** Encode definitions
object DefEncoding {
  import TermEncoding.encodeScopedTerm
  import TypeEncoding.{type2LP, tyVar2LP}

  @annotation.tailrec
  private def peelTypeLambdas(term: Term, count: Int = 0): (Int, Term) = term match {
    case TypeLambda(body) => peelTypeLambdas(body, count + 1)
    case _ => (count, term)
  }

  /** Type parameters and the body after removing their leading abstractions. */
  private def prepareDefinition(key: Key, sig: LpSig): (Seq[Name], Term) = {
    val symbol = sig.orig(key)
    val (typeArity, _) = collectForallTys(0, symbol._ty)
    val (typeLambdaCount, instantiatedDefinition) = peelTypeLambdas(symbol._defn)
    require(typeLambdaCount == typeArity,
      s"Definition of ${symbol.name} has $typeLambdaCount type abstractions, expected $typeArity")

    lazy val occupiedNames = sig.termNames.valuesIterator.map(_.local.value).toSet ++
      sig.typeNames.valuesIterator.map(_.local.value)
    val typeBinders = (1 to typeArity).map { index =>
      Name(LpSig.freshIfNeeded(tyVar2LP(index).value, occupiedNames))
    }
    (typeBinders, instantiatedDefinition)
  }

  /** Ordinary definitions are computational; the original body retains references to dependencies. */
  def encTransparentDfn(key: Key, sig: LpSig): Stmt.Definition = {
    val (typeBinders, body) = prepareDefinition(key, sig)
    val typeScope = typeBinders.reverse.toList
    val result = El(type2LP(body.ty, index => TyVar(typeScope(index - 1))))
    val encodedBody = encodeScopedTerm(body, Map.empty,
      suppressReduction = false, replaceUnknownVars = false, typeBinders = typeScope)
    Stmt.Definition(sig.termNames(key).local, typeBinders.map(name => (name, LpSet)), Some(result),
      Stmt.DefBody.LpTermBody(Obj(encodedBody)))
  }

  /** Encode the existing pointwise equality for GDV and Skolem definitions. */
  def encDfn(key: Key, sig: LpSig, isSk: Boolean): Stmt.Declaration = {
    val (typeBinders, instantiatedDefinition) = prepareDefinition(key, sig)
    val (termBinderTypes, body) =
      if (isSk) collectLambdasLP(instantiatedDefinition) else (Seq.empty, instantiatedDefinition)
    val termVars = makeBVarList(termBinderTypes, 0)
    // Declaration parameters run outermost first, but de Bruijn index 1 is innermost.
    val typeScope = typeBinders.reverse.toList
    def encodeType(ty: Type): OlMonoType = type2LP(ty, index => TyVar(typeScope(index - 1)))

    val typeParameters = typeBinders.map(name => (name, LpSet))
    val termParameters = termVars.map { case (name, ty) => (Name(name), El(encodeType(ty))) }
    val typeArguments = typeBinders.map(name => Arg.ExplicitTypeArg[Level.Obj](TyVar(name)))
    val termArguments = termParameters.map { case (name, ty) =>
      Arg.Explicit[Level.Obj](Var(name, Some(ty)))
    }

    val head = Const[Level.Obj](SymRef.Leo(key))
    val arguments = typeArguments ++ termArguments
    val lhs = if (arguments.isEmpty) head else App(head, arguments)
    val rhs = encodeScopedTerm(body, fusebVarListwithMap(termVars, Map.empty),
      suppressReduction = false, replaceUnknownVars = false, typeBinders = typeScope)
    val equality = LogicConst.Eq(encodeType(body.ty), lhs, rhs)
    val name = if (isSk) nameSkDef(key, sig.orig) else nameDefn(key, sig)
    Stmt.Declaration(name.local, typeParameters ++ termParameters, Lifting.ProofTerm(equality))
  }
}
