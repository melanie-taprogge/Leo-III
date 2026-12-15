package leo.modules.output.LPoutput

import leo.LeoTestSuite
import leo.datastructures._
import leo.modules.HOLSignature._
import leo.modules.input.Input
import leo.modules.output.LPoutput.NewLpDatastructures._

class TypeVariableContextTest extends LeoTestSuite {
  private val alpha = Type.mkVarType(1)
  private val beta = Type.mkVarType(2)
  private val tb = OlMonoType.TyVar(Name("TB"))
  private val context = TypeVariableContext(Map(2 -> tb), replaceUnknown = true)

  test("replay resolves missing types recursively while declarations remain general") {
    implicit val sig: Signature = getFreshSignature
    Input.readAnnotated("thf(box_type,type,(box: $tType > $tType)).")
    val box = Type.mkType(sig("box").key, alpha)
    val ty = Type.mkFunType(box, beta)
    assert(TypeEncoding.type2LP(ty, context) == OlMonoType.Fun(Seq(
      OlMonoType.TyApp(SymRef.Leo(sig("box").key), Seq(HolBaseTypes.I)), tb)))
    assert(TypeEncoding.type2LP(alpha) == OlMonoType.TyVar(Name("TA")))
    // An inserted instance is already in the target context. Do not resolve its
    // printed scope again as though it belonged to the source substitution.
    val source = TypeVariableContext(Map(1 -> tb), replaceUnknown = true)
    assert(TypeEncoding.type2LP(alpha, source) == tb)
  }

  test("missing terms receive witnesses at their translated types") {
    val term = Term.mkBound(alpha, 1)
    val encoded = TermEncoding.term2LP(term, Map.empty, replaceUnknownVars = true, typeVars = context)
    val text = Renderer.renderTerm(LpTerm.Obj(encoded), RenderOptions(), LpSig.fromLeo(getFreshSignature))
    assert(text.contains("el ι"))
    assert(!text.contains("TA"))
    val lambda = Term.mkTermAbs(alpha, term)
    val translated = TermEncoding.term2LP(lambda, Map.empty, typeVars = context)
    val rendered = Renderer.renderTerm(LpTerm.Obj(translated), RenderOptions(), LpSig.fromLeo(getFreshSignature))
    assert(rendered.contains("τ ι"))
    assert(!rendered.contains("el"))
  }

  test("explicit type binders stay bound and shift the free clause scopes") {
    implicit val sig: Signature = getFreshSignature
    Input.readAnnotated("thf(tag_type,type,(tag: !> [X:$tType]: $o)).")
    def tag(ty: Type) = Term.mkTypeApp(Term.mkAtom(sig("tag").key), ty)
    // Index 1 is the local type binder; index 2 is free clause scope 1.
    val formula = TyForall(Term.mkTypeAbs(|||(tag(alpha), tag(beta))))
    val result = TermEncoding.term2LP(formula, Map.empty, typeVars = context)
    val text = Renderer.renderTerm(LpTerm.Obj(result), RenderOptions(), LpSig.fromLeo(sig))
    assert(text.contains("T0"))
    assert(text.contains("tag T0"))
    assert(text.contains("tag ι"))
    assert(!text.contains("TB"))
  }

  test("parent arguments and dependent witnesses use the same child type map") {
    implicit val sig: Signature = getFreshSignature
    val x = Term.mkBound(alpha, 1)
    val y = Term.mkBound(beta, 2)
    val parent = Clause(Seq(Literal(x, x, true), Literal(y, y, true)))
    val child = Clause(Literal(y, y, true))
    val proof = LpTerm.Const[Level.Obj](SymRef.LP(QName.local("parent")))
    val application = SubstitutionEncoding.instantiateClauseProof(parent, child, Map(1 -> "A", 2 -> "B"), proof)
    val text = Renderer.renderTerm(LpTerm.Obj(application), RenderOptions(), LpSig.fromLeo(sig))
    assert(text.contains("parent ι TB"))
    assert(text.contains("el ι"))
    assert(!text.contains("TA"))
  }

  test("raw clauses and rewrite patterns use the same translated annotations") {
    implicit val sig: Signature = getFreshSignature
    Input.readAnnotated("thf(c_type,type,(c: !> [X:$tType]: X)).")
    val c = Term.mkTypeApp(Term.mkAtom(sig("c").key), alpha)
    val lambda = Term.mkTermAbs(alpha, Term.mkBound(alpha, 1))
    val lhs = Term.mkTermApp(lambda, c)
    val clause = Clause(Literal(lhs, c, true))
    val raw = RawClauseEncoding.clause2Lp(RawClause(clause), Map.empty,
      suppressReduction = true, typeVars = context)
    assert(raw.metaVars.isEmpty)
    assert(raw.lits.head.equalitySideType.contains(HolBaseTypes.I))
    val position = ClausePosition(clause, 0, Literal.leftSide, Position(Vector(0)))
    val pattern = LpTacticUtil.PatternBuilder.prepareClausePositionPattern(position, context).toOption.get
    val concreteC = Term.mkTypeApp(Term.mkAtom(sig("c").key), i)
    val concreteLambda = Term.mkTermAbs(i, Term.mkBound(i, 1))
    val concreteClause = Clause(Literal(Term.mkTermApp(concreteLambda, concreteC), concreteC, true))
    val expected = LpTacticUtil.PatternBuilder.prepareClausePositionPattern(
      ClausePosition(concreteClause, 0, Literal.leftSide, Position(Vector(0)))).toOption.get
    val hole = LpProofScript.RewritePattern(LpTerm.Wildcard[Level.Obj]())
    assert(pattern.plug(hole) == expected.plug(hole))
  }
}
