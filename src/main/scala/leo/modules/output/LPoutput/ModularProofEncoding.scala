package leo.modules.output.LPoutput
import leo.Out
import leo.datastructures.Literal.asTerm
import leo.modules.output.LPoutput.OldLpDatastructures.Encodings._
import leo.datastructures.{Clause, ClauseProxy, Literal, Signature}
import leo.modules.HOLSignature._
import leo.modules.calculus.PolaritySwitch
import leo.modules.output.LPoutput.OldLpDatastructures.lpDatastructures._
import leo.modules.output.LPoutput.AccessoryRules._
import leo.modules.output.LPoutput.lpInferenceRuleEncoding._
import leo.modules.output.LPoutput.SimplificationEncoding._
import leo.modules.calculus.Simp.normalize

/** Modular encoding of proofs
  *
  * @author Melanie Taprogge
  */

object ModularProofEncoding {

  ////////////////////////////////////////////////////////////////
  ////////// Additional Leo-III Inferences
  ////////////////////////////////////////////////////////////////

  def encPolaritySwitch(child: ClauseProxy, parent: ClauseProxy, parentNameLpEnc: lpTerm, sig: Signature): (lpProofScript) = {

    val bVarMap = clauseVars2LP(child.cl.implicitlyBound, sig, Set.empty)._2
    // Match the type binder names and order used by ClauseEncoding for the declaration.
    val childTypeVars = child.cl.typeVars.reverse.map { scope =>
      val name = NewLpDatastructures.TypeEncoding.tyVar2LP(scope)
      scope -> lpConstantTerm(name.value)
    }
    val typeVarMap = childTypeVars.toMap

    var allSteps: Seq[lpProofScriptStep] = Seq.empty
    var allRewriteSteps: Seq[lpProofScriptStep] = Seq.empty

    // The modular proof script can consist of the following steps:
    // 1. Abstract over free variables
    // 2. Apply polarity switch to the literals of the parent if applicable
    //    a) Transform (¬ a) = (¬ b) ---> a = b
    //        i)  Define an equality term to rewrite (¬ a) = (¬ b) to a = b using the have tactic
    //        iI) Rewrite the literal
    //    b) Transform (¬ ¬ a) ---> a
    //        i)  Define an equality term to rewrite (¬ ¬ a) to a using the have tactic
    //        iI) Rewrite the literal
    // 3. Apply the variables we abstracted over to the parent clause and refine with it

    // 1. Introduce type variables before dependent term variables.
    val childTermVars = child.cl.implicitlyBound.map { case (scope, _) => lpConstantTerm(bVarMap(scope)) }
    val childBinders = childTypeVars.map(_._2) ++ childTermVars
    if (childBinders.nonEmpty) allSteps = allSteps :+ lpAssume(childBinders)

    // 2. Apply polarity switch to the literals of the parent if applicable
    var litCount = 0
    parent.cl.lits foreach { origLit =>
      if (origLit.equational){
        (origLit.left, origLit.right) match{
          case (Not(l),Not(r)) => // case a) Transform (¬ a) = (¬ b) ---> a = b

            val encLeft = term2LP(l,bVarMap,sig)._1
            val encRight = term2LP(r,bVarMap,sig)._1
            val transfLit = Literal.apply(l,r,origLit.polarity)

            // i)  Define an equality term to rewrite (¬ a) = (¬ b) to a = b using the have tactic
            val childEquality = lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype, encLeft, encRight)
            val parentEquality = lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype,
              lpOlUnaryConnectiveTerm(lpNot, encLeft), lpOlUnaryConnectiveTerm(lpNot, encRight))
            val equalityToProve = lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype, childEquality, parentEquality)
            val polaritySwitchStep = lpRefine(lpFunctionApp(lpStd_eq_sym.name,
              Seq(polaritySwitchEqLit.instanciate(encLeft, encRight))))
            val polaritySwitchName = s"PolaritySwitch_lit$litCount"
            val havePolaritySwitchStep = lpHave(polaritySwitchName,equalityToProve.prf,lpProofScript(Seq(polaritySwitchStep)))
            allSteps = allSteps :+ havePolaritySwitchStep

            // ii) Rewrite the Literal
            val posInClause = findLitInClause(transfLit,child.cl)
            val patternVar = lpOlUntypedVar(lpOlConstantTerm("x"))
            assert(posInClause.length == 1, "application to more than once literals not encoded yet, should already work though, remove Seq in position argument and test")
            val rewritePattern = generateClausePatternTerm(Seq(posInClause.head), child.cl.lits.length,
              patternVar = patternVar, polarity = origLit.polarity)
            val rewriteStep = lpRewrite(rewritePattern,lpConstantTerm(polaritySwitchName))
            allRewriteSteps = allRewriteSteps :+ rewriteStep

          case _ => // nothing happens in this case
        }

      }else if (!origLit.polarity)
        origLit.left match {
        case Not(l) => // case b) Transform (¬ ¬ a) ---> a

          val encLeft = term2LP(l, bVarMap, sig)._1
          val transfLit = Literal.apply(l, true)

          // i)  Define an equality term to rewrite (¬ ¬ a) to a using the have tactic
          val equalityToProve = lpOlTypedBinaryConnectiveTerm(lpEq, lpOtype, encLeft, lpOlUnaryConnectiveTerm(lpNot,lpOlUnaryConnectiveTerm(lpNot,encLeft)))
          val polaritySwitchStep = lpRefine(lpFunctionApp(lpStd_eq_sym.name,Seq(lpSimp_dne.instanciate(encLeft))))
          val polaritySwitchName = s"PolaritySwitch_lit$litCount"
          val havepolaritySwitchStep = lpHave(polaritySwitchName, equalityToProve.prf, lpProofScript(Seq(polaritySwitchStep)))
          allSteps = allSteps :+ havepolaritySwitchStep

          // ii) Rewrite the Literal
          val posInClause = findLitInClause(transfLit, child.cl)
          assert(posInClause.length == 1, "application to more than once literals not encoded yet,, should already work though, remove Seq in position argument and test")
          val rewritePattern = generateClausePatternTerm(Seq(posInClause.head), child.cl.lits.length, None)
          val rewriteStep = lpRewrite(rewritePattern, lpConstantTerm(polaritySwitchName))
          allRewriteSteps = allRewriteSteps :+ rewriteStep

        case _ => // nothing happens in this case
      }
      litCount = litCount + 1
    }
    allSteps = allSteps ++ allRewriteSteps

    // 3. Negation removal preserves the clause variables. Pass them in the parent's binder order.
    val parentTypeArgs = parent.cl.typeVars.reverse.map(typeVarMap)
    val parentTermArgs = parent.cl.implicitlyBound.map { case (scope, _) => lpConstantTerm(bVarMap(scope)) }
    allSteps = allSteps :+ lpRefine(lpFunctionApp(parentNameLpEnc, parentTypeArgs ++ parentTermArgs))

    (lpProofScript(allSteps))
    }

  ////////////////////////////////////////////////////////////////
  ////////// Extensionality
  ////////////////////////////////////////////////////////////////

  case class funcExtState(currParentLits: Seq[lpOlTerm],
                          currentUnencParent: Seq[Literal],
                          lastStepName: lpTerm,
                          allSteps: Seq[lpProofScriptStep],
                          literalsToEqRW: Seq[lpProofScriptStep],
                          cantEncode: Option[String])

  // Recursive helper that follows the chain of edited literal pairs.
  def followChain(edits: Seq[(Literal, Literal)], start: Literal): (Literal, Seq[(Literal, Literal)]) = {
    edits.find {
      case (from, _) => from == start
    } match {
      case Some((_, next)) =>
        // Remove the found tuple and continue following the chain.
        val index = edits.indexWhere(_ == (start, next))
        val updatedEdits = if (index < 0) edits else edits.take(index) ++ edits.drop(index + 1)
        followChain(updatedEdits, next)
      case None =>
        // No further mapping found; return the current literal.
        (start, edits)
    }
  }

  def encFuncExtPos(child: ClauseProxy, parent: ClauseProxy, editedLiterals: Seq[(Literal, Literal)], parentNameLpEnc: lpTerm, sig: Signature): (lpProofScript, Option[String]) = {
    
    // Encoding of the application of the EP rule FuncExt (Functional Extensionality)
      // The modular proof script can consist of the following steps:
      // 1. Abstract over free variables
      // For each affected literal:
      //    2.   Instantiate PFE and use it to define a new hypothesis
      //    3.   Use the proven hypothesis to apply the changes to the (instantiated) parent formula, using the appropriate transform rule
      //    4 a) If necessary, transform the literal in the parent to equational form
      //    4 b) If the order within the literal was changed, apply eqSym_eq
      // 5. If the order of literals was changed, generate a permute rule and apply it to permute the literals
      // 6. Refine with the last step

    /////////////////////////////////////////////////////
    //// preliminary

    val allFreeVars = editedLiterals.flatMap(pair => pair._2.fv) ++ child.cl.implicitlyBound
    val bVarMap = clauseVars2LP(allFreeVars, sig, Set.empty)._2
    val parentLits = clause2LP0(parent.cl, bVarMap, sig, Set.empty)._1.args
    Out.lp_debug_info(s"Amount of edited Literals detected: ${editedLiterals.length}")

    // Check if we will need to do a permutation
      // -> Since FuncExt can be applied in a nested fashion, we first need to construct a mapping of each literal of the
      //    parent to its final transformed stage and then through the comparison of positions we can infer the permutation
    val litsParent = parent.cl.lits.diff(child.cl.lits)
    // Map each final literal to its initial form prior to exhaustive FuncExt application
    val (funcExtMap, _) = litsParent.foldLeft((Map.empty[Literal, Literal], editedLiterals)) {
      case ((acc, edits), parentLit) =>
        val (finalLit, updatedEdits) = followChain(edits, parentLit)
        (acc + (finalLit -> parentLit), updatedEdits)
    }
    // Compute the permutation by mapping each literal in child.cl to its corresponding index in the parent
    val permutation: Seq[Int] = child.cl.lits.map { childLit =>
      val correspondingParentLit = funcExtMap.getOrElse(childLit, childLit)
      parent.cl.lits.indexOf(correspondingParentLit)
    }

    /////////////////////////////////////////////////////
    //// 1. Abstract over free variables

    def typeVarName(scope: Int): String = NewLpDatastructures.TypeEncoding.tyVar2LP(scope).value

    val childTypeScopes = child.cl.typeVars.reverse
    val parentTypeScopes = parent.cl.typeVars.reverse
    val childTypeBinders = childTypeScopes.map(scope => lpConstantTerm(typeVarName(scope)))
    val childTermBinders = child.cl.implicitlyBound.map { case (scope, _) => lpConstantTerm(bVarMap(scope)) }
    val childBinders = childTypeBinders ++ childTermBinders
    val introduction = if (childBinders.nonEmpty) Seq(lpAssume(childBinders)) else Seq.empty

    // A type can disappear when both sides ignore the argument introduced by PFE.
    val missingTypeDefinitions = parentTypeScopes.diff(childTypeScopes).map { scope =>
      lpSetTac(typeVarName(scope), lpItype)
    }
    val parentTypeArgs = parentTypeScopes.map(scope => lpConstantTerm(typeVarName(scope)))
    val parentTermArgs = parent.cl.implicitlyBound.map { case (scope, _) => lpConstantTerm(bVarMap(scope)) }

    val initialState = funcExtState(
      currParentLits = parentLits,
      currentUnencParent = parent.cl.lits,
      lastStepName = lpFunctionApp(parentNameLpEnc, parentTypeArgs ++ parentTermArgs),
      allSteps = introduction ++ missingTypeDefinitions,
      literalsToEqRW = Seq(),
      cantEncode = None
    )

    Out.lp_debug_info(s"initial parent:${lpOlUntypedBinaryConnectiveTerm_multi(lpOr, initialState.currParentLits).pretty}")

    /////////////////////////////////////////////////////
    //// Steps 2 to 4

    val postPfeState = editedLiterals.zipWithIndex.foldLeft(initialState) { case (state, (pair, idx)) =>
      val (origLit, edLit) = pair
      if (state.currentUnencParent.contains(origLit)) {
        if (!state.cantEncode.isDefined){
          if (origLit.polarity) {
            val (error, pfeSteps, pfeStepName, pfeRwImplicitTrans, updatedParentLits) = posFuncExtStep(origLit, edLit, state.currentUnencParent, state.currParentLits, permutation, state.lastStepName, bVarMap, sig, idx)

            Out.lp_debug_info(s"pfeRwImplicitTrans:\n${pfeRwImplicitTrans.map(_.pretty)}}")
            // Return a new state with the updated values
            state.copy(
              cantEncode = if (state.cantEncode.isDefined) state.cantEncode else error,
              allSteps = state.allSteps ++ pfeSteps,
              lastStepName = pfeStepName,
              literalsToEqRW = state.literalsToEqRW ++ pfeRwImplicitTrans,
              currParentLits = updatedParentLits,
              currentUnencParent = state.currentUnencParent.updated(state.currentUnencParent.indexOf(origLit), edLit)
            )
          } else state.copy(cantEncode = if (state.cantEncode.isDefined) state.cantEncode else Some("NFE literals unencoded"))
        } else state
      } else {
        Out.lp_debug_info(s"literal ${origLit.pretty} could not be found in parent")
        state
      }
    }

    /////////////////////////////////////////////////////
    //// 5. Apply permutation if necessary

    val postPermStep = if ((permutation != parent.cl.lits.indices) && (!postPfeState.cantEncode.isDefined)) {
      Out.lp_debug_info(s"Permutation required: $permutation")
      val permutationInstance = metaPermutation.instanciate(permutation,postPfeState.currParentLits,postPfeState.lastStepName)
      Out.lp_debug_info(s"proposed permutation: ${permutationInstance.pretty}")
      postPfeState.copy(
        allSteps = (postPfeState.allSteps ++ postPfeState.literalsToEqRW) :+ lpRefine(lpFunctionApp(permutationInstance,Seq())),
      )
    } else {
      postPfeState.copy(allSteps = (postPfeState.allSteps ++ postPfeState.literalsToEqRW):+ lpRefine(lpFunctionApp(postPfeState.lastStepName, Seq())))
    }

  if (postPermStep.cantEncode.isDefined) (lpProofScript(postPermStep.allSteps), Some(s"FuncExt can not be encoded: ${postPermStep.cantEncode.get}"))
  else (lpProofScript(postPermStep.allSteps), None)
}

  private def posFuncExtStep(origLit: Literal, edLit: Literal, currentUnencParent: Seq[Literal], currParentLits: Seq[lpOlTerm], permutation: Seq[Int], lastStepName: lpTerm, bVarMap: Map[Int, String], sig: Signature, editLitCount: Int): (Option[String], Seq[lpProofScriptStep], lpTerm, Seq[lpProofScriptStep], Seq[lpOlTerm]) = {
    // encode the application of an individual step

    /////////////////////////////////////////////////////
    //// Preliminary

    val encOrigLit = lpLiteral(origLit, bVarMap, sig)
    val encEditLit = term2LP(asTerm(edLit), bVarMap, sig)._1
    val indexOfLit = currentUnencParent.indexOf(origLit)
    Out.lp_debug_info(s"Applying FuncExt to literal ${encOrigLit.term.pretty}, resulting in ${encEditLit.pretty}")

    val appliedVar = identifyAppliedTerm(origLit, encOrigLit.term, edLit, bVarMap, sig)
    Out.lp_debug_info(s"applying: ${appliedVar}")

    /////////////////////////////////////////////////////
    //// 2.   Instantiate PFE and use it to define a new hypothesis

    val namefuncExtStep = s"${encPFE().name.pretty}_$editLitCount"
    // Construction of the literal to be proved
    val currentTypeSeq: Seq[lpOlType] = encOrigLit.tyLhs match {
      case lpOlFunctionType(types) => types
      case _ => throw new Exception(s"LP-ENCODING: Expected function type but found ${encOrigLit.tyLhs.pretty}")
    }
    val appliedType = currentTypeSeq.tail
    val appliedLit = lpLiteral(
      betaReduceLpApplication(lpOlFunctionApp(encOrigLit.left, Seq(Left(appliedVar)))),
      betaReduceLpApplication(lpOlFunctionApp(encOrigLit.right, Seq(Left(appliedVar)))),
      if (appliedType.length == 1) appliedType.head else lpOlFunctionType(appliedType),
      true, true)
    // Instanciation of the step
    val impToProve = lpMlFunctionType(Seq(encOrigLit.term.prf, appliedLit.term.prf))
    val funcExtImp = lpRefine(encPFE().instanciate(None, encOrigLit.left, encOrigLit.right, appliedVar))
    val pfeInst = lpHave(namefuncExtStep, impToProve, lpProofScript(Seq(funcExtImp)))
    Out.lp_debug_info(s"Instance of $namefuncExtStep to prove ${impToProve.pretty}")
    Out.lp_debug_info(s"Types of the literal before application: ${currentTypeSeq.map(_.pretty)} after: ${appliedType.map(_.pretty)}")
    Out.lp_debug_info(s"reduced applied lit ${appliedLit.term.pretty}")

    /////////////////////////////////////////////////////
    //// 3.   Use the proven hypothesis to apply the changes to the (instantiated) parent formula, using the appropriate transform rule
    val applicationStepName = lpConstantTerm(s"${namefuncExtStep}_app")
    // if the length of the parent is greater than one, we need to use transform
    val (pfeApp, newParentLits) = applyInstFuncExtRule(currParentLits, appliedLit, indexOfLit, namefuncExtStep, applicationStepName, lastStepName)
    val allSteps = Seq(pfeInst, pfeApp)

    /////////////////////////////////////////////////////
    //// 4. Apply necessary implicit transformations
    // Compare the derived literal with the literal that it is mapped to and apply any necessary transformations
    val (cantEncode, literalsToEqRW) = implicitRwTransFuncEx(encEditLit, appliedLit.term, permutation, indexOfLit, currParentLits.length)
    if (cantEncode) {
      Out.lp_debug_info(s"Implicit RW transformation necessary but can not be applied")
      (Some("unencoded transformation necessary"), Seq(), lastStepName, Seq(), Seq())
    } else (None, allSteps, applicationStepName, literalsToEqRW, newParentLits)
  }

  private def identifyAppliedTerm(origLit: Literal, encOrigLit: lpOlTerm, edLit: Literal, bVarMap: Map[Int, String], sig:Signature): lpOlTerm = {
    // Given two literals, identify a term that we can apply to both sides of the original one to obtain the edited one
    // Usually, this will be variables, but in some cases we need to use witness terms.

    val freshVars = edLit.fv.diff(origLit.fv)
    val allApppliedVars: Seq[lpOlTerm] = freshVars.map(freshVar => lpOlTypedVar(lpOlConstantTerm(bVarMap(freshVar._1)), type2LP(freshVar._2, sig))).toSeq
    // As an individual transformation represents one individual variable application, the list can not be longer than 1
    assert(allApppliedVars.length <= 1)
    // If the applied variables of both sides disappear due to ß-reduction, we use witness terms for the application instead of variables
    // In this case, the sides of the literals must both be lambda terms
    if (allApppliedVars.isEmpty) {
      val encTypes = encOrigLit match {
        case lpOlTypedBinaryConnectiveTerm(_, _, lpOlLambdaTerm(vars, _), _) =>
          vars.head match {
            case Left(termVar) => termVar.ty
            case Right(_) => throw new Exception(s"LP-Encoding: found unexpected type variables")
          }
        case _ =>
          throw new Exception(s"LP-Encoding: Unable to infer applied variable in FuncEx encoding")
      }
      Out.lp_debug_info(s"Witness-Term is needed")
      encTypes match {
        case ty0: lpOlType => lpWitness(ty0)
        case _ => throw new Exception(s"trying to generate witness term for a type that is not an encoded HOL type")
      }
    } else allApppliedVars.head
  }

  private def applyInstFuncExtRule(currParentLits: Seq[lpOlTerm], appliedLit: lpLiteral, indexOfLit: Int, namefuncExtStep:String,  applicationStepName: lpConstantTerm, lastStepName: lpTerm): (lpHave, Seq[lpOlTerm])={
    // use the instiaciated rule for PFE or NFE and apply it to the desired literal in the parent
    val proofTerm: lpTerm = if (currParentLits.length > 1)
     metaTransform.instanciate(currParentLits, indexOfLit, lpConstantTerm(namefuncExtStep), lastStepName)
    else
      lpFunctionApp(lpConstantTerm(namefuncExtStep), Seq(lastStepName))
    // todo: when encoding NFE, make sure we do not by default add PFE as a needed Rule
    val refineWithFunExt = lpRefine(lpFunctionApp(proofTerm, Seq()))
    val newParentLits = currParentLits.updated(indexOfLit, appliedLit.term)
    val pfeApp = lpHave(applicationStepName.name, lpOlUntypedBinaryConnectiveTerm_multi(lpOr, newParentLits).prf, lpProofScript(Seq(refineWithFunExt)))
    Out.lp_debug_info(s"Successfully applied $namefuncExtStep (in setp $applicationStepName)")
    Out.lp_debug_info(s"updatedParent: ${lpOlUntypedBinaryConnectiveTerm_multi(lpOr, newParentLits).pretty}")
    (pfeApp,newParentLits)
  }

  private def implicitRwTransFuncEx(encEditLitTerm: lpOlTerm,appliedLitTerm: lpOlTerm, permutation: Seq[Int], indexOfLit: Int, lenParent: Int):(Boolean, Seq[lpProofScriptStep])={
    if (!alphaEquivalent(encEditLitTerm, appliedLitTerm)) {
      Out.lp_debug_info(s"Looking for transformations to get from \n${encEditLitTerm} to \n${appliedLitTerm}}")
      // if we had a permutation, we need to infer the index in the clause modulo application
      val indexModuloPerm = permutation.indexOf(indexOfLit)
      val (literalsToEqRW, canEncode0) = transformLiteral(encEditLitTerm, appliedLitTerm, indexModuloPerm, lenParent)
      if (canEncode0) {
        Out.lp_debug_info(s"Transformation to equational form is applied: ${literalsToEqRW.map(_.pretty)}")
        (false, literalsToEqRW)
      } else {
        Out.lp_debug_info(s"Transformation to equational form necessary but can not be applied")
        (true, Seq())
      }
    } else (false, Seq())
  }



  def encBoolExt(child: ClauseProxy, parent: ClauseProxy, parentNameLpEnc: lpTerm, addInfo: Set[(Literal,Seq[Literal])], sig: Signature): (lpProofScript, Option[String]) = {

    if (parent.cl.lits.length > 1) {
      return (lpProofScript(Seq.empty), Some("Encoding of boolExt in LP for clauses with more than one literal not encoded yet"))
    }
    if (addInfo.isEmpty) {
      return (lpProofScript(Seq.empty), Some("Missing BoolExt literal transition metadata"))
    }

    val bVarMap = clauseVars2LP(child.cl.implicitlyBound, sig, Set.empty)._2

    var allSteps: Seq[lpProofScriptStep] = Seq.empty

    // The modular proof script can consist of the following steps:
    // 1. Abstract over free variables
    // For each affected literal:
    //    2. Choose the correct encoding ( PBE l , PBE r , NBE p or NBE n ) and instantiate it and use it to define a new hypothesis
    // 3. Prove the application of the rules using the necessary accessory transform rule
    // 4. If the rules resulted in double occurrences of literals, proof the removal using the necessary delete rule
    // 5. If the order of literals was changed, generate a transform rule and apply it to permute the literals
    // 6. Refine with the last proven step

    // 1. Introduce type variables before dependent term variables.
    val childTypeVars = child.cl.typeVars.reverse.map { scope =>
      val name = NewLpDatastructures.TypeEncoding.tyVar2LP(scope)
      scope -> lpConstantTerm(name.value)
    }
    val childTermVars = child.cl.implicitlyBound.map { case (scope, _) => lpConstantTerm(bVarMap(scope)) }
    val childBinders = childTypeVars.map(_._2) ++ childTermVars
    if (childBinders.nonEmpty) allSteps = allSteps :+ lpAssume(childBinders)

    // For each affected literal we need to choose the correct encoding ( PBE l , PBE r , NBE p or NBE n ) and instantiate it and use it to define a new hypothesis
    // Therefore we find out what literals of the parent were transformed to what literals in the child
    var transitions: Seq[lpFunctionApp] = Seq.empty
    addInfo foreach{ info =>
      val (before,afterLhs,afterRhs) = (info._1, info._2(0),info._2(1))
      val beforeLhsEnc =  term2LP(info._1.left,bVarMap,sig)._1
      val beforeRhsEnc =  term2LP(info._1.right,bVarMap,sig)._1
      // Prove this transition
      // There are four possible results of the application of the bool-Ext rule so we first need to identify the applied version:
      // The literal we are encoding can either be of positive or of negative polarity...
      val (lhs,pol): (Boolean,Boolean) = if (before.polarity){
        // -> for positive polarity: The a literal of the form a = b is transformed to (¬ a ∨ b) or (a ∨ ¬ b)
        if (!afterLhs.polarity & afterRhs.polarity) (true,true)
        else if (afterLhs.polarity & !afterRhs.polarity) (false,true)
        else throw new Exception(s"attempting to encode boolExt in lp but found wrong format")
      }else{
        // -> for negative polarity: The a literal of the form ¬ (a = b) is transformed to (¬ a ∨ ¬ b) or (a ∨ b)
        if (afterLhs.polarity & afterRhs.polarity) (true, false)
        else if (!afterLhs.polarity & !afterRhs.polarity) (false, false)
        else throw new Exception(s"attempting to encode boolExt in lp but found wrong format")
      }
      transitions = transitions :+ lpInferenceRuleEncoding.boolExt(lhs,pol).instanciate(beforeLhsEnc,beforeRhsEnc)
    }

    // 3. Prove the application of the rules using the necessary accessory transform rule
    // todo

    // 4. If the rules resulted in double occurrences of literals, proof the removal using the necessary delete rule
    // todo

    // 5. If the order of literals was changed, generate a transform rule and apply it to permute the literals
    // todo

    // 6. Apply the parent proof in its binder order and refine with the selected lemma.
    val typeVarMap = childTypeVars.toMap
    val parentTypeArgs = parent.cl.typeVars.reverse.map(typeVarMap)
    val parentTermArgs = parent.cl.implicitlyBound.map { case (scope, _) => lpConstantTerm(bVarMap(scope)) }
    val parentProof = lpFunctionApp(parentNameLpEnc, parentTypeArgs ++ parentTermArgs)
    allSteps = allSteps :+ lpRefine(lpFunctionApp(transitions.head, Seq(parentProof)))
    (lpProofScript(allSteps), None)
  }


  ////////////////////////////////////////////////////////////////
  ////////// Primary Inference Rules
  ////////////////////////////////////////////////////////////////




  ////////////////////////////////////////////////////////////////
  ////////// Extended Calculus
  ////////////////////////////////////////////////////////////////

  def inferImplicitTransformationsSimp(parentLits: Seq[Literal], ChildLits: Seq[Literal], childLen: Int, bVarMap: Map[Int, String], ignoreIndices: Seq[Int], sig: Signature): (Seq[Literal], Seq[Int], Seq[lpProofScriptStep]) = {

    // Applies simplification to the given literals and then applies the operations carried out by Leo-III that can potentialy lead to the literal
    // being flipped or transformed in any other way. Then forms a new sequence omitting any literals that reduce to F or have already been
    // derived and - in the process - keeps track of this information in order to apply the necessary implicit transformations

    var simpLits = Seq.empty[Literal]
    var doubleLiterals = Seq.empty[Int]
    var implicitRwTransf = Seq.empty[lpProofScriptStep]

    // Helper function that updates doubleLiterals and simpLits if the literal is not false.
    def addLiteral(lit: Literal): Unit = {
      if (!Literal.isFalse(lit)) {
        val idx = if (simpLits.contains(lit)) {
          val idx0 = simpLits.indexOf(lit)
          needsTransformation(simpLits(idx0),lit)
          idx0
        } else doubleLiterals.distinct.length
        doubleLiterals = doubleLiterals :+ idx
        if (!simpLits.contains(lit)) simpLits = simpLits :+ lit
      }
    }

    def addIgnoredLiteral(lit: Literal): Unit = {
        val idx = doubleLiterals.distinct.length
        doubleLiterals = doubleLiterals :+ idx
        simpLits = simpLits :+ lit
    }

    def needsTransformation(lit0: Literal, lit1: Literal): Unit = {
      // There are two scenarios that can necessitate us to apply additinal implicit transfomrations to a literal:
      // 1. If the flipped version of the literal is already in the list of simplified literals. Then Leo-III will identify them and delete one occurance
      //    -> We produce a proof of the non simplified clause implying the simplified one with the literal already flipped. That way we need only to
      //       apply the rewrite step flipping the literal within the substep proving the implication
      // 2. The actual term ordering flips the literal before adding it to the new clause.
      //    -> We need to flip the literal in the
      if (lit0.pretty != lit1.pretty){
        val encOrigLit = lpLiteral(lit0, bVarMap, sig)
        val encDesiredLit = lpLiteral(lit1, bVarMap, sig)
        Out.lp_debug_info(s"needs Transformation for simplification: from ${encOrigLit.term.pretty} to ${encDesiredLit.term.pretty}")
        val impPattern: lpOlTerm => lpOlTerm = x => lpOlUntypedBinaryConnectiveTerm(lpImp, lpOlWildcard, x)
        val (transformSteps, canEncode) = transformLiteral(encDesiredLit.term, encOrigLit.term, simpLits.length, parentLits.length, Some(impPattern))
        if (!canEncode) throw new Exception(s"LP-Encoding SIMP: could not transform ${encOrigLit.term.pretty} to ${encDesiredLit.term.pretty}")
        implicitRwTransf = implicitRwTransf ++ transformSteps
      }
    }

    // Process each literal from the parent.
    val litIndex = parentLits.zipWithIndex
    litIndex.foreach {pair =>
      val (parentLit, litIdx) = pair
      if (ignoreIndices.contains(litIdx)){
        addIgnoredLiteral(parentLit)
      }else {
        if (!parentLit.equational) {
          val lit = PolaritySwitch(Literal(normalize(parentLit.left), parentLit.polarity))
          addLiteral(lit)
        } else {
          val normLeft = normalize(parentLit.left)
          val normRight = normalize(parentLit.right)
          if (normLeft == normRight) {
            val lit = PolaritySwitch(Literal(LitTrue(), parentLit.polarity))
            addLiteral(lit)
          } else {
            //val maybeOrderedLit = PolaritySwitch(Literal.mkOrdered(normLeft, normRight, parentLit.polarity)(sig))
            val unorderedLit = PolaritySwitch(Literal.mkLit(normLeft, normRight, parentLit.polarity, parentLit.oriented))
            // Update doubleLiterals for the unordered literal.
            //doubleLiterals = doubleLiterals :+ (
            //  if (simpLits.contains(unorderedLit)) simpLits.indexOf(unorderedLit)
            //  else doubleLiterals.distinct.length
            //  )
            addLiteral(unorderedLit)
            /*
            if (!Literal.isFalse(unorderedLit) && (maybeOrderedLit.left != unorderedLit.left)) {
              val encOrigLit = lpLiteral(maybeOrderedLit, bVarMap, sig)
              val encDesiredLit = lpLiteral(unorderedLit, bVarMap, sig)
              needsTransformation(unorderedLit,maybeOrderedLit)
              addLiteral(maybeOrderedLit)
              //throw new Exception(s"Required implicit transformation in SIMP encoding from ${encOrigLit.term.pretty} to ${encDesiredLit.term.pretty}!")
              // should be possible to use needsTransformation from above
            } else addLiteral(unorderedLit)

             */
          }
        }
      }
    }

    assert(simpLits.length == childLen, s"LP-Encoding: Lengths of derived and given simplifications differ. Derived clause: ${simpLits.length} literals, given Clause: ${childLen} literals. Derived lits: ")
    // If no literals were added, default to false.
    if (simpLits.isEmpty) {
      simpLits = if (ChildLits.isEmpty) Seq(Literal(LitFalse(), true)) else ChildLits
    }
    if (doubleLiterals.isEmpty)
      doubleLiterals = Seq(0)

    (simpLits, doubleLiterals, implicitRwTransf)
  }

  def lpImpHaveStepConstructor(stepName: String, quantifiedVars: Seq[lpTypedVar], termBefore: lpOlTerm, termAfter: lpOlTerm, proofScriptSteps: Seq[lpProofScriptStep]): lpHave = {
    // Function constructing subproofs for one clause implying another using the have-tactic with potential...
    // - Abstraction over variables

    val impToProve = lpOlUntypedBinaryConnectiveTerm(lpImp, termBefore, termAfter)
    // Quantify over variables if necessary
    val (maybeQuanrifiedImpToProve, fullProofScript) =
      if (quantifiedVars.isEmpty) (impToProve.prf, lpProofScript(proofScriptSteps))
      else (lpMlDependType(quantifiedVars, impToProve.prf), lpProofScript(Seq(lpAssume(quantifiedVars)) ++ proofScriptSteps))
    // Complete substep using have-tactic
    val haveSimpAppStep = lpHave(stepName, maybeQuanrifiedImpToProve, fullProofScript)
    haveSimpAppStep
  }

  def encSimpProofSubstep(disappearingVars: Seq[lpTypedVar], termBefore: lpOlTerm, termAfter: lpOlTerm, addSteps: Seq[lpProofScriptStep] = Seq(), useArithmeticTactic: Boolean = false)={
    // Step applying all of the RW-rules encoding the simplifications
    val simpAppStepName = "SimpApp"
    val simpRuleApplicationStep = if (useArithmeticTactic) allSimpRuleWithArithmaticTactic else allSimpRuleTactic
    val haveSimpAppStep = lpImpHaveStepConstructor(simpAppStepName, disappearingVars, termBefore, termAfter, addSteps ++ Seq(simpRuleApplicationStep))
    Out.lp_debug_info("Substep applying the boolean identities generated")

    (haveSimpAppStep, simpAppStepName)
  }

  /** Carry out the construction of a proof script for applications of (SIMP)*/
  def encSimpProofScript(parent: Clause, child: Clause, parentNameLpEnc: lpTerm, ignoreIndices: Seq[Int],
                         sig: Signature): Seq[lpProofScriptStep] = {
    // Keep the declaration's names for child variables and assign the remaining names to parent-only variables.
    val childTermScopes = child.implicitlyBound.map(_._1).toSet
    val parentOnlyTerms = parent.implicitlyBound.filterNot { case (scope, _) => childTermScopes(scope) }
    val bVarMap = clauseVars2LP(parentOnlyTerms ++ child.implicitlyBound, sig, Set.empty)._2
    val encParent = clause2LP0(parent, bVarMap, sig, Set.empty)._1
    val encChild = clause2LP0(child, bVarMap, sig, Set.empty)._1

    def typeVarName(scope: Int): String = NewLpDatastructures.TypeEncoding.tyVar2LP(scope).value

    val childTypeScopes = child.typeVars.reverse
    val parentTypeScopes = parent.typeVars.reverse
    val childTypeBinders = childTypeScopes.map(scope => lpConstantTerm(typeVarName(scope)))
    val childTermBinders = var2Lp(child.implicitlyBound, bVarMap, sig).map(_.asMlVar)
    val childBinders = childTypeBinders ++ childTermBinders
    val assumeStep = if (childBinders.nonEmpty) Seq(lpAssume(childBinders)) else Seq.empty
    val missingTypeDefinitions = parentTypeScopes.diff(childTypeScopes).map { scope =>
      lpSetTac(typeVarName(scope), lpItype)
    }

    // Identify any implicit transformations that may need to be encoded.
    val (simpLits, doubleLiterals, implicitRwTransf) =
      inferImplicitTransformationsSimp(parent.lits, child.lits, child.lits.length, bVarMap, ignoreIndices, sig)
    val encSimpLits = simpLits.map(simpLit => lpLiteral(simpLit, bVarMap, sig).term)
    Out.lp_debug_info(s"simplified literals: ${encSimpLits.map(_.pretty)}")

    /////////////////////////////////////////////////////
    //// 2. Instantiate a subproof (SimpApp) using have to proof that the parent implies the child
    ////    by applying all of the simplification rules to the parent

    // If we need to account for the deletion of double literals, we include the duplicates in the implication we construct
    //    and remove them in an additional step
    val clauseToProve = lpOlUntypedBinaryConnectiveTerm_multi(lpOr, doubleLiterals.map(indx => encSimpLits(indx)))
    val disappearingTerms = var2Lp(parentOnlyTerms, bVarMap, sig).map(_.asMlVar)
    val needsArithmeticTactic = simplificationNeedsArithmeticTactic(parent.lits, child.lits)
    val (haveSimpAppStep, simpAppStepName) =
      encSimpProofSubstep(disappearingTerms, encParent, clauseToProve, implicitRwTransf, needsArithmeticTactic)



    /////////////////////////////////////////////////////
    //// 3. Apply Implicit transformations: Deletion of double literals, eqSym and permutation

    val witnesses = parentOnlyTerms.map(_._1).zip(disappearingTerms.map(v => lpWitness.fromAnyType(v.ty)))
    val witnessByScope = witnesses.toMap
    val parentTypeArgs = parentTypeScopes.map(scope => lpConstantTerm(typeVarName(scope)))
    val parentTermArgs = parent.implicitlyBound.map { case (scope, _) =>
      witnessByScope.get(scope).fold[lpTerm](lpConstantTerm(bVarMap(scope)))(identity)
    }
    val appliedSimpAppStepName = lpFunctionApp.toDefName(simpAppStepName, witnesses.map(_._2))
    val parentProof = lpFunctionApp(parentNameLpEnc, parentTypeArgs ++ parentTermArgs)
    val simpStepName = lpFunctionApp(appliedSimpAppStepName, Seq(parentProof))
    val maybePermStepName: lpFunctionApp = if (doubleLiterals != doubleLiterals.indices) {
      // Application of delete literal is necessary
      // todo: exclude cases where the rewrite rule applied by LP would also handle it. (should only happen if the relevant literals are at the two most left ones right?)
      Out.lp_debug_info(s"need to prove ${doubleLiterals.map(indx => encChild.args(indx).pretty)}")
      val instMetaDelTheorem = metaDeletion.instanciate(encChild.args, doubleLiterals, simpStepName)
      instMetaDelTheorem
    } else simpStepName


    /////////////////////////////////////////////////////
    //// 4. Refine with the parent applied to SimpApp

    val refineStep = lpRefine(maybePermStepName)
    assumeStep ++ missingTypeDefinitions ++ Seq(haveSimpAppStep, refineStep)
  }

  def newSimpEncoding(child: Clause, parent: Clause, parentNameLpEnc: lpTerm, sig: Signature, simpUsedLambdaDistinctness: Boolean, ignoreIndices: Seq[Int] = Seq()):(Seq[lpProofScriptStep], Option[String])={

    // The general simplification tactic cannot justify function-level distinctness
    // by comparing lambda bodies. Report the unsupported occurrence to the caller.
    if (simpUsedLambdaDistinctness) {
      return (Seq.empty, Some("Simp: removing a false literal using distinctness beneath lambdas is not reconstructed yet"))
    }

    // Encoding of the simplification via exhaustive application of the encoded boolean equalities via the rewrite tactic
    // The modular proof script can consist of the following steps:
    // 1. Abstract over free variables
    // 2. Instaniate a subproof (SimpApp) using the "have"-tactic to proof that the parent implies the child by applying
    //    all of the simplification rules as well as the rule for polarity switch to the parent
    //    -> If the parent has implicitly quantified variables that disappear as an effect of the simplification,
    //       we include them in the have-step, assume them and apply their corresponding witness terms in the Refine-step
    // 3. Apply Implicit transformations: Deletion of double literals and eqSym
    // 4. Refine with the parent applied to SimpApp (and apply witness terms in case the parent has disappearing vars as a
    //    consequence of simplification)

    // todo: No example needed implicit eq-sym or other literal transformations so far
    //  Even though thi is implemented, it is therefore not yet tested -> test implementation

    /////////////////////////////////////////////////////
    //// preliminary and 1. Abstract over free variables

    assert((ignoreIndices.isEmpty || ignoreIndices.max <= parent.lits.length),"Error in Lambdapi encoding: Indices to ignore in Simplification out of bounds")

    val allSteps0 = encSimpProofScript(parent, child, parentNameLpEnc, ignoreIndices, sig)

    (allSteps0, None)
  }

  def encLiftEq(cl: ClauseProxy, parents: Seq[ClauseProxy], addInfo: Seq[Seq[Int]], parentNameLpEnc: Seq[lpTerm], sig: Signature):(lpProofScript,Option[String]) = {

    // encode the lift of equality literals
    // ((x = y) = T)^a to (x = y)^a
    // ((x ≠ y) = T)^tt to (x = y)^ff
    // ((x ≠ y) = T)^ff to (x = y)^tt

    // the complete proof script consists of 3 steps:
    // 1. Assume free variables
    // 2. For each of the literals in the original caluse:
    //    a) in case of negative equality lift, a rewrite tactic has to be applied
    //    b) for the new equality literlas, the order within the equality may have changed, if so: apply rewrite tactic
    // 3. If the order of literals has changed, apply meta theorem and refine with instantiated meta-theorem
    //    Else refine with the last step

    assert(parents.length == 1, "trying to encode lift equaltiy step with more than one parent")

    // Extract information about what literals were edited in which way
    // And in which order they will occur in the resulting clause
    if (addInfo.isEmpty) {
      Out.lp_debug_info(s"no additional inforamtion provided, can not encode") //todo: would be better to infer atuomtically anyays
      (lpProofScript(Seq.empty), Some("missing the additional information for the encoding"))
    } else {


      val litsPosLift = addInfo(0)
      val litsNegLift = addInfo(1)
      val litsOld = addInfo(2)
      val edIndices = litsPosLift ++ litsNegLift
      val indices = (edIndices ++ litsOld).sorted
      val permutation = litsPosLift ++ litsNegLift ++ litsOld

      Out.lp_debug_info(s"edited literals at indices ${edIndices.mkString(", ")}, unchanged literals: ${litsOld.mkString(", ")}")

      var allSteps: Seq[lpProofScriptStep] = Seq.empty
      var liftedLits: Seq[lpOlTerm] = Seq.empty
      var canEncode: Option[String] = None

      // 1. Introduce type binders before dependent term binders.
      def typeArguments(clause: Clause): Seq[lpConstantTerm] =
        clause.typeVars.reverse.map(scope => lpConstantTerm(NewLpDatastructures.TypeEncoding.tyVar2LP(scope).value))

      val parentClause = parents.head.cl
      val bVars = clauseVars2LP(parentClause.implicitlyBound, sig, Set.empty)._2
      val (termBinders, parentTermArgs) = clauseRuleQuantification(parentClause, bVars, sig)
      val childBinders = typeArguments(cl.cl) ++ termBinders.map(_.untyped)
      if (childBinders.nonEmpty) allSteps = allSteps :+ lpAssume(childBinders)
      val lastStep = lpFunctionApp(parentNameLpEnc.head, typeArguments(parentClause) ++ parentTermArgs)

      indices foreach { indx =>
        val lit = parents.head.cl.lits(indx)
        if (edIndices.contains(indx)) {
          val lhsRhs = ===.unapply(lit.left)
          if (lhsRhs == None) throw new Exception("trying to encode lifting equality on malformed term")
          val (lhs, rhs) = lhsRhs.get
          val encRhs = term2LP(rhs, bVars, sig)._1
          val encLhs = term2LP(lhs, bVars, sig)._1
          val encType = type2LP(lhs.ty, sig)
          val litPol = lit.polarity
          val rwPattern = generateClausePatternTerm(Seq(permutation.indexOf(indx)), indices.length, None, lpOlUntypedVar(lpOlConstantTerm("x")), litPol)
          if (rwPattern.isDefined) Out.lp_debug_info(s"generated pattern for rewrite operation: ${rwPattern.get.pretty}")
          var finalLit: lpOlTerm = lpOlNothing
          if (litsPosLift.contains(indx)) {
            if (!litPol) {
              finalLit = lpOlUnaryConnectiveTerm(lpNot, lpOlTypedBinaryConnectiveTerm(lpEq, encType, encLhs, encRhs))
            } else {
              finalLit = lpOlTypedBinaryConnectiveTerm(lpEq, encType, encLhs, encRhs)
            }
          } else if (litsNegLift.contains(indx)) {
            //    2 a) in case of negative equality lift, a rewrite tactic has to be applied
            throw new Exception("encoding of inequality lift is unfinished")
            /*
          if (!litPol) {
            print("\nlit is negative")
            allSteps = allSteps :+ lpRewrite(rwPattern, lpInferenceRuleEncoding.liftEq().instanciate(encType, encLhs, encRhs))
            usedRules = usedRules + liftEq()
            print(f"\nadd rule:\n${liftEq().pretty}")
            finalLit = lpOlTypedBinaryConnectiveTerm(lpInEq, encType, encLhs, encRhs)
          } else {
            finalLit = lpOlTypedBinaryConnectiveTerm(lpEq, encType, encLhs, encRhs)
          }
           */
          }
          Out.lp_debug_info(s"constructed Literal ${finalLit.pretty}")
          val lit_cl = cl.cl.lits(permutation.indexOf(indx))
          val encCorrespondingLit = term2LP(asTerm(lit_cl),bVars,sig)._1
          if (finalLit != encCorrespondingLit){
            // transformation to or from bottom or order has changed
            Out.lp_debug_info(s"corresponding lit in child: ${encCorrespondingLit.pretty}, transformation necessary")
            val (transformationSteps, canEncode0) = transformLiteral(encCorrespondingLit, finalLit, permutation.indexOf(indx), indices.length, useFallback = true)
            if (canEncode0){
              allSteps = allSteps ++ transformationSteps
              Out.lp_debug_info(s"transformation successful")
              //finalLit = encCorrespondingLit
            }
            else canEncode = {
              Out.lp_debug_info(s"transformation unsuccessful")
              Some("unencoded transformation necessary")
            }
          }
          /*
          if (lhs != lit_cl.left) {
            // 2 b) for the new equality literlas, the order within the equality may have changed, if so: apply rewrite tactic
            allSteps = allSteps :+ lpRewrite(rwPattern, flipLiteral.instanciate(encRhs, encLhs, None))
            finalLit = flipLiteral.res(litPol, encType.lift2Poly, encRhs, encLhs)
            usedRules = usedRules + flipLiteral
          }
           */
          liftedLits = liftedLits :+ finalLit
        } else {
          val lit = parents.head.cl.lits(indx)
          val encLit = term2LP(asTerm(lit), bVars, sig)._1
          liftedLits = liftedLits :+ encLit
        }
      }

      // 3. If the order of literals has changed, apply meta theorem and refine with instantiated meta-theorem
      //    Else refine with the last step
      val needsPermute = permutation != permutation.sorted
      if (needsPermute) {
        Out.lp_debug_info(s"applying the following permutation: $permutation")
        allSteps = allSteps :+ lpRefine(metaPermutation.instanciate(permutation, liftedLits, lastStep))
        // permutation will not need to be added to the rules assuming that we will add it to stdlib
      } else {
        allSteps = allSteps :+ lpRefine(lpFunctionApp(lastStep, Seq()))
      }

      val finishedProof = lpProofScript(allSteps)

      (finishedProof, canEncode)
    }
  }
}
