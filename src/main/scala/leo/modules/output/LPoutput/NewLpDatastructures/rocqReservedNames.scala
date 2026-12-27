package leo.modules.output.LPoutput.NewLpDatastructures

/** Additional names reserved for native Rocq export of standalone certificates.
  * Library names are a snapshot of the installed Lambdapi/Leo Rocq mapping.lp
  * and renaming.lp tables (Rocq 9.2, December 2026). Refresh on mapping changes.
  * Include unqualified native targets, qualified name roots, and unqualified
  * renaming keys (the exporter's renaming map is not module-qualified).
  */
object rocqReservedNames {
  private val keywords = Set(
    "Abort", "Admitted", "Arguments", "Axiom", "Check", "Class", "CoFixpoint", "CoInductive", "Compute",
    "Constraint", "Constraints", "Context", "Corollary", "Defined", "Definition", "End", "Eval", "Example",
    "Export", "Fact", "Fixpoint", "From", "Global", "Goal", "Hint", "Hypotheses", "Hypothesis", "Import",
    "Include", "Inductive", "Infix", "Instance", "Lemma", "Local", "Ltac", "Ltac2", "Module", "Monomorphic",
    "Notation", "Opaque", "Parameter", "Polymorphic", "Print", "Program", "Proof", "Prop", "Proposition",
    "Qed", "Record", "Remark", "Require", "Reserved", "SProp", "Scheme", "Section", "Set", "Theorem",
    "Transparent", "Type", "Universe", "Universes", "Unset", "Variable", "Variables", "as", "at", "by",
    "cofix", "else", "end", "exists", "exists2", "false", "fix", "for", "forall", "fun", "if", "in", "let",
    "match", "measure", "mod", "return", "struct", "then", "true", "using", "wf", "where", "with"
  )
  private val libraryNames = Set(
    "AndOr_dist_l", "AndOr_dist_r", "And_asso", "And_assoc", "And_com", "And_contra_l", "And_contra_r",
    "And_idem", "And_idem_l", "And_istrue", "Andbot", "Anden", "Andin", "Andn", "Andtop", "Arr", "CompOpp",
    "Els", "Endo", "Eq", "False", "False_ind", "Gt", "GtneqEq", "GtneqLt", "I", "IneqH", "IneqO", "Is_true",
    "Leo", "Lt", "LtneqEq", "N", "N0", "N0neqNpos", "N_ind", "N_of_nat", "N_val", "Nat", "None", "Npos",
    "NposneqN0", "O", "OneqH", "Or_assoc", "Or_com", "Or_idem", "Or_istrue", "Orbot", "Oren", "Orin", "Orn",
    "Ornegi", "Ortop", "P0inindexescons", "P0neqs", "P1_pairing", "P2_pairing", "P2mul_inj", "P2muleq0",
    "P2mulnatneq0", "Pos", "Prop", "Quot", "Quot_cl", "Quot_ind", "Quot_lift", "Quot_lift2", "Quot_sound",
    "S", "Scheme", "Some", "Stdlib", "Subset_exist", "Tactic", "True", "Type'", "VSet", "VSet_ind", "Z",
    "Z0", "Z_ind", "Zneg", "Znegcmp", "ZnegneqZ0", "Zpos", "ZposneqZ0", "ZposneqZneg", "add", "add1_inj",
    "add1inindexescons", "add1iniotaadd1", "addZ0", "add_assoc", "add_com", "addeq0", "addnnSneqaddnn",
    "all", "all2", "and", "andb", "ande1", "ande2", "andi", "app", "arrow", "arrowd", "belast", "bool",
    "bool_ind", "botAnd", "botOr", "boteq", "boteqneg", "botequiv", "botimply", "botneq",
    "cartesian_prepend_cons_app", "case_Bool", "case_Comp", "case_List2", "case_Nat", "classic", "cmp_com",
    "cmp_compat_add", "cmp_compat_mul", "cmp_compat_mul_neg", "cmp_decides", "cmp_double", "cmp_mul_Zpos",
    "cmp_mul_opp", "cmp_opp", "cmp_pos_sub", "cmp_pred_double", "cmp_refl", "cmp_sub", "cmp_succ_double",
    "combine", "compare_acc", "comparison", "comparison_ind", "compose", "conj", "conj_list", "cons",
    "cons_inj", "consneqnil", "count", "count_mergesort", "deMorgan_And", "deMorgan_Or", "disj_app_correct",
    "disj_list", "dist_denote_correct_And", "dist_denote_correct_Or", "dist_denote_correct_app",
    "dist_denote_correct_cons", "dist_disj_corr_app", "dist_disj_corr_cons", "dist_prod", "dist_undist_prod",
    "distr_minus_add", "distr_minus_mul_l", "distr_minus_mul_r", "dropxnil", "el", "eps", "eps_spec",
    "epsilone", "eq", "eq_1", "eq_2", "eq_compat_add", "eq_dpair", "eq_ge", "eq_le", "eq_prod_iff",
    "eq_proj1", "eq_refl", "eq_sub", "eq_sym", "eqbot", "eqimply", "eql", "eqnegx_idem", "eqtop",
    "equiv_com", "equiv_refl", "equiv_sym", "equiv_trans", "equivbot", "equivtop", "eta_dprod",
    "eta_exp_exist", "eta_exp_forall", "eta_subset", "eta_sum", "ex", "ex_elim", "ex_intro", "exist",
    "existAnd_l", "existAnd_r", "existOr", "existOr_l", "existOr_r", "existT", "exist_const", "exist_skolem",
    "existimply", "existimply_l", "existimply_r", "existnegi", "existsb", "false", "falseeqnegistrue",
    "falseneqtrue", "filter", "find", "firstn", "fold_imply", "fold_right", "foldl", "forallAnd",
    "forallAnd_dist_l", "forallAnd_dist_r", "forallOr_dist_l", "forallOr_dist_r", "forall_const",
    "forall_set", "forall_skolem", "forallb", "forallimply_l", "forallimply_r", "fst",
    "functional_extensionality", "ge", "ge_compat_mul", "ge_le", "ge_neg_lt", "ge_refl", "ge_sub", "gt",
    "gt2", "gt_compat_mul", "gt_ge", "gt_irrefl", "gt_neg_le", "gt_sub", "hd", "if'", "iff", "imp", "impe",
    "impi", "imply_istrue", "imply_refl", "implybot", "implyeqOr", "implyn", "implytop", "incl", "incl_idem",
    "incln", "incln_el", "incr_nth", "ind_Bool_eq", "ind_List2", "ind_List_size", "ind_Nat2",
    "ind_Nat_strong", "ind_eq", "index", "indexes", "infix_index", "inl", "inlneqinr", "inn", "inr",
    "inrneqinl", "int_add_com", "is0", "isEq", "isGe", "isGt", "isH", "isI", "isLe", "isLt", "isN0",
    "isNpos", "isO", "isZ0", "isZneg", "isZpos", "is_constant", "is_infix", "is_inl", "is_prefix", "isnil",
    "istrueeqtrue", "last", "le", "le0", "le_antisym", "le_compat_add", "le_compat_le", "le_compat_mul",
    "le_compat_mul_neg", "le_neg_ge_succ", "le_opp", "le_refl", "le_trans", "length", "level", "level_prop",
    "level_set", "list", "list_ind", "lp_bool_bridge", "lt", "lt2", "lt_add_Zpos", "lt_asym",
    "lt_compat_add", "lt_compat_le", "lt_compat_mul", "lt_compat_mul_neg", "lt_compat_mul_pos", "lt_gt",
    "lt_irrefl", "lt_le", "lt_neg_ge", "lt_neg_le", "lt_opp", "lt_trans_1", "lt_trans_2", "map", "map_prod",
    "map_prod_comp", "map_prod_id", "mask_to_N", "mem", "merge", "mergesort", "minus_idem", "mono", "mulZ0",
    "mul_Zpos_succ", "mul_assoc", "mul_com", "mul_distr_l", "mul_distr_r", "mul_neutral", "mul_pos",
    "mul_reg_r", "muleqZ0", "nall", "nat", "nat_ind", "nateq0", "natneq0", "ncong", "ncons", "neg_ge_lt",
    "neg_istrue", "neg_le_gt", "negb", "negbot", "negboteqneg", "negeqbot", "negexist",
    "negexisteqforallneg", "negforalleqexistneg", "negimplyeqAndneg", "negistrueeqfalse", "negnege",
    "negnege_eq", "negneqbot", "negneqtop", "negrefleqbot", "negtop", "negxeq_idem", "neq", "neqbot",
    "neqtop", "nex", "nfun", "nil", "nilneqcons", "nlift", "nlift2", "not", "nquant", "nseq", "nsubst",
    "nth", "nths", "nthxnil", "oddneqeven", "option", "or", "or_elim", "or_introl", "or_intror", "orb",
    "ore", "ori1", "ori2", "pair", "pair_inj1", "pair_inj2", "pi_rot", "pi_rotr", "poly", "poly_eps",
    "poly_eps_spec", "positive", "positive_ind", "power", "power_pos", "pred_double", "prod", "prod_ind",
    "proj1", "proj1_sig", "proj2", "proj2_sig", "projI", "projNpos", "projO", "projT1", "projT2", "propExt",
    "rcons", "refleqtop", "rem_nth", "rev_append", "seq", "seqn_acc", "set_nth", "sig", "sigT", "sigT_ind",
    "sig_ind", "sign", "size_mergesort", "skipn", "snd", "sneq0", "split", "sub_ge", "sub_gt", "sub_same",
    "subseq", "subset", "succneqN0", "suceqadd1", "sum", "sum_case", "sum_curry1", "sum_curry2",
    "sum_curry_uncurry1", "sum_curry_uncurry2", "sum_ind", "swap_prod", "swap_prod_invol", "tac_admit",
    "tac_all_hyps", "tac_apply", "tac_assume", "tac_assumption", "tac_change", "tac_compose", "tac_fail",
    "tac_first_hyp", "tac_focus", "tac_generalize", "tac_have", "tac_induction", "tac_nothing", "tac_orelse",
    "tac_print", "tac_refine", "tac_reflexivity", "tac_remove", "tac_repeat", "tac_rewrite", "tac_set",
    "tac_simplify", "tac_simplify_beta", "tac_solve", "tac_symmetry", "tac_times", "tac_try", "tac_why3",
    "tac_with_goal", "takennil", "tl", "topAnd", "topOr", "topeq", "topequiv", "topimply", "topneq",
    "topneqneg", "transport", "true", "trueeqistrue", "trueneqfalse", "undist_dist_pair", "undist_dist_prod",
    "undist_prod", "undup", "undup_first", "uniq", "univ", "univ_el", "unzip1", "unzip2", "val", "vcons",
    "vcst", "vnil", "vtl", "xH", "xI", "xO", "xorb", "xorbe", "xorbi1", "xorbi2"
  )
  private val packageNames = Set(
    "Auxiliary", "F", "False", "Formulae", "I", "NC", "O", "Proof", "Prop", "S", "Set", "Signature", "True",
    "Type", "_", "applyAllDefinitions", "bool", "encodedProof", "eq", "eq_refl", "h", "h1",
    "localNegatedConjecture", "nat"
  )
  val reserve: Set[String] = keywords ++ libraryNames ++ packageNames

  /** DK binders and numbered generated declarations must not capture user names. */
  def generatedName(name: String): Boolean =
    name.matches("(?:v|step)[0-9]+") ||
      name.matches("(?:int|rat|real)_[0-9_]+")

  def isReserved(name: String): Boolean = reserve(name) || generatedName(name)
}
