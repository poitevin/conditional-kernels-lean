import ConditionalKernelsNondividing.CountableDefinableMetricQuotientTransport
import ConditionalKernelsNondividing.FiniteCodeQuantification
import ConditionalKernelsNondividing.PredicateCanonicalParameterSymbolControl

/-! Finite-prefix evaluations of completed countable quotient profiles. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open Set Filter
open DefinableMetricQuotient (prependRenamings pullAssignment_prependRenamings mapAssignment_prependSortsAssignment)
open scoped NNReal Topology UniformConvergence

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {Γ : RealContext L} {M : Prestructure.{u, v, w, x} L}

/-- Countable tuples extending a given finite prefix. -/
abbrev PrefixFiber {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :=
  {c : Tuple Γ M // truncate n c = b}

instance {n : ℕ} (b : M.Assignment (prefixContext Γ n)) : Nonempty (PrefixFiber b) :=
  ⟨⟨extendPrefix b, truncate_extendPrefix b⟩⟩

variable {δ : DistancePredicate Γ M}

/-- Evaluate a completed distance profile on a prefix by taking the infimum over its completions. -/
def prefixEvaluation {n : ℕ} (q : ProfileSpace M δ) (b : M.Assignment (prefixContext Γ n)) : TruthValue :=
  ⨅ c : PrefixFiber b, UniformFun.toFun q.1 c.1

theorem prefixEvaluation_profileCode (a : Tuple Γ M) {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    prefixEvaluation (profileCode M δ a) b = ⨅ c : PrefixFiber b, δ a c.1 :=
  rfl

/-- Finite-prefix evaluation is nonexpansive in the completed profile. -/
theorem dist_prefixEvaluation_le {n : ℕ} (q r : ProfileSpace M δ) (b : M.Assignment (prefixContext Γ n)) :
    dist (prefixEvaluation q b) (prefixEvaluation r b) ≤ dist q r := by
  apply abs_coe_iInf_sub_coe_iInf_le
  intro c
  exact (UniformFun.dist_le (f := q.1) (g := r.1) dist_nonneg).mp le_rfl c.1

/-- View all evaluations on prefixes of length `n` as one real predicate. -/
def prefixProfile (n : ℕ) (q : ProfileSpace M δ) : M.Assignment (prefixContext Γ n) →ᵤ TruthValue :=
  UniformFun.ofFun (prefixEvaluation q)

theorem dist_prefixProfile_le (n : ℕ) (q r : ProfileSpace M δ) :
    dist (prefixProfile n q) (prefixProfile n r) ≤ dist q r := by
  exact (UniformFun.dist_le dist_nonneg).mpr (dist_prefixEvaluation_le q r)

theorem continuous_prefixProfile (n : ℕ) : Continuous (prefixProfile (M := M) (δ := δ) n) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun q r => by
    simpa only [NNReal.coe_one, one_mul] using dist_prefixProfile_le n q r).continuous

/-- A prefix that contains the coordinates of one stage recovers evaluation to within twice its error. -/
theorem dist_prefixEvaluation_truncate_le {F : Schema Γ} (h : Approximates F δ) (hδ : IsPseudometric M δ)
    (k : ℕ) (q : ProfileSpace M δ) (a : Tuple Γ M) :
    dist (prefixEvaluation q (truncate (F.arity k) a)) (UniformFun.toFun q.1 a) ≤
      2 * predicateApproximationError k := by
  let b := truncate (F.arity k) a
  have hb (c : PrefixFiber b) :
      |((UniformFun.toFun q.1 c.1 : TruthValue) : ℝ) - ((UniformFun.toFun q.1 a : TruthValue) : ℝ)| ≤
        2 * predicateApproximationError k := by
    rw [hδ.evaluate_eq_dist_profileCode, hδ.evaluate_eq_dist_profileCode]
    exact (dist_dist_dist_le_right q (profileCode M δ c.1) (profileCode M δ a)).trans
      (hδ.dist_profileCode_le_of_truncate_eq h k c.2)
  have he := abs_coe_iInf_sub_coe_iInf_le
    (fun c : PrefixFiber b => UniformFun.toFun q.1 c.1) (fun _ => UniformFun.toFun q.1 a) hb
  simpa only [iInf_const] using he

/-- The finite-prefix evaluations jointly separate points of the completed quotient. -/
theorem eq_of_prefixEvaluation_eq {F : Schema Γ} (h : Approximates F δ) (hδ : IsPseudometric M δ)
    {q r : ProfileSpace M δ}
    (he : ∀ n (b : M.Assignment (prefixContext Γ n)), prefixEvaluation q b = prefixEvaluation r b) :
    q = r := by
  have ht (p : ProfileSpace M δ) (a : Tuple Γ M) :
      Tendsto (fun k => prefixEvaluation p (truncate (F.arity k) a)) atTop (𝓝 (UniformFun.toFun p.1 a)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have herr : Tendsto (fun k => 2 * predicateApproximationError k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto predicateApproximationError atTop (𝓝 0)).const_mul (2 : ℝ)
    exact (herr.eventually_lt_const hε).mono fun k hk => (dist_prefixEvaluation_truncate_le h hδ k p a).trans_lt hk
  apply Subtype.ext
  apply UniformFun.toFun.injective
  funext a
  exact tendsto_nhds_unique (ht q a) ((ht r a).congr fun k => (he _ _).symm)

private def replacePrefix {n : ℕ} (b : M.Assignment (prefixContext Γ n)) (c : Tuple Γ M) : Tuple Γ M :=
  fun j => if hj : j < n then b ⟨j, hj⟩ else c j

private theorem truncate_replacePrefix {n : ℕ} (b : M.Assignment (prefixContext Γ n)) (c : Tuple Γ M) :
    truncate n (replacePrefix b c) = b := by
  funext j
  exact dif_pos j.isLt

private def mergePrefix {n m : ℕ} (b : M.Assignment (prefixContext Γ n))
    (c : M.Assignment (prefixContext Γ m)) : M.Assignment (prefixContext Γ m) :=
  fun j => if hj : j.val < n then b ⟨j.val, hj⟩ else c j

private theorem truncate_replacePrefix_extendPrefix {n m : ℕ} (b : M.Assignment (prefixContext Γ n))
    (c : M.Assignment (prefixContext Γ m)) :
    truncate m (replacePrefix b (extendPrefix c)) = mergePrefix b c := by
  funext ⟨j, hj⟩
  by_cases hn : j < n
  · simp only [truncate, replacePrefix, mergePrefix, dif_pos hn]
  · simp only [truncate, replacePrefix, mergePrefix, extendPrefix, dif_neg hn, dif_pos hj]

private theorem mergePrefix_truncate {n m : ℕ} (b : M.Assignment (prefixContext Γ n))
    (c : PrefixFiber b) : mergePrefix b (truncate m c.1) = truncate m c.1 := by
  funext j
  by_cases hj : j.val < n
  · rw [show mergePrefix b (truncate m c.1) j = b ⟨j.val, hj⟩ from dif_pos hj]
    exact (congrFun c.2 ⟨j.val, hj⟩).symm
  · exact dif_neg hj

private abbrev prefixPairContext (Γ : RealContext L) (m n : ℕ) :=
  Context.prepend (Context.sorts (prefixContext Γ m)) (prefixContext Γ n)

private abbrev prefixBodyContext (Γ : RealContext L) (m n : ℕ) :=
  Context.prepend (Context.sorts (prefixContext Γ m)) (prefixPairContext Γ m n)

private def prefixLeftRenaming (Γ : RealContext L) (m n : ℕ) :
    Context.Renaming (prefixContext Γ m) (prefixBodyContext Γ m n) :=
  fun v => (v.inSortsPrepend (suffix := prefixContext Γ n)).prependSuffix (Context.sorts (prefixContext Γ m))

private def prefixRightRenaming (Γ : RealContext L) (m n : ℕ) :
    Context.Renaming (prefixContext Γ m) (prefixBodyContext Γ m n)
  | _, .ofIndex j =>
    if hj : j.val < n then
      (((Context.Variable.ofIndex (Γ := prefixContext Γ n) ⟨j.val, hj⟩).prependSuffix
        (Context.sorts (prefixContext Γ m))).prependSuffix (Context.sorts (prefixContext Γ m)))
    else (Context.Variable.ofIndex (Γ := prefixContext Γ m) j).inSortsPrepend

private def prefixBodyAssignment {m n : ℕ} (a c : M.Assignment (prefixContext Γ m))
    (b : M.Assignment (prefixContext Γ n)) : M.Assignment (prefixBodyContext Γ m n) :=
  Context.prependSortsAssignment M (prefixContext Γ m) c (prefixPairContext Γ m n)
    (Context.prependSortsAssignment M (prefixContext Γ m) a (prefixContext Γ n) b)

private theorem pullAssignment_prefixLeftRenaming {m n : ℕ} (a c : M.Assignment (prefixContext Γ m))
    (b : M.Assignment (prefixContext Γ n)) :
    Context.Renaming.pullAssignment (prefixLeftRenaming Γ m n) (prefixBodyAssignment a c b) = a := by
  funext j
  let v := (Context.Variable.ofIndex (Γ := prefixContext Γ m) j).inSortsPrepend (suffix := prefixContext Γ n)
  exact (Context.Variable.lookup_prependSuffix_prependSortsAssignment M (prefixContext Γ m) c
    (prefixPairContext Γ m n) (Context.prependSortsAssignment M (prefixContext Γ m) a (prefixContext Γ n) b) v).trans
      (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M
        (prefixContext Γ m) a (prefixContext Γ n) b (.ofIndex j))

private theorem pullAssignment_prefixRightRenaming {m n : ℕ} (a c : M.Assignment (prefixContext Γ m))
    (b : M.Assignment (prefixContext Γ n)) :
    Context.Renaming.pullAssignment (prefixRightRenaming Γ m n) (prefixBodyAssignment a c b) = mergePrefix b c := by
  funext j
  let ab := Context.prependSortsAssignment M (prefixContext Γ m) a (prefixContext Γ n) b
  change Context.Variable.lookup (prefixBodyAssignment a c b) (prefixRightRenaming Γ m n (.ofIndex j)) = _
  by_cases hj : j.val < n
  · simp only [prefixRightRenaming, mergePrefix, dif_pos hj]
    let v : Context.Variable (prefixContext Γ n) (Γ j.val) := .ofIndex ⟨j.val, hj⟩
    exact (Context.Variable.lookup_prependSuffix_prependSortsAssignment M (prefixContext Γ m) c
      (prefixPairContext Γ m n) ab (v.prependSuffix (Context.sorts (prefixContext Γ m)))).trans
        (Context.Variable.lookup_prependSuffix_prependSortsAssignment M
          (prefixContext Γ m) a (prefixContext Γ n) b v)
  · simp only [prefixRightRenaming, mergePrefix, dif_neg hj]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M
      (prefixContext Γ m) c (prefixPairContext Γ m n) ab (.ofIndex j)

private def prefixBody {m n : ℕ} (f : Formula L (Context.double (prefixContext Γ m))) :
    Formula L (prefixBodyContext Γ m n) :=
  f.substitute fun v => .variable (prependRenamings (prefixBodyContext Γ m n) (prefixContext Γ m)
    (prefixLeftRenaming Γ m n) (prefixContext Γ m) (prefixRightRenaming Γ m n) v)

private theorem realize_prefixBody {m n : ℕ} (f : Formula L (Context.double (prefixContext Γ m)))
    (a c : M.Assignment (prefixContext Γ m)) (b : M.Assignment (prefixContext Γ n)) :
    (prefixBody f).realize M (prefixBodyAssignment a c b) =
      f.realize M (Context.doubleAssignment M (prefixContext Γ m) a (mergePrefix b c)) := by
  simp only [prefixBody, Formula.realize_substitute, Term.realize_variable]
  apply congrArg (f.realize M)
  exact (pullAssignment_prependRenamings M (prefixBodyAssignment a c b) (prefixContext Γ m)
    (prefixLeftRenaming Γ m n) (prefixContext Γ m) (prefixRightRenaming Γ m n)).trans
      (congrArg₂ (Context.doubleAssignment M (prefixContext Γ m))
        (pullAssignment_prefixLeftRenaming a c b) (pullAssignment_prefixRightRenaming a c b))

/-- Bind the unspecified second-tuple coordinates of a finite approximating formula. -/
def prefixFormula {m : ℕ} (n : ℕ) (f : Formula L (Context.double (prefixContext Γ m))) :
    Formula L (prefixPairContext Γ m n) :=
  (prefixBody f).iInfList (Context.sorts (prefixContext Γ m)) (prefixPairContext Γ m n)

theorem realize_prefixFormula {m n : ℕ} (f : Formula L (Context.double (prefixContext Γ m)))
    (a : M.Assignment (prefixContext Γ m)) (b : M.Assignment (prefixContext Γ n)) :
    (prefixFormula n f).realize M (Context.prependSortsAssignment M (prefixContext Γ m) a (prefixContext Γ n) b) =
      ⨅ c : PrefixFiber b, f.realize M (Context.doubleAssignment M (prefixContext Γ m) a (truncate m c.1)) := by
  rw [prefixFormula, Formula.realize_iInfList]
  have he (c : M.Assignment (prefixContext Γ m)) :
      (prefixBody f).realize M (prefixBodyAssignment a c b) =
        f.realize M (Context.doubleAssignment M (prefixContext Γ m) a (mergePrefix b c)) :=
    realize_prefixBody f a c b
  change (⨅ c : M.Assignment (prefixContext Γ m), (prefixBody f).realize M (prefixBodyAssignment a c b)) = _
  simp only [he]
  apply le_antisymm
  · apply le_iInf
    intro c
    exact iInf_le_of_le (truncate m c.1) (by rw [mergePrefix_truncate])
  · apply le_iInf
    intro c
    let d : PrefixFiber b := ⟨replacePrefix b (extendPrefix c), truncate_replacePrefix b _⟩
    exact iInf_le_of_le d (by rw [show truncate m d.1 = mergePrefix b c from truncate_replacePrefix_extendPrefix b c])

variable (F : Schema Γ)

/-- Taking the infimum over a prefix fiber preserves the stage's uniform error. -/
theorem dist_prefixFormula_prefixEvaluation_le (h : Approximates F δ)
    (k : ℕ) (a : Tuple Γ M) {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    dist ((prefixFormula n (F.formulas k)).realize M
      (Context.prependSortsAssignment M (prefixContext Γ (F.arity k)) (truncate (F.arity k) a)
        (prefixContext Γ n) b)) (prefixEvaluation (profileCode M δ a) b) ≤ predicateApproximationError k := by
  rw [realize_prefixFormula, prefixEvaluation_profileCode]
  apply abs_coe_iInf_sub_coe_iInf_le
  exact fun c => h k a c.1

private theorem tendsto_prefixFormula (h : Approximates F δ) (a : Tuple Γ M)
    {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    Tendsto (fun k => (prefixFormula n (F.formulas k)).realize M
      (Context.prependSortsAssignment M (prefixContext Γ (F.arity k)) (truncate (F.arity k) a)
        (prefixContext Γ n) b)) atTop (𝓝 (prefixEvaluation (profileCode M δ a) b)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have herr : Tendsto predicateApproximationError atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact (herr.eventually_lt_const hε).mono fun k hk =>
    (dist_prefixFormula_prefixEvaluation_le F h k a b).trans_lt hk

variable {N : Prestructure.{u, v, w, y} L}

private theorem prefixFormula_mapTuple (e : ElementaryEmbedding M N) (k : ℕ) (a : Tuple Γ M)
    {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    (prefixFormula n (F.formulas k)).realize N
      (Context.prependSortsAssignment N (prefixContext Γ (F.arity k)) (truncate (F.arity k) (mapTuple e.toEmbedding a))
        (prefixContext Γ n) (e.toEmbedding.mapAssignment b)) =
    (prefixFormula n (F.formulas k)).realize M
      (Context.prependSortsAssignment M (prefixContext Γ (F.arity k)) (truncate (F.arity k) a)
        (prefixContext Γ n) b) := by
  change (prefixFormula n (F.formulas k)).realize N
    (Context.prependSortsAssignment N (prefixContext Γ (F.arity k))
      (e.toEmbedding.mapAssignment (truncate (F.arity k) a)) (prefixContext Γ n) (e.toEmbedding.mapAssignment b)) = _
  rw [← mapAssignment_prependSortsAssignment e]
  exact (e.map_formula _ _).symm

private theorem continuous_prefixEvaluation {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    Continuous (fun q : ProfileSpace M δ => prefixEvaluation q b) :=
  (UniformFun.lipschitzWith_eval b).continuous.comp (continuous_prefixProfile n)

/-- Elementary transport preserves evaluation on every transported finite prefix. -/
theorem prefixEvaluation_mapProfile (h : Approximates F δ) (hδ : IsPseudometric M δ)
    (e : ElementaryEmbedding M N) (q : ProfileSpace M δ) {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    prefixEvaluation (hδ.mapProfile F h e q) (e.toEmbedding.mapAssignment b) = prefixEvaluation q b := by
  have htarget : Continuous ((fun r => prefixEvaluation r (e.toEmbedding.mapAssignment b)) ∘ hδ.mapProfile F h e) :=
    (continuous_prefixEvaluation _).comp (hδ.isometry_mapProfile F h e).continuous
  have hsource : Continuous (fun r : ProfileSpace M δ => prefixEvaluation r b) := continuous_prefixEvaluation b
  apply congrFun ((denseRange_profileCode M δ).equalizer htarget hsource ?_) q
  funext a
  simp only [Function.comp_apply, IsPseudometric.mapProfile_profileCode]
  exact tendsto_nhds_unique (tendsto_prefixFormula F (Approximates.extend F h e)
    (mapTuple e.toEmbedding a) (e.toEmbedding.mapAssignment b))
    ((tendsto_prefixFormula F h a b).congr (fun k => (prefixFormula_mapTuple F e k a b).symm))

/-- A parameter name records a variable of one of the finite prefixes of the countable context. -/
abbrev PrefixParameters (Γ : RealContext L) (s : L.SortType) :=
  Σ m : ℕ, Context.Variable (prefixContext Γ m) s

private def prefixParameterSources {n : ℕ} :
    {m : ℕ} → (head : Context L m) → (∀ j, PrefixParameters Γ (head j)) →
    ∀ j, TupleVariableSource (prefixContext Γ n) (PrefixParameters Γ)
      (Context.prepend (Context.sorts head) (prefixContext Γ n) j)
  | 0, _, _ => fun j => .variable (.ofIndex j)
  | m + 1, head, names =>
    Fin.cons (.parameter (names 0))
      (prefixParameterSources (fun j : Fin m => head j.succ) (fun j => names j.succ))

private def interpretPrefixParameters (a : Tuple Γ M) : ∀ s, PrefixParameters Γ s → M.Carrier s :=
  fun _ p => p.2.lookup (truncate p.1 a)

private theorem realize_prefixParameterSources (a : Tuple Γ M) {n : ℕ} (b : M.Assignment (prefixContext Γ n)) :
    {m : ℕ} → (head : Context L m) → (names : ∀ j, PrefixParameters Γ (head j)) →
    (fun j => (prefixParameterSources head names j).value M (interpretPrefixParameters a) b) =
      Context.prependSortsAssignment M head (fun j => interpretPrefixParameters a (head j) (names j))
        (prefixContext Γ n) b
  | 0, _, _ => rfl
  | m + 1, head, names => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (realize_prefixParameterSources a b (fun i : Fin m => head i.succ) (fun i => names i.succ)) j

/-- Treat the first tuple of each prefix evaluation formula as its real parameters. -/
def prefixEvaluationFormulas (n k : ℕ) : ParameterizedFormula L (PrefixParameters Γ) (prefixContext Γ n) where
  formulaArity := n + (Context.sorts (prefixContext Γ (F.arity k))).length
  formulaDomain := prefixPairContext Γ (F.arity k) n
  source := prefixParameterSources (prefixContext Γ (F.arity k)) (fun j => ⟨F.arity k, .ofIndex j⟩)
  formula := prefixFormula n (F.formulas k)

private theorem value_prefixEvaluationFormulas (n k : ℕ) (a : Tuple Γ M) (b : M.Assignment (prefixContext Γ n)) :
    (prefixEvaluationFormulas F n k).value M (interpretPrefixParameters a) b =
      (prefixFormula n (F.formulas k)).realize M
        (Context.prependSortsAssignment M (prefixContext Γ (F.arity k)) (truncate (F.arity k) a)
          (prefixContext Γ n) b) :=
  congrArg ((prefixFormula n (F.formulas k)).realize M)
    (realize_prefixParameterSources a b (prefixContext Γ (F.arity k)) (fun j => ⟨F.arity k, .ofIndex j⟩))

private theorem prefixProfile_mem_codedPredicates (h : Approximates F δ) (n : ℕ) (a : Tuple Γ M) :
    prefixProfile n (profileCode M δ a) ∈ codedPredicates (prefixEvaluationFormulas F n) M := by
  intro k
  refine ⟨interpretPrefixParameters a, (UniformFun.dist_le (predicateApproximationError_pos k).le).mpr ?_⟩
  intro b
  change dist ((prefixEvaluationFormulas F n k).value M (interpretPrefixParameters a) b)
    (prefixEvaluation (profileCode M δ a) b) ≤ _
  rw [value_prefixEvaluationFormulas]
  exact dist_prefixFormula_prefixEvaluation_le F h k a b

/-- Each finite-prefix evaluation profile is a completed predicate parameter for the same formulas. -/
def prefixParameter (h : Approximates F δ) (n : ℕ) (q : ProfileSpace M δ) :
    PredicateCanonicalParameterSpace (prefixEvaluationFormulas F n) M :=
  ⟨prefixProfile n q, (denseRange_profileCode M δ).induction_on q
    (isClosed_closure.preimage (continuous_prefixProfile n)) (fun a =>
      subset_closure (prefixProfile_mem_codedPredicates F h n a))⟩

/-- Finite-prefix evaluation has a common continuous modulus in the quotient and real arguments. -/
theorem nndist_prefixEvaluation_le_control (h : Approximates F δ) (n : ℕ)
    (q r : ProfileSpace M δ) (b c : M.Assignment (prefixContext Γ n)) :
    nndist (prefixEvaluation q b) (prefixEvaluation r c) ≤
      (PredicateCanonicalParameterSpace.evaluationSymbolControl (prefixEvaluationFormulas F n))
        (max (nndist q r) (nndist b c)) := by
  let formulas := prefixEvaluationFormulas F n
  let p := prefixParameter F h n q
  let s := prefixParameter F h n r
  have hd : nndist (p, b) (s, c) ≤ max (nndist q r) (nndist b c) := by
    apply NNReal.coe_le_coe.mp
    change dist (p, b) (s, c) ≤ ((max (nndist q r) (nndist b c) : ℝ≥0) : ℝ)
    rw [Prod.dist_eq, NNReal.coe_max]
    exact max_le_max (dist_prefixProfile_le n q r) le_rfl
  exact (PredicateCanonicalParameterSpace.evaluationSymbolControl_controls_evaluate formulas (p, b) (s, c)).trans
    ((PredicateCanonicalParameterSpace.evaluationSymbolControl formulas).monotone hd)

end

end ContinuousLogic.CountableDefinableMetricQuotient
