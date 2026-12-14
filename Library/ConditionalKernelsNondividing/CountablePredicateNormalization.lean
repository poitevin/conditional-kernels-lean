import ConditionalKernelsNondividing.CountablePredicateQuotient

/-! Normalize finite-prefix formulas to approximate a predicate uniformly at every code. -/

namespace ContinuousLogic.CountablePredicateQuotient

open Filter
open CountableDefinableMetricQuotient
  (RealContext Tuple prefixContext truncate prefixRenaming pullAssignment_prefixRenaming_truncate)
open DefinableMetricQuotient (prependRenamings pullAssignment_prependRenamings)
open scoped Topology

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {n : ℕ} {Ω : Context L n} {Γ : RealContext L}
  {M : Prestructure.{u, v, w, x} L}

/-- The geometric tail bound after stage k. -/
def normalizationBudget (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k / 2

/-- Raw approximants satisfying this error bound at a code retain their values at that code. -/
def rawApproximationError (k : ℕ) : ℝ := normalizationBudget k / 4

private def radius (k : ℕ) : ℝ := normalizationBudget k - normalizationBudget (k + 1)

private theorem budget_pos (k : ℕ) : 0 < normalizationBudget k := by
  unfold normalizationBudget
  positivity

theorem rawApproximationError_pos (k : ℕ) : 0 < rawApproximationError k :=
  div_pos (budget_pos k) (by norm_num)

private theorem budget_succ (k : ℕ) :
    normalizationBudget (k + 1) = normalizationBudget k / 2 := by
  simp only [normalizationBudget, pow_succ]
  ring

private theorem radius_nonneg (k : ℕ) : 0 ≤ radius k := by
  unfold radius
  rw [budget_succ]
  linarith [budget_pos k]

private theorem raw_errors_le_radius (k : ℕ) :
    rawApproximationError k + rawApproximationError (k + 1) ≤ radius k := by
  unfold rawApproximationError radius
  rw [budget_succ]
  linarith [budget_pos k]

private theorem budget_tendsto_zero : Tendsto normalizationBudget atTop (𝓝 0) := by
  simpa only [normalizationBudget, zero_div] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).div_const 2

private theorem budget_le_error (k : ℕ) :
    normalizationBudget k ≤ predicateApproximationError k / 2 := by
  have hk : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk
  rw [normalizationBudget, predicateApproximationError, div_pow, one_pow]
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hk') (by norm_num)

private def clamp (r : ℝ) (hr : 0 ≤ r) (a b : TruthValue) : TruthValue :=
  ⟨max ((a : ℝ) - r) (min ((a : ℝ) + r) (b : ℝ)),
    le_trans (le_min (add_nonneg a.2.1 hr) b.2.1) (le_max_right _ _),
    max_le (by linarith [a.2.2]) ((min_le_right _ _).trans b.2.2)⟩

private def clampConnective (r : ℝ) (hr : 0 ≤ r) : Connective 2 :=
  Connective.ofContinuous (fun v => clamp r hr (v 0) (v 1)) (by
    apply Continuous.subtype_mk
    have h₀ : Continuous (fun v : Fin 2 → TruthValue => (v 0 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have h₁ : Continuous (fun v : Fin 2 → TruthValue => (v 1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply 1)
    exact (h₀.sub continuous_const).max ((h₀.add continuous_const).min h₁))

private theorem dist_clamp_le (r : ℝ) (hr : 0 ≤ r) (a b : TruthValue) :
    dist (clamp r hr a b) a ≤ r := by
  change |max ((a : ℝ) - r) (min ((a : ℝ) + r) (b : ℝ)) - (a : ℝ)| ≤ r
  rw [abs_le]
  constructor
  · linarith [le_max_left ((a : ℝ) - r) (min ((a : ℝ) + r) (b : ℝ))]
  · linarith [max_le (by linarith : (a : ℝ) - r ≤ (a : ℝ) + r)
      (min_le_left ((a : ℝ) + r) (b : ℝ))]

private theorem clamp_eq_of_dist_le (r : ℝ) (hr : 0 ≤ r) (a b : TruthValue) (h : dist a b ≤ r) :
    clamp r hr a b = b := by
  change |(a : ℝ) - (b : ℝ)| ≤ r at h
  have h' := abs_le.mp h
  apply Subtype.ext
  change max ((a : ℝ) - r) (min ((a : ℝ) + r) (b : ℝ)) = (b : ℝ)
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Rename the parameters of a formula, keeping the object variables fixed. -/
def renameParameters {m l : ℕ} {D : Context L m} {E : Context L l} (ρ : Context.Renaming D E)
    (f : Formula L (Context.prepend (Context.sorts D) Ω)) :
    Formula L (Context.prepend (Context.sorts E) Ω) :=
  f.substitute fun v => .variable (prependRenamings _ D
    (fun v => (ρ v).inSortsPrepend (suffix := Ω)) Ω (fun v => v.prependSuffix (Context.sorts E)) v)

theorem realize_renameParameters {m l : ℕ} {D : Context L m} {E : Context L l} (ρ : Context.Renaming D E)
    (f : Formula L (Context.prepend (Context.sorts D) Ω)) (a : M.Assignment E) (b : M.Assignment Ω) :
    (renameParameters ρ f).realize M (Context.prependSortsAssignment M E a Ω b) =
      f.realize M (Context.prependSortsAssignment M D (Context.Renaming.pullAssignment ρ a) Ω b) := by
  let z := Context.prependSortsAssignment M E a Ω b
  let ra : Context.Renaming D (Context.prepend (Context.sorts E) Ω) :=
    fun v => (ρ v).inSortsPrepend (suffix := Ω)
  let rb : Context.Renaming Ω (Context.prepend (Context.sorts E) Ω) :=
    fun v => v.prependSuffix (Context.sorts E)
  have ha : Context.Renaming.pullAssignment ra z = Context.Renaming.pullAssignment ρ a := by
    funext j
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M E a Ω b (ρ (.ofIndex j))
  have hb : Context.Renaming.pullAssignment rb z = b := by
    funext j
    exact Context.Variable.lookup_prependSuffix_prependSortsAssignment M E a Ω b (.ofIndex j)
  simp only [renameParameters, Formula.realize_substitute, Term.realize_variable]
  apply congrArg (f.realize M)
  exact (pullAssignment_prependRenamings M z D ra Ω rb).trans
    (congrArg₂ (fun a' b' => Context.prependSortsAssignment M D a' Ω b') ha hb)

variable (F : Schema Γ Ω)

private def normalizedArity : ℕ → ℕ
  | 0 => F.arity 0
  | k + 1 => max (normalizedArity k) (F.arity (k + 1))

private def normalizedFormula :
    (k : ℕ) → Formula L (Context.prepend (Context.sorts (prefixContext Γ (normalizedArity F k))) Ω)
  | 0 => F.formulas 0
  | k + 1 => .connective (clampConnective (radius k) (radius_nonneg k))
      (Fin.cases
        (renameParameters (prefixRenaming (le_max_left (normalizedArity F k) (F.arity (k + 1))))
          (normalizedFormula k))
        (fun _ => renameParameters (prefixRenaming (le_max_right (normalizedArity F k) (F.arity (k + 1))))
          (F.formulas (k + 1))))

/-- Clip each new formula to a shrinking interval around the preceding normalized formula. -/
def normalize : Schema Γ Ω where
  arity := normalizedArity F
  formulas := normalizedFormula F

private theorem stageValue_normalize_zero (a : Tuple Γ M) (b : M.Assignment Ω) :
    stageValue (normalize F) M 0 a b = stageValue F M 0 a b := rfl

private theorem stageValue_normalize_succ (k : ℕ) (a : Tuple Γ M) (b : M.Assignment Ω) :
    stageValue (normalize F) M (k + 1) a b =
      clamp (radius k) (radius_nonneg k) (stageValue (normalize F) M k a b)
        (stageValue F M (k + 1) a b) := by
  unfold stageValue
  simp only [normalize, normalizedFormula, Formula.realize, clampConnective,
    Connective.ofContinuous_apply, Fin.cases_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
    Fin.cases_succ, realize_renameParameters, normalizedArity, pullAssignment_prefixRenaming_truncate]

private theorem dist_normalized_stages (a : Tuple Γ M) (b : M.Assignment Ω) {k l : ℕ} (h : k ≤ l) :
    dist (stageValue (normalize F) M k a b) (stageValue (normalize F) M l a b) ≤
      normalizationBudget k - normalizationBudget l := by
  induction h with
  | refl => simp
  | @step l _ ih =>
    have hstep : dist (stageValue (normalize F) M l a b) (stageValue (normalize F) M (l + 1) a b) ≤
        radius l := by
      rw [dist_comm, stageValue_normalize_succ]
      exact dist_clamp_le _ _ _ _
    have htri := dist_triangle (stageValue (normalize F) M k a b)
      (stageValue (normalize F) M l a b) (stageValue (normalize F) M (l + 1) a b)
    unfold radius at hstep
    linarith

private theorem cauchySeq_normalize (a : Tuple Γ M) (b : M.Assignment Ω) :
    CauchySeq (fun k => stageValue (normalize F) M k a b) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.1 (budget_tendsto_zero.eventually_lt_const hε)
  refine ⟨k, fun i hi j hj => ?_⟩
  rcases le_total i j with hij | hji
  · have h := dist_normalized_stages F a b hij
    linarith [hk i hi, budget_pos j]
  · rw [dist_comm]
    have h := dist_normalized_stages F a b hji
    linarith [hk j hj, budget_pos i]

/-- The limit of the normalized formulas, defined for every parameter code. -/
def normalizedPredicates (M : Prestructure.{u, v, w, x} L) : Predicates Γ Ω M :=
  fun a b => Classical.choose (cauchySeq_tendsto_of_complete (cauchySeq_normalize F a b))

theorem tendsto_normalizedPredicates (a : Tuple Γ M) (b : M.Assignment Ω) :
    Tendsto (fun k => stageValue (normalize F) M k a b) atTop (𝓝 (normalizedPredicates F M a b)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (cauchySeq_normalize F a b))

/-- The normalized formulas approximate their predicate family uniformly at the quotient rate. -/
theorem normalize_approximates : Approximates (normalize F) (normalizedPredicates F M) := by
  intro k a b
  refine le_trans (le_of_tendsto (tendsto_const_nhds.dist (tendsto_normalizedPredicates F a b)) ?_)
    (budget_le_error k)
  filter_upwards [eventually_ge_atTop k] with l hl
  exact (dist_normalized_stages F a b hl).trans (sub_le_self _ (budget_pos l).le)

/-- At a code with sufficiently accurate raw stages, clipping leaves every stage value intact. -/
theorem stageValue_normalize_eq_of_dist_le (a : Tuple Γ M) (b : M.Assignment Ω) (q : TruthValue)
    (h : ∀ k, dist (stageValue F M k a b) q ≤ rawApproximationError k) (k : ℕ) :
    stageValue (normalize F) M k a b = stageValue F M k a b := by
  induction k with
  | zero => exact stageValue_normalize_zero F a b
  | succ k ih =>
    rw [stageValue_normalize_succ, ih]
    apply clamp_eq_of_dist_le
    exact (dist_triangle _ q _).trans ((add_le_add (h k) (by rw [dist_comm]; exact h (k + 1))).trans
      (raw_errors_le_radius k))

/-- At a code whose raw formulas rapidly approximate a value, normalization has that same limit. -/
theorem normalizedPredicates_eq_of_dist_le (a : Tuple Γ M) (b : M.Assignment Ω) (q : TruthValue)
    (h : ∀ k, dist (stageValue F M k a b) q ≤ rawApproximationError k) :
    normalizedPredicates F M a b = q := by
  apply tendsto_nhds_unique (tendsto_normalizedPredicates F a b)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto rawApproximationError atTop (𝓝 0) := by
    simpa only [rawApproximationError, zero_div] using budget_tendsto_zero.div_const 4
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
  refine ⟨k, fun l hl => ?_⟩
  rw [stageValue_normalize_eq_of_dist_le F a b q h l]
  exact (h l).trans_lt (hk l hl)

end

end ContinuousLogic.CountablePredicateQuotient
