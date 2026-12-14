import ConditionalKernelsNondividing.PredicateCanonicalParameterEvaluation
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Globally continuous controls for predicate evaluation symbols. -/

namespace ContinuousLogic

open Filter
open scoped NNReal Topology

noncomputable section

namespace DistanceControl

private def ramp (δ : ℕ → ℝ≥0) (k : ℕ) (d : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) ^ k * min ((d : ℝ) / (δ k : ℝ)) 1

private theorem ramp_nonneg (δ : ℕ → ℝ≥0) (k : ℕ) (d : ℝ≥0) :
    0 ≤ ramp δ k d := by
  unfold ramp
  positivity

private theorem ramp_le_weight (δ : ℕ → ℝ≥0) (k : ℕ) (d : ℝ≥0) :
    ramp δ k d ≤ (1 / 2 : ℝ) ^ k := by
  unfold ramp
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (mul_one _)

/-- A distance control for outputs of diameter at most one admits a
globally continuous majorant. The geometric weights bound a series
of continuous ramps and guarantee uniform convergence. -/
theorem exists_continuous_majorant_unit (ω : DistanceControl) :
    ∃ η : DistanceControl, Continuous η.toFun ∧ ∀ d, min (ω d) 1 ≤ η d := by
  classical
  have hsmall (k : ℕ) :
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d < δ, ω d < (1 / 2 : ℝ≥0) ^ (k + 1) := by
    have h := ω.tendsto_zero.eventually_lt_const (show 0 < (1 / 2 : ℝ≥0) ^ (k + 1) by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨⟨δ, hδ.le⟩, hδ, fun d hd => hball ?_⟩
    change dist (d : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg d)]
    exact hd
  choose δ hδ hclose using hsmall
  have hweight : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum (d : ℝ≥0) : Summable (fun k => ramp δ k d) :=
    hweight.of_nonneg_of_le (fun k => ramp_nonneg δ k d) (fun k => ramp_le_weight δ k d)
  let φ : ℝ≥0 → ℝ := fun d => ∑' k, ramp δ k d
  have hφ : Continuous φ := by
    refine continuous_tsum (fun k => ?_) hweight (fun k d => ?_)
    · exact continuous_const.mul ((continuous_subtype_val.div_const (δ k : ℝ)).min continuous_const)
    ·
      rw [Real.norm_of_nonneg (ramp_nonneg δ k d)]
      exact ramp_le_weight δ k d
  let f : ℝ≥0 → ℝ≥0 := fun d => ⟨φ d, tsum_nonneg (fun k => ramp_nonneg δ k d)⟩
  have hf : Continuous f := hφ.subtype_mk _
  have hfzero : f 0 = 0 := by
    apply Subtype.ext
    simp [f, φ, ramp]
  let η : DistanceControl :=
    { toFun := f
      monotone' := by
        intro d e hde
        change φ d ≤ φ e
        apply (hsum d).tsum_le_tsum _ (hsum e)
        intro k
        unfold ramp
        exact mul_le_mul_of_nonneg_left (min_le_min
          (div_le_div_of_nonneg_right (by exact_mod_cast hde) (δ k).2) le_rfl) (by positivity)
      map_zero' := hfzero
      tendsto_zero' := by simpa only [hfzero] using hf.tendsto 0 }
  refine ⟨η, hf, fun d => ?_⟩
  let value := min (ω d) 1
  change value ≤ f d
  by_cases hv : value = 0
  · rw [hv]
    exact zero_le _
  have hex : ∃ k : ℕ, (1 / 2 : ℝ≥0) ^ (k + 1) < value := by
    obtain ⟨k, hk⟩ := ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ≥0)) (by norm_num)).eventually_lt_const (pos_of_ne_zero hv)).exists
    have hle : (1 / 2 : ℝ≥0) ^ (k + 1) ≤ (1 / 2 : ℝ≥0) ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    exact ⟨k, hle.trans_lt hk⟩
  let k := Nat.find hex
  have hcut : (1 / 2 : ℝ≥0) ^ (k + 1) < value := Nat.find_spec hex
  have hbound : value ≤ (1 / 2 : ℝ≥0) ^ k := by
    by_cases hk : k = 0
    · simpa only [hk, pow_zero] using (min_le_right (ω d) (1 : ℝ≥0))
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hlt : j < Nat.find hex := by simpa only [← show k = Nat.find hex from rfl, hj] using Nat.lt_succ_self j
      exact le_of_not_gt (fun h => Nat.find_min hex hlt (by simpa only [hj] using h))
  have hlarge : δ k ≤ d := le_of_not_gt fun hd =>
    (not_lt_of_ge (hcut.le.trans (min_le_left _ _))) (hclose k d hd)
  have hratio : 1 ≤ (d : ℝ) / (δ k : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hδ k)).mpr (by simpa only [one_mul] using
      (show (δ k : ℝ) ≤ (d : ℝ) by exact_mod_cast hlarge))
  have hterm : ramp δ k d = (1 / 2 : ℝ) ^ k := by
    simp [ramp, min_eq_right hratio]
  have hterm_le : ramp δ k d ≤ φ d := (hsum d).le_tsum k (fun j _ => ramp_nonneg δ j d)
  rw [hterm] at hterm_le
  apply NNReal.coe_le_coe.mp
  exact (show (value : ℝ) ≤ (1 / 2 : ℝ) ^ k by exact_mod_cast hbound).trans hterm_le

end DistanceControl

namespace PredicateCanonicalParameterSpace

universe u v w x z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L}

/-- A globally continuous control suitable for the evaluation symbol of
the completed predicate-parameter sort. -/
def evaluationSymbolControl (formulas : ℕ → ParameterizedFormula L Names Γ) : DistanceControl :=
  (evaluationControl formulas).exists_continuous_majorant_unit.choose

theorem evaluationSymbolControl_continuous (formulas : ℕ → ParameterizedFormula L Names Γ) :
    Continuous (evaluationSymbolControl formulas).toFun :=
  (evaluationControl formulas).exists_continuous_majorant_unit.choose_spec.1

theorem evaluationSymbolControl_controls_evaluate (formulas : ℕ → ParameterizedFormula L Names Γ) :
    (evaluationSymbolControl formulas).Controls
      (fun x : PredicateCanonicalParameterSpace formulas M × M.Assignment Γ => x.1.evaluate x.2) := by
  intro a b
  exact (le_min (evaluationControl_controls_evaluate formulas a b)
    (truthValue_nndist_le_one _ _)).trans
    ((evaluationControl formulas).exists_continuous_majorant_unit.choose_spec.2 _)

end PredicateCanonicalParameterSpace

end

end ContinuousLogic
