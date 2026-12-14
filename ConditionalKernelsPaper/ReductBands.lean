import ConditionalKernelsPaper.ReductFormula
import NakanoLattices.MeasureAlgebras.BooleanNakanoPositiveParts
import NakanoLattices.Stability.FiniteBandNorm
import NakanoLattices.Signatures.BooleanNakanoBalls

/-! Section 2.4. Computing the split formula on a band of constant
exponent, and defining the modular in the constant-exponent reduct. -/
namespace NakanoLattices.NormReduct
open BooleanNakanoSpace ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

def halfNorm (d : ℝ) := (1/2 : ℝ) ^ d⁻¹

theorem halfNorm_strict {r s : ℝ} (hr : 1 ≤ r) (h : r < s) : halfNorm r < halfNorm s :=
  Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
    (by simpa only [one_div] using one_div_lt_one_div_of_lt (zero_lt_one.trans_le hr) h)

variable {C : Type} [BooleanAlgebra C]
  {c : (ℕ → C) → C} {hc : ∀ f, IsLUB (range f) (c f)}
  {m : BooleanSigmaMeasureData C c} {p : BooleanNakanoExponent c hc}
local notation "X" => BooleanNakanoSpace m p
local notation "σ" => booleanScalarSupport c hc
local notation "Θ" => cutModular (m := m) (p := p)
local notation "R" => (standardBanachLatticeStructure (E := X)).toPrestructure

/-- On the d-band the two parts have d-th powers of their norms
summing to at most one. -/
theorem split_bound {d : ℝ} (hd : 1 ≤ d) (x : X) (hn : ‖x‖ = 1)
    (hs : σ x.scalar ≤ exponentLevel p d) (z : X) (hz : 0 ≤ z) (hzx : z ≤ x) :
    min ‖z‖ ‖x-z‖ ≤ halfNorm d := by
  have hx := hz.trans hzx
  have hsub : 0 ≤ x-z := sub_nonneg.mpr hzx
  have hband (v : X) (hv : 0 ≤ v) (hle : v ≤ x) : σ v.scalar ≤ exponentLevel p d := by
    apply le_trans _ hs
    rw [booleanScalarSupport_eq_abs_cut_zero, booleanScalarSupport_eq_abs_cut_zero,
      ← scalar_abs, ← scalar_abs, abs_of_nonneg hv, abs_of_nonneg hx]
    exact (scalar_le_iff.mpr hle) 0
  have hsum : Θ z + Θ (x-z) ≤ Θ x := by
    have h := booleanNakanoModular_add_ge c hc m z.scalar (x-z).scalar p.scalar
      (scalar_le_iff.mpr hz) (scalar_le_iff.mpr hsub)
    rw [← scalar_add, add_sub_cancel] at h
    exact h
  have hb : (Θ z + Θ (x-z)).toReal ≤ (Θ x).toReal := ENNReal.toReal_mono x.finite_modular.ne hsum
  rw [ENNReal.toReal_add (show Θ z ≠ ⊤ from z.finite_modular.ne)
    (show Θ (x-z) ≠ ⊤ from (x-z).finite_modular.ne),
    modular_eq_norm_rpow_of_support_le_exponentLevel z hd (hband z hz hzx),
    modular_eq_norm_rpow_of_support_le_exponentLevel (x-z) hd (hband _ hsub (sub_le_self x hz)),
    modular_eq_norm_rpow_of_support_le_exponentLevel x hd hs, hn, Real.one_rpow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by norm_num)] at hb
  have hd₀ := zero_lt_one.trans_le hd
  have hh : halfNorm d ^ d = 1/2 := Real.rpow_inv_rpow (by norm_num) hd₀.ne'
  have hp : 0 ≤ halfNorm d := Real.rpow_nonneg (by norm_num) _
  by_contra! h
  have h₁ := Real.rpow_lt_rpow hp (lt_min_iff.mp h).1 hd₀
  have h₂ := Real.rpow_lt_rpow hp (lt_min_iff.mp h).2 hd₀
  linarith

/-- In the singleton case a continuous connective of the normalized norm
gives the normalized modular on each ball. -/
def powerFormula (L : LanguageParameters) (d : ℝ) (hd : 1 ≤ d) (n : BallRadius) :
    Formula banachLatticeSignature (fun _ : Fin 1 => n) :=
  let F : TruthValue → TruthValue := fun x =>
    ⟨min 1 (((n : ℕ) * (x : ℝ)) ^ d / (modularBound L n : ℝ)),
      le_min zero_le_one (div_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) x.2.1) _)
        (NNReal.coe_nonneg _)), min_le_left _ _⟩
  have hF : Continuous F := by
    have h : Continuous (fun x : TruthValue => ((n : ℕ) * (x : ℝ)) ^ d) :=
      (Real.continuous_rpow_const (zero_le_one.trans hd)).comp (continuous_const.mul continuous_subtype_val)
    exact (continuous_const.min (h.div_const (modularBound L n : ℝ))).subtype_mk _
  .connective (Connective.ofContinuous (fun a : Fin 1 → TruthValue => F (a 0))
    (hF.comp (continuous_apply 0))) (fun _ => .predicate (.norm n) (fun _ => .variable (.ofIndex 0)))

theorem constant_modular_qf (L : LanguageParameters) (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
    (d : ℝ) (hd : 1 ≤ d) (h : exponentLevel p d = ⊤) (n : BallRadius) :
    (powerFormula L d hd n).IsQuantifierFree ∧
    ∀ x : ClosedBall X n, (powerFormula L d hd n).realize R (fun _ => x) =
      (originalBallStructure (m := m) L hp).predicateInterpretation (.modular n) (fun _ => x) := by
  refine ⟨.connective _ _ (fun _ => .predicate _ _), ?_⟩
  intro x
  apply Subtype.ext
  change min 1 (((n : ℕ) * (‖x.1‖ / (n : ℕ))) ^ d / (modularBound L n : ℝ)) =
    (Θ x.1).toReal / (modularBound L n : ℝ)
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.pos.ne'
  have he := modular_eq_norm_rpow_of_support_le_exponentLevel x.1 hd (by rw [h]; exact le_top)
  have he' : (Θ x.1).toReal = ‖x.1‖ ^ d := by rw [he, ENNReal.toReal_ofReal (by positivity)]
  rw [mul_div_cancel₀ _ hn, ← he', min_eq_right]
  exact (div_le_one (by exact_mod_cast modularBound_pos L n : (0:ℝ) < modularBound L n)).mpr
    (cutModular_toReal_le_modularBound L hp n x)

end
end NakanoLattices.NormReduct
