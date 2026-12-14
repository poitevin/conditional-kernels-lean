import Nakano.Analysis.LuxemburgNorm
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.ENNReal.Inv

/-! The literal positive-dyadic supremum formula for the Luxemburg norm,
including the zero vector's infinite supremum. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

/-- The manuscript's positive dyadics: m/2^k with m at least one. -/
def IsPositiveDyadic (d : ℝ) : Prop :=
  ∃ m k : ℕ, 0 < m ∧ d = (m : ℝ) / (2 : ℝ) ^ k

theorem IsPositiveDyadic.pos {d : ℝ} (hd : IsPositiveDyadic d) : 0 < d := by
  obtain ⟨m, k, hm, rfl⟩ := hd
  exact div_pos (Nat.cast_pos.mpr hm) (pow_pos (by norm_num) k)

/-- Positive dyadics are dense in the positive half-line, with a strict
upper bound as needed for approximating an admissible scale. -/
theorem exists_positiveDyadic_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ d, IsPositiveDyadic d ∧ a < d ∧ d < b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (by norm_num : (1 : ℝ) < 2)
  have hpow : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hgap : 1 / (2 : ℝ) ^ k < b - a := by
    apply (div_lt_iff₀ hpow).mpr
    have h := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
    nlinarith
  let m : ℕ := Nat.floor (a * (2 : ℝ) ^ k) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlo : a * (2 : ℝ) ^ k < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a * (2 : ℝ) ^ k)
  have hup : (m : ℝ) ≤ a * (2 : ℝ) ^ k + 1 := by
    have hfloor := Nat.floor_le (mul_nonneg ha hpow.le)
    dsimp only [m]
    push_cast
    linarith
  refine ⟨(m : ℝ) / (2 : ℝ) ^ k, ⟨m, k, hm, rfl⟩,
    (lt_div_iff₀ hpow).mpr hlo, ?_⟩
  have hle : (m : ℝ) / (2 : ℝ) ^ k ≤ a + 1 / (2 : ℝ) ^ k := by
    apply (div_le_iff₀ hpow).mpr
    field_simp
    nlinarith
  linarith

/-- Positive dyadic tests of a modular sublevel recover the reciprocal norm
from the unit-ball identity alone. The supremum is infinite at zero. -/
theorem sSup_positiveDyadic_sublevels {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : E → ℝ≥0∞) (hunit : ∀ x, ‖x‖ ≤ 1 ↔ Θ x ≤ 1) (f : E) :
    sSup (ENNReal.ofReal '' {c : ℝ | IsPositiveDyadic c ∧ Θ (c • f) ≤ 1}) =
      (ENNReal.ofReal ‖f‖)⁻¹ := by
  have hadmissible {c : ℝ} (hc : 0 ≤ c) : Θ (c • f) ≤ 1 ↔ c * ‖f‖ ≤ 1 := by
    rw [← hunit, norm_smul, Real.norm_of_nonneg hc]
  by_cases hf : f = 0
  · rw [hf, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]
    apply sSup_eq_of_forall_le_of_forall_lt_exists_gt
    · intro _ _
      exact le_top
    · intro a ha
      obtain ⟨m, hm⟩ := exists_nat_gt a.toReal
      have hmpos : 0 < m := by
        exact_mod_cast (ENNReal.toReal_nonneg.trans_lt hm)
      refine ⟨ENNReal.ofReal (m : ℝ), ?_, (ENNReal.lt_ofReal_iff_toReal_lt ha.ne).mpr hm⟩
      refine ⟨(m : ℝ), ⟨⟨m, 0, hmpos, by simp⟩, ?_⟩, rfl⟩
      exact (hunit _).mp (by simp)
  · have hnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
    rw [← ENNReal.ofReal_inv_of_pos hnorm]
    apply sSup_eq_of_forall_le_of_forall_lt_exists_gt
    · rintro _ ⟨c, ⟨hc, hmod⟩, rfl⟩
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div]
      exact (le_div_iff₀ hnorm).mpr ((hadmissible hc.pos.le).mp hmod)
    · intro a ha
      have hatop : a ≠ ∞ := (ha.trans ENNReal.ofReal_lt_top).ne
      have hlt : a.toReal < ‖f‖⁻¹ := (ENNReal.lt_ofReal_iff_toReal_lt hatop).mp ha
      obtain ⟨c, hc, hac, hcnorm⟩ := exists_positiveDyadic_between ENNReal.toReal_nonneg hlt
      refine ⟨ENNReal.ofReal c, ?_, (ENNReal.lt_ofReal_iff_toReal_lt hatop).mpr hac⟩
      refine ⟨c, ⟨hc, (hadmissible hc.pos.le).mpr ?_⟩, rfl⟩
      exact (le_div_iff₀ hnorm).mp (by simpa only [one_div] using hcnorm.le)

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Modular admissibility at a nonnegative scale is exactly the norm
inequality c*norm(f) at most one. -/
theorem modular_smul_le_one_iff_norm_mul_le_one (f : p.Space μ) {c : ℝ} (hc : 0 ≤ c) :
    p.modular μ (c • f : p.Space μ).1 ≤ 1 ↔ c * ‖f‖ ≤ 1 := by
  rw [← p.luxemburgGauge_le_one_iff_modular_le_one μ (c • f),
    ← Exponent.Space.norm_eq_luxemburgGauge, norm_smul, Real.norm_of_nonneg hc]

/-- The admissible positive dyadic scales, embedded in the extended
nonnegative reals so their supremum can be infinite. -/
def dyadicModularScales (f : p.Space μ) : Set ℝ≥0∞ :=
  ENNReal.ofReal '' {c : ℝ | IsPositiveDyadic c ∧ p.modular μ (c • f : p.Space μ).1 ≤ 1}

private theorem sSup_dyadicModularScales_eq_inv_norm (f : p.Space μ) :
    sSup (dyadicModularScales f) = (ENNReal.ofReal ‖f‖)⁻¹ :=
  sSup_positiveDyadic_sublevels (fun x : p.Space μ => p.modular μ x.1)
    (fun x => by
      rw [Exponent.Space.norm_eq_luxemburgGauge]
      exact p.luxemburgGauge_le_one_iff_modular_le_one μ x) f

theorem sSup_dyadicModularScales_zero :
    sSup (dyadicModularScales (0 : p.Space μ)) = ∞ := by
  rw [sSup_dyadicModularScales_eq_inv_norm, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]

/-- For a nonzero vector, the dyadic supremum is the reciprocal norm. -/
theorem sSup_dyadicModularScales_of_ne_zero (f : p.Space μ) (hf : f ≠ 0) :
    sSup (dyadicModularScales f) = ENNReal.ofReal (‖f‖⁻¹) := by
  rw [sSup_dyadicModularScales_eq_inv_norm, ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hf)]

/-- The literal dyadic norm reconstruction, in extended nonnegative
reals. For f=0 the admissible supremum is infinity and its inverse is zero. -/
theorem ofReal_norm_eq_inv_sSup_dyadicModularScales (f : p.Space μ) :
    ENNReal.ofReal ‖f‖ = (sSup (dyadicModularScales f))⁻¹ := by
  rw [sSup_dyadicModularScales_eq_inv_norm, inv_inv]

/-- The same formula as a real norm, retaining the extended supremum
until after inversion. -/
theorem norm_eq_inv_sSup_dyadicModularScales (f : p.Space μ) :
    ‖f‖ = ((sSup (dyadicModularScales f))⁻¹).toReal := by
  simpa only [ENNReal.toReal_ofReal (norm_nonneg f)] using
    congrArg ENNReal.toReal (ofReal_norm_eq_inv_sSup_dyadicModularScales f)

/-- Even the dyadic unit-sublevel tests, without full modular values,
determine the norm across arbitrary source and target measure spaces. -/
theorem norm_eq_of_dyadic_modular_sublevels
    {Y : Type*} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
    (f : p.Space μ) (g : q.Space ν)
    (h : ∀ c : ℝ, IsPositiveDyadic c →
      (p.modular μ (c • f : p.Space μ).1 ≤ 1 ↔ q.modular ν (c • g : q.Space ν).1 ≤ 1)) :
    ‖f‖ = ‖g‖ := by
  have hsets : dyadicModularScales f = dyadicModularScales g := by
    apply congrArg (fun S : Set ℝ => ENNReal.ofReal '' S)
    ext c
    exact and_congr_right (fun hc => h c hc)
  rw [norm_eq_inv_sSup_dyadicModularScales f,
    norm_eq_inv_sSup_dyadicModularScales g, hsets]

end
end ConditionalKernelsNondividing
