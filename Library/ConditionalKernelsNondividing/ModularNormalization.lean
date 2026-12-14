import ConditionalKernelsNondividing.ModularNormConvergence

/-! Exact modular normalization on the Luxemburg unit sphere. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- The bounded-exponent upper scaling estimate in real modular form. -/
theorem realModular_smul_upper_of_one_le (f : p.Space μ) {c : ℝ} (hc : 1 ≤ c) :
    p.realModular μ (c • f) ≤ c ^ p.upper * p.realModular μ f := by
  have hup : 0 ≤ p.upper := zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)
  have hfin : ENNReal.ofReal c ^ p.upper * p.modular μ f.1 ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hup (by simp)) f.property.ne
  have h := ENNReal.toReal_mono hfin (p.modular_smul_upper_of_one_le μ f.1 hc)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (zero_le_one.trans hc)] using h

/-- A Luxemburg unit vector has modular exactly one. Scaling slightly
above one gives the lower bound; bounded exponents control its limit. -/
theorem realModular_eq_one_of_norm_eq_one (f : p.Space μ) (hf : ‖f‖ = 1) :
    p.realModular μ f = 1 := by
  apply le_antisymm
  · exact (p.norm_le_one_iff_realModular_le_one μ f).mp hf.le
  · let c (n : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ n
    have hc (n : ℕ) : 1 < c n := by
      dsimp [c]
      exact lt_add_of_pos_right _ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
    have hcseq : Tendsto c atTop (𝓝 1) := by
      have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hhalf
    have hgt (n : ℕ) : 1 < c n ^ p.upper * p.realModular μ f := by
      have hmod : 1 < p.realModular μ (c n • f) := by
        apply lt_of_not_ge
        intro hle
        have hn := (p.norm_le_one_iff_realModular_le_one μ _).mpr hle
        rw [norm_smul, Real.norm_of_nonneg (zero_lt_one.trans (hc n)).le, hf, mul_one] at hn
        exact (hc n).not_ge hn
      exact hmod.trans_le (realModular_smul_upper_of_one_le f (hc n).le)
    have hup : 0 ≤ p.upper := zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)
    have hlim : Tendsto (fun n => c n ^ p.upper * p.realModular μ f) atTop
        (𝓝 (p.realModular μ f)) := by
      simpa only [Real.one_rpow, one_mul] using
        (((Real.continuous_rpow_const hup).tendsto 1).comp hcseq).mul_const (p.realModular μ f)
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => (hgt n).le)

theorem modular_eq_one_of_norm_eq_one (f : p.Space μ) (hf : ‖f‖ = 1) :
    p.modular μ f.1 = 1 := by
  apply (ENNReal.toReal_eq_toReal_iff' f.property.ne ENNReal.one_ne_top).mp
  exact realModular_eq_one_of_norm_eq_one f hf

end ConditionalKernelsNondividing
