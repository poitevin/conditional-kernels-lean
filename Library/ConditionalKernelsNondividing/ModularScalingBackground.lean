import ConditionalKernelsNondividing.ModularNormalization
import Nakano.ContinuousLogic.WeightedDefect

/-! Exact manuscript endpoint scaling and norm/modular estimates under
the ORIGINAL exponent interval, on arbitrary measures. The endpoint
bounds need hold only almost everywhere; no language/model data is input. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}
  (K : WeightedDefect.ExponentInterval)
  (hpK : ∀ᵐ x ∂μ, p x ∈ Icc K.lower K.upper)

include hpK in
theorem modular_interval_scaling_ge (f : Ω →ₘ[μ] ℝ) {c : ℝ} (hc : 1 ≤ c) :
    ENNReal.ofReal c ^ K.lower * p.modular μ f ≤ p.modular μ (c • f) ∧
      p.modular μ (c • f) ≤ ENNReal.ofReal c ^ K.upper * p.modular μ f := by
  have hs := modular_scaling_of_one_le μ (p : Ω → ℝ) (f : Ω → ℝ) hc
    (zero_le_one.trans K.one_le_lower)
    (zero_le_one.trans (K.one_le_lower.trans K.lower_le_upper))
    (hpK.mono fun _ h => h.1) (hpK.mono fun _ h => h.2)
  have heq : p.modular μ (c • f) = modular μ p (c • (f : Ω → ℝ)) :=
    modular_congr_ae (ae_eq_refl (p : Ω → ℝ)) (AEEqFun.coeFn_smul c f)
  rw [heq]
  exact hs

include hpK in
theorem modular_interval_scaling_le (f : Ω →ₘ[μ] ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ENNReal.ofReal c ^ K.upper * p.modular μ f ≤ p.modular μ (c • f) ∧
      p.modular μ (c • f) ≤ ENNReal.ofReal c ^ K.lower * p.modular μ f := by
  have hs := modular_scaling_of_le_one μ (p : Ω → ℝ) (f : Ω → ℝ) hc0 hc1
    (zero_le_one.trans K.one_le_lower)
    (zero_le_one.trans (K.one_le_lower.trans K.lower_le_upper))
    (hpK.mono fun _ h => h.1) (hpK.mono fun _ h => h.2)
  have heq : p.modular μ (c • f) = modular μ p (c • (f : Ω → ℝ)) :=
    modular_congr_ae (ae_eq_refl (p : Ω → ℝ)) (AEEqFun.coeFn_smul c f)
  rw [heq]
  exact hs

/-- The SAME original vector, normalized by its actual Luxemburg norm,
has modular exactly one whenever it is nonzero. -/
theorem modular_inv_norm_smul_eq_one (f : p.Space μ) (hf : f ≠ 0) :
    p.modular μ (‖f‖⁻¹ • f : p.Space μ).1 = 1 := by
  apply modular_eq_one_of_norm_eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f))]
  exact inv_mul_cancel₀ (norm_pos_iff.mpr hf).ne'

include hpK in
/-- BOTH exact endpoint norm estimates, including zero. -/
theorem modular_norm_endpoint_bounds (f : p.Space μ) :
    min (ENNReal.ofReal ‖f‖ ^ K.lower) (ENNReal.ofReal ‖f‖ ^ K.upper) ≤ p.modular μ f.1 ∧
      p.modular μ f.1 ≤ max (ENNReal.ofReal ‖f‖ ^ K.lower) (ENNReal.ofReal ‖f‖ ^ K.upper) := by
  have hr : 0 < K.lower := zero_lt_one.trans_le K.one_le_lower
  have hs : 0 < K.upper := hr.trans_le K.lower_le_upper
  by_cases hf : f = 0
  · subst f
    simp only [norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr,
      ENNReal.zero_rpow_of_pos hs, min_self, max_self]
    exact ⟨(p.modular_zero μ).symm.le, (p.modular_zero μ).le⟩
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let u : p.Space μ := ‖f‖⁻¹ • f
  have hu : p.modular μ u.1 = 1 := modular_inv_norm_smul_eq_one f hf
  have hfu : ‖f‖ • u.1 = f.1 := by
    change (‖f‖ • (‖f‖⁻¹ • f) : p.Space μ).1 = f.1
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  by_cases hc : 1 ≤ ‖f‖
  · have hb := modular_interval_scaling_ge K hpK u.1 hc
    rw [hfu, hu, mul_one, mul_one] at hb
    have he := ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.mpr hc) K.lower_le_upper
    simpa only [min_eq_left he, max_eq_right he] using hb
  · have hc1 : ‖f‖ ≤ 1 := le_of_not_ge hc
    have hb := modular_interval_scaling_le K hpK u.1 hn hc1
    rw [hfu, hu, mul_one, mul_one] at hb
    have he := ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.ofReal_le_one.mpr hc1) K.lower_le_upper
    simpa only [min_eq_right he, max_eq_left he] using hb

include hpK in
/-- Exact equivalence of ORIGINAL norm and modular convergence to zero,
for arbitrary nets and arbitrary ambient measures. -/
theorem tendsto_zero_iff_modular_tendsto_zero {ι : Type*} (f : ι → p.Space μ) (l : Filter ι) :
    Tendsto f l (𝓝 0) ↔ Tendsto (fun i => p.modular μ (f i).1) l (𝓝 0) := by
  have hr : 0 < K.lower := zero_lt_one.trans_le K.one_le_lower
  have hs : 0 < K.upper := hr.trans_le K.lower_le_upper
  constructor
  · intro h
    have hn : Tendsto (fun i => ENNReal.ofReal ‖f i‖) l (𝓝 0) := by
      simpa only [norm_zero, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto ‖(0 : p.Space μ)‖).comp h.norm
    have hlow := (ENNReal.continuous_rpow_const (y := K.lower)).tendsto (0 : ℝ≥0∞) |>.comp hn
    have hupp := (ENNReal.continuous_rpow_const (y := K.upper)).tendsto (0 : ℝ≥0∞) |>.comp hn
    have hmax : Tendsto (fun i => max (ENNReal.ofReal ‖f i‖ ^ K.lower)
        (ENNReal.ofReal ‖f i‖ ^ K.upper)) l (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos hr, ENNReal.zero_rpow_of_pos hs, max_self]
        using hlow.max hupp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun _ => bot_le) (fun i => (modular_norm_endpoint_bounds K hpK (f i)).2)
  · intro h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (norm_nonneg (f i))
    · intro ε hε
      let δ := min (ENNReal.ofReal ε ^ K.lower) (ENNReal.ofReal ε ^ K.upper)
      have hδ : 0 < δ := lt_min
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hε) hr.le)
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hε) hs.le)
      filter_upwards [h.eventually_lt_const hδ] with i hi
      apply lt_of_not_ge
      intro hεi
      have hpow : δ ≤ min (ENNReal.ofReal ‖f i‖ ^ K.lower)
          (ENNReal.ofReal ‖f i‖ ^ K.upper) :=
        min_le_min (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hεi) hr.le)
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hεi) hs.le)
      exact hi.not_ge (hpow.trans (modular_norm_endpoint_bounds K hpK (f i)).1)

end
end ConditionalKernelsNondividing
