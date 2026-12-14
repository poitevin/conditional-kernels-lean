import ConditionalKernelsNondividing.FiniteEventIndicators
import Nakano.Analysis.ModularLaplace

/-! Scalar modular profiles of modular-one vectors localized in an
exponent window. The window is required only on the vector's support. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- The modular measure ignores the zero set of its defining vector. -/
theorem ae_modularMeasure_of_ae_on_support (v : p.Space μ) {P : Ω → Prop}
    (hP : ∀ᵐ ω ∂μ, v.1 ω ≠ 0 → P ω) :
    ∀ᵐ ω ∂(p.modularMeasure μ v : Measure Ω), P ω := by
  rw [p.modularMeasure_toMeasure, ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun v.1.measurable p.one_le)]
  filter_upwards [hP] with ω hω hden
  apply hω
  intro hz
  apply hden
  simp only [variablePower, hz, abs_zero, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]

private theorem rpow_mem_window {a b c x : ℝ} (hc : 0 < c) (hx : a ≤ x ∧ x ≤ b) :
    min (c ^ a) (c ^ b) ≤ c ^ x ∧ c ^ x ≤ max (c ^ a) (c ^ b) := by
  by_cases hc1 : 1 ≤ c
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le hc1 hx.1),
      (Real.rpow_le_rpow_of_exponent_le hc1 hx.2).trans (le_max_right _ _)⟩
  · have hc1' : c ≤ 1 := le_of_not_ge hc1
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_ge hc hc1' hx.2),
      (Real.rpow_le_rpow_of_exponent_ge hc hc1' hx.1).trans (le_max_left _ _)⟩

/-- A modular-one vector supported in an exponent window has each
positive scaled modular between the two endpoint powers. -/
theorem realModular_smul_mem_window (v : p.Space μ) (hv : p.modular μ v.1 = 1)
    {a b : ℝ} (hwindow : ∀ᵐ ω ∂μ, v.1 ω ≠ 0 → a ≤ p ω ∧ p ω ≤ b)
    {c : ℝ} (hc : 0 < c) :
    min (c ^ a) (c ^ b) ≤ p.realModular μ (c • v) ∧
      p.realModular μ (c • v) ≤ max (c ^ a) (c ^ b) := by
  let ρ : Measure Ω := p.modularMeasure μ v
  letI : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (p.modularMeasure μ v : Measure Ω))
  letI : IsProbabilityMeasure ρ := ⟨(p.modularMeasure_univ μ v).trans hv⟩
  have hmass : ρ.real univ = 1 := by
    rw [show ρ = (p.modularMeasure μ v : Measure Ω) from rfl,
      p.modularMeasure_real_univ, hv, ENNReal.toReal_one]
  have hρwindow : ∀ᵐ ω ∂ρ, a ≤ p ω ∧ p ω ≤ b :=
    ae_modularMeasure_of_ae_on_support v hwindow
  have hint : Integrable (fun ω => c ^ p ω) ρ := by
    simpa only [Real.rpow_def_of_pos hc] using
      integrable_exp_mul_of_ae_mem_Icc ρ p.measurable_toFun.aemeasurable
        (Eventually.of_forall fun ω => ⟨p.lower_le ω, p.le_upper ω⟩) (Real.log c)
  have heq : p.realModular μ (c • v) = ∫ ω, c ^ p ω ∂ρ := by
    have h := p.integral_exp_mul_modularMeasure μ v (Real.log c)
    rw [Real.exp_log hc] at h
    simpa only [Real.rpow_def_of_pos hc] using h.symm
  rw [heq]
  constructor
  · have h := integral_mono_ae (integrable_const (min (c ^ a) (c ^ b))) hint
      (hρwindow.mono fun ω hω => (rpow_mem_window hc hω).1)
    simpa only [integral_const, hmass, one_smul] using h
  · have h := integral_mono_ae hint (integrable_const (max (c ^ a) (c ^ b)))
      (hρwindow.mono fun ω hω => (rpow_mem_window hc hω).2)
    simpa only [integral_const, hmass, one_smul] using h

/-- Endpoint power estimates control the complete scaled modular
profile of every modular-one vector in the window. -/
theorem abs_realModular_smul_sub_le_of_window (v : p.Space μ) (hv : p.modular μ v.1 = 1)
    {a b t c δ : ℝ} (hc : 0 < c)
    (hwindow : ∀ᵐ ω ∂μ, v.1 ω ≠ 0 → a ≤ p ω ∧ p ω ≤ b)
    (ha : |c ^ a - c ^ t| ≤ δ) (hb : |c ^ b - c ^ t| ≤ δ) :
    |p.realModular μ (c • v) - c ^ t| ≤ δ := by
  obtain ⟨hlo, hhi⟩ := realModular_smul_mem_window v hv hwindow hc
  have hleft : c ^ t - δ ≤ min (c ^ a) (c ^ b) :=
    le_min (by linarith [(abs_le.mp ha).1]) (by linarith [(abs_le.mp hb).1])
  have hright : max (c ^ a) (c ^ b) ≤ c ^ t + δ :=
    max_le (by linarith [(abs_le.mp ha).2]) (by linarith [(abs_le.mp hb).2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ConditionalKernelsNondividing
