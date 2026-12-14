import Nakano.Analysis.VariablePower

/-!
# Modular scaling localized to the support

The usual variable-exponent scaling estimates only need exponent bounds where
the vector is nonzero.  This support-local form is needed for characteristic
functions cut out by exponent windows.
-/

open scoped ENNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scaling above one using exponent bounds only on the support of `u`. -/
theorem modular_scaling_of_one_le_on_support
    (μ : Measure Ω) (p u : Ω → ℝ) {r s c : ℝ}
    (hc : 1 ≤ c)
    (hp : ∀ᵐ ω ∂μ, 0 < p ω)
    (hrp : ∀ᵐ ω ∂μ, u ω ≠ 0 → r ≤ p ω)
    (hps : ∀ᵐ ω ∂μ, u ω ≠ 0 → p ω ≤ s) :
    ENNReal.ofReal c ^ r * modular μ p u ≤ modular μ p (c • u) ∧
      modular μ p (c • u) ≤ ENNReal.ofReal c ^ s * modular μ p u := by
  constructor
  · rw [modular, modular, ← lintegral_const_mul'
      (ENNReal.ofReal c ^ r) (fun ω ↦ variablePower p u ω)]
    · apply lintegral_mono_ae
      filter_upwards [hp, hrp] with ω hpω hω
      by_cases hu : u ω = 0
      · simp [variablePower, hu, ENNReal.zero_rpow_of_pos hpω]
      · rw [variablePower_smul p u ω (zero_le_one.trans hc) hpω.le]
        exact mul_le_mul_left
          (ENNReal.rpow_le_rpow_of_exponent_le
            (ENNReal.one_le_ofReal.2 hc) (hω hu)) _
    · exact ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hc)) ENNReal.ofReal_ne_top
  · rw [modular, modular, ← lintegral_const_mul'
      (ENNReal.ofReal c ^ s) (fun ω ↦ variablePower p u ω)]
    · apply lintegral_mono_ae
      filter_upwards [hp, hrp, hps] with ω hpω hrω hsω
      by_cases hu : u ω = 0
      · simp [variablePower, hu, ENNReal.zero_rpow_of_pos hpω]
      · rw [variablePower_smul p u ω (zero_le_one.trans hc) hpω.le]
        exact mul_le_mul_left
          (ENNReal.rpow_le_rpow_of_exponent_le
            (ENNReal.one_le_ofReal.2 hc) (hsω hu)) _
    · exact ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hc)) ENNReal.ofReal_ne_top

/-- Scaling below one using exponent bounds only on the support of `u`. -/
theorem modular_scaling_of_le_one_on_support
    (μ : Measure Ω) (p u : Ω → ℝ) {r s c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hp : ∀ᵐ ω ∂μ, 0 < p ω)
    (hrp : ∀ᵐ ω ∂μ, u ω ≠ 0 → r ≤ p ω)
    (hps : ∀ᵐ ω ∂μ, u ω ≠ 0 → p ω ≤ s) :
    ENNReal.ofReal c ^ s * modular μ p u ≤ modular μ p (c • u) ∧
      modular μ p (c • u) ≤ ENNReal.ofReal c ^ r * modular μ p u := by
  constructor
  · rw [modular, modular, ← lintegral_const_mul'
      (ENNReal.ofReal c ^ s) (fun ω ↦ variablePower p u ω)]
    · apply lintegral_mono_ae
      filter_upwards [hp, hrp, hps] with ω hpω hrω hsω
      by_cases hu : u ω = 0
      · simp [variablePower, hu, ENNReal.zero_rpow_of_pos hpω]
      · rw [variablePower_smul p u ω hc0.le hpω.le]
        exact mul_le_mul_left
          (ENNReal.rpow_le_rpow_of_exponent_ge
            (ENNReal.ofReal_le_one.2 hc1) (hsω hu)) _
    · exact ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr hc0) ENNReal.ofReal_ne_top
  · rw [modular, modular, ← lintegral_const_mul'
      (ENNReal.ofReal c ^ r) (fun ω ↦ variablePower p u ω)]
    · apply lintegral_mono_ae
      filter_upwards [hp, hrp] with ω hpω hrω
      by_cases hu : u ω = 0
      · simp [variablePower, hu, ENNReal.zero_rpow_of_pos hpω]
      · rw [variablePower_smul p u ω hc0.le hpω.le]
        exact mul_le_mul_left
          (ENNReal.rpow_le_rpow_of_exponent_ge
            (ENNReal.ofReal_le_one.2 hc1) (hrω hu)) _
    · exact ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr hc0) ENNReal.ofReal_ne_top

end
end Nakano.Analysis
