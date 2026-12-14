import Nakano.Analysis.FiniteModular
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Logarithmic convexity of the variable-exponent modular

This file proves the analytic core of the Nakano logarithmic-convexity
scheme directly from Mathlib's extended-nonnegative Hölder inequality.  The
proof is first stated for the extended modular, so it has no finiteness
hypothesis and remains reusable outside the canonical continuous-logic model.
-/

open scoped ENNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*}

/-- A logarithmic interpolation identity between positive scales is
equivalent to the corresponding weighted geometric-mean identity. -/
theorem scale_eq_rpow_mul_rpow {left middle right weight : ℝ}
    (hleft : 0 < left) (hmiddle : 0 < middle) (hright : 0 < right)
    (hrelation : Real.log middle =
      weight * Real.log left + (1 - weight) * Real.log right) :
    middle = left ^ weight * right ^ (1 - weight) := by
  rw [← Real.exp_log hmiddle, hrelation, Real.exp_add,
    Real.rpow_def_of_pos hleft, Real.rpow_def_of_pos hright]
  congr 2 <;> ring

/-- Pointwise geometric interpolation of scaled variable powers. -/
theorem variablePower_geometric_scale
    (p u : Ω → ℝ) (ω : Ω) {left middle right weight : ℝ}
    (hp : 0 ≤ p ω) (hleft : 0 < left) (hmiddle : 0 < middle)
    (hright : 0 < right) (hweight0 : 0 < weight)
    (hweight1 : weight < 1)
    (hrelation : Real.log middle =
      weight * Real.log left + (1 - weight) * Real.log right) :
    variablePower p (middle • u) ω =
      variablePower p (left • u) ω ^ weight *
        variablePower p (right • u) ω ^ (1 - weight) := by
  have hscale := scale_eq_rpow_mul_rpow hleft hmiddle hright hrelation
  rw [variablePower_smul p u ω hmiddle.le hp,
    variablePower_smul p u ω hleft.le hp,
    variablePower_smul p u ω hright.le hp]
  rw [hscale, ENNReal.ofReal_mul (Real.rpow_nonneg hleft.le weight),
    ← ENNReal.ofReal_rpow_of_nonneg hleft.le hweight0.le,
    ← ENNReal.ofReal_rpow_of_nonneg hright.le (sub_nonneg.mpr hweight1.le)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hweight0.le,
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hweight1.le)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  have hleftPow : (ENNReal.ofReal left ^ weight) ^ p ω =
      (ENNReal.ofReal left ^ p ω) ^ weight := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1
    ring
  have hrightPow : (ENNReal.ofReal right ^ (1 - weight)) ^ p ω =
      (ENNReal.ofReal right ^ p ω) ^ (1 - weight) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1
    ring
  rw [hleftPow, hrightPow]
  by_cases hbase : variablePower p u ω = 0
  · simp [hbase, hweight0, sub_pos.mpr hweight1]
  · have hbaseTop : variablePower p u ω ≠ ∞ := by
      simp [variablePower, hp]
    have hsplit : variablePower p u ω =
        variablePower p u ω ^ weight * variablePower p u ω ^ (1 - weight) := by
      rw [← ENNReal.rpow_add _ _ hbase hbaseTop]
      ring_nf
      simp
    conv_lhs => rw [hsplit]
    ac_rfl

variable [MeasurableSpace Ω]

/-- Hölder's inequality gives logarithmic convexity of the extended Nakano
modular along a logarithmically interpolated scale. -/
theorem modular_geometric_scale_le
    (μ : Measure Ω) (p u : Ω → ℝ)
    (hp : Measurable p) (hu : Measurable u) (hp1 : ∀ ω, 1 ≤ p ω)
    {left middle right weight : ℝ}
    (hleft : 0 < left) (hmiddle : 0 < middle) (hright : 0 < right)
    (hweight0 : 0 < weight) (hweight1 : weight < 1)
    (hrelation : Real.log middle =
      weight * Real.log left + (1 - weight) * Real.log right) :
    modular μ p (middle • u) ≤
      modular μ p (left • u) ^ weight *
        modular μ p (right • u) ^ (1 - weight) := by
  have hleftMeas : Measurable (left • u) := hu.const_smul left
  have hrightMeas : Measurable (right • u) := hu.const_smul right
  rw [modular]
  calc
    (∫⁻ ω, variablePower p (middle • u) ω ∂μ) =
        ∫⁻ ω, variablePower p (left • u) ω ^ weight *
          variablePower p (right • u) ω ^ (1 - weight) ∂μ := by
      apply lintegral_congr
      intro ω
      exact variablePower_geometric_scale p u ω
        (zero_le_one.trans (hp1 ω)) hleft hmiddle hright hweight0 hweight1 hrelation
    _ ≤ (∫⁻ ω, variablePower p (left • u) ω ∂μ) ^ weight *
        (∫⁻ ω, variablePower p (right • u) ω ∂μ) ^ (1 - weight) := by
      exact ENNReal.lintegral_mul_norm_pow_le
        (variablePower_measurable hp hleftMeas hp1).aemeasurable
        (variablePower_measurable hp hrightMeas hp1).aemeasurable
        hweight0.le (sub_nonneg.mpr hweight1.le) (by ring)

namespace Exponent

/-- The extended-modular form of logarithmic convexity for measurable
a.e.-classes. -/
theorem modular_geometric_scale_le
    (p : Exponent Ω) (μ : Measure Ω) (f : Ω →ₘ[μ] ℝ)
    {left middle right weight : ℝ}
    (hleft : 0 < left) (hmiddle : 0 < middle) (hright : 0 < right)
    (hweight0 : 0 < weight) (hweight1 : weight < 1)
    (hrelation : Real.log middle =
      weight * Real.log left + (1 - weight) * Real.log right) :
    p.modular μ (middle • f) ≤
      p.modular μ (left • f) ^ weight *
        p.modular μ (right • f) ^ (1 - weight) := by
  have hraw := Nakano.Analysis.modular_geometric_scale_le μ p (f : Ω → ℝ)
    p.measurable_toFun f.measurable p.one_le hleft hmiddle hright
      hweight0 hweight1 hrelation
  unfold Exponent.modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul middle f),
    Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul left f),
    Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul right f)]
  exact hraw

end Exponent

/-- Truncating each nonnegative input from below by the same positive number
preserves a weighted geometric-mean bound after taking logarithms. -/
theorem log_max_geometric_le
    {middle left right delta weight : ℝ}
    (hleft0 : 0 ≤ left) (hright0 : 0 ≤ right)
    (hdelta : 0 < delta) (hweight0 : 0 < weight) (hweight1 : weight < 1)
    (hgeometric : middle ≤ left ^ weight * right ^ (1 - weight)) :
    Real.log (max middle delta) ≤
      weight * Real.log (max left delta) +
        (1 - weight) * Real.log (max right delta) := by
  have hleftMax : 0 < max left delta := hdelta.trans_le (le_max_right _ _)
  have hrightMax : 0 < max right delta := hdelta.trans_le (le_max_right _ _)
  have hleftPow : left ^ weight ≤ (max left delta) ^ weight :=
    Real.rpow_le_rpow hleft0 (le_max_left _ _) hweight0.le
  have hrightPow : right ^ (1 - weight) ≤
      (max right delta) ^ (1 - weight) :=
    Real.rpow_le_rpow hright0 (le_max_left _ _)
      (sub_nonneg.mpr hweight1.le)
  have hmiddle : middle ≤
      (max left delta) ^ weight * (max right delta) ^ (1 - weight) :=
    hgeometric.trans (mul_le_mul hleftPow hrightPow
      (Real.rpow_nonneg hright0 _) (Real.rpow_nonneg hleftMax.le _))
  have hdeltaSplit : delta = delta ^ weight * delta ^ (1 - weight) := by
    rw [← Real.rpow_add hdelta]
    ring_nf
    simp
  have hdeltaBound : delta ≤
      (max left delta) ^ weight * (max right delta) ^ (1 - weight) := by
    calc
      delta = delta ^ weight * delta ^ (1 - weight) := hdeltaSplit
      _ ≤ (max left delta) ^ weight * (max right delta) ^ (1 - weight) :=
        mul_le_mul
          (Real.rpow_le_rpow hdelta.le (le_max_right _ _) hweight0.le)
          (Real.rpow_le_rpow hdelta.le (le_max_right _ _)
            (sub_nonneg.mpr hweight1.le))
          (Real.rpow_nonneg hdelta.le _) (Real.rpow_nonneg hleftMax.le _)
  have hmax : max middle delta ≤
      (max left delta) ^ weight * (max right delta) ^ (1 - weight) :=
    max_le hmiddle hdeltaBound
  calc
    Real.log (max middle delta) ≤ Real.log
        ((max left delta) ^ weight * (max right delta) ^ (1 - weight)) :=
      Real.log_le_log (hdelta.trans_le (le_max_right _ _)) hmax
    _ = weight * Real.log (max left delta) +
        (1 - weight) * Real.log (max right delta) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hleftMax _).ne'
        (Real.rpow_pos_of_pos hrightMax _).ne',
        Real.log_rpow hleftMax, Real.log_rpow hrightMax]

end
end Nakano.Analysis
