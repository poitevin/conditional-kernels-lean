import Nakano.Analysis.IntervalDefect
import Nakano.Analysis.ModularIndicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Modular measures and Laplace transforms

This file connects the abstract interval-support estimate to the
variable-exponent modular.  A finite-modular vector `f` defines a finite
measure with density `|f| ^ p`; exponential moments of the exponent field
against this measure are exactly modular ratios of scaled copies of `f`.

The final theorems specialize this identity to measurable exponent cells.
They give the exact weighted logarithmic bound needed for the canonical
partition-defect argument, while treating the zero-mass case separately at
the later continuous-logic layer.
-/

open scoped ENNReal
open MeasureTheory Set

namespace Nakano.Analysis

noncomputable section

/-- Exponential scalar multiplication turns the variable power into its
original value times the exponential moment of the exponent. -/
theorem variablePower_exp_smul {Ω : Type*} (p u : Ω → ℝ) (ω : Ω) (t : ℝ)
    (hp : 0 ≤ p ω) :
    variablePower p ((Real.exp t) • u) ω =
      variablePower p u ω * ENNReal.ofReal (Real.exp (t * p ω)) := by
  rw [variablePower_smul p u ω (Real.exp_pos t).le hp]
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos t).le hp,
    ← Real.exp_mul]
  ac_rfl

namespace Exponent

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite measure whose density is the modular integrand of `f`. -/
def modularMeasure (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) :
    FiniteMeasure Ω :=
  ⟨μ.withDensity (variablePower p f),
    isFiniteMeasure_withDensity (ne_of_lt f.property)⟩

/-- The measure underlying `modularMeasure` is the expected density-weighted
base measure. -/
@[simp]
theorem modularMeasure_toMeasure (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) :
    (modularMeasure p μ f : Measure Ω) =
      μ.withDensity (variablePower p f) := rfl

/-- The total mass of the modular measure is the extended modular. -/
theorem modularMeasure_univ (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) :
    (modularMeasure p μ f : Measure Ω) Set.univ = p.modular μ f := by
  rw [modularMeasure_toMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rfl

/-- Real-valued version of `modularMeasure_univ`. -/
theorem modularMeasure_real_univ (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) :
    (modularMeasure p μ f : Measure Ω).real Set.univ =
      (p.modular μ f).toReal := by
  rw [measureReal_def, modularMeasure_univ]

/-- Positive real modular mass makes the associated finite measure nonzero. -/
theorem modularMeasure_ne_zero_of_toReal_pos
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    (hpos : 0 < (p.modular μ f).toReal) :
    modularMeasure p μ f ≠ 0 := by
  intro hzero
  have hmass := modularMeasure_real_univ p μ f
  rw [hzero] at hmass
  have hmass0 : (p.modular μ f).toReal = 0 := by
    simpa using hmass.symm
  linarith

/-- The extended integral of an exponent-field exponential against the
modular measure is exactly the extended modular after exponential scaling. -/
theorem lintegral_exp_mul_modularMeasure
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) (t : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (t * p ω))
        ∂(modularMeasure p μ f : Measure Ω)) =
      p.modular μ ((Real.exp t) • f) := by
  have hdensity : Measurable (variablePower p (f : Ω → ℝ)) :=
    variablePower_measurable p.measurable_toFun
      (f : Ω →ₘ[μ] ℝ).measurable p.one_le
  have hexp : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (t * p ω))) :=
    (p.measurable_toFun.const_mul t).exp.ennreal_ofReal
  rw [modularMeasure_toMeasure,
    lintegral_withDensity_eq_lintegral_mul μ hdensity hexp]
  unfold Exponent.modular Nakano.Analysis.modular
  apply lintegral_congr_ae
  filter_upwards [AEEqFun.coeFn_smul (Real.exp t)
      (f : Ω →ₘ[μ] ℝ)] with ω hω
  simp only [Pi.mul_apply]
  rw [← variablePower_exp_smul p (f : Ω → ℝ) ω t (p.nonneg ω)]
  unfold variablePower
  rw [hω]

/-- Real-valued exponential-moment identity for the modular measure. -/
theorem integral_exp_mul_modularMeasure
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) (t : ℝ) :
    (∫ ω, Real.exp (t * p ω)
        ∂(modularMeasure p μ f : Measure Ω)) =
      (p.modular μ ((Real.exp t) • f)).toReal := by
  have hexp : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (Real.exp (t * p ω)))
      (modularMeasure p μ f : Measure Ω) :=
    (p.measurable_toFun.const_mul t).exp.ennreal_ofReal.aemeasurable
  have htop : ∀ᵐ ω ∂(modularMeasure p μ f : Measure Ω),
      ENNReal.ofReal (Real.exp (t * p ω)) < ∞ := by
    filter_upwards [] with ω
    simp
  calc
    (∫ ω, Real.exp (t * p ω) ∂(modularMeasure p μ f : Measure Ω)) =
        ∫ ω, (ENNReal.ofReal (Real.exp (t * p ω))).toReal
          ∂(modularMeasure p μ f : Measure Ω) := by
            apply integral_congr_ae
            filter_upwards [] with ω
            rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (t * p ω))
          ∂(modularMeasure p μ f : Measure Ω)).toReal :=
      integral_toReal hexp htop
    _ = (p.modular μ ((Real.exp t) • f)).toReal := by
      rw [lintegral_exp_mul_modularMeasure]

/-- The normalized exponential moment is an inverse-mass multiple of the
scaled modular. -/
theorem average_exp_mul_modularMeasure
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) (t : ℝ) :
    (⨍ ω, Real.exp (t * p ω)
        ∂(modularMeasure p μ f : Measure Ω)) =
      (p.modular μ f).toReal⁻¹ *
        (p.modular μ ((Real.exp t) • f)).toReal := by
  rw [average_eq, modularMeasure_real_univ,
    integral_exp_mul_modularMeasure]
  rfl

/-- Division form of `average_exp_mul_modularMeasure`. -/
theorem average_exp_mul_modularMeasure_eq_div
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) (t : ℝ) :
    (⨍ ω, Real.exp (t * p ω)
        ∂(modularMeasure p μ f : Measure Ω)) =
      (p.modular μ ((Real.exp t) • f)).toReal /
        (p.modular μ f).toReal := by
  rw [average_exp_mul_modularMeasure]
  exact (div_eq_inv_mul _ _).symm

/-- Every normalized exponential moment is positive when the base modular
mass is positive. -/
theorem average_exp_mul_modularMeasure_pos
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    (hpos : 0 < (p.modular μ f).toReal) (t : ℝ) :
    0 < (⨍ ω, Real.exp (t * p ω)
        ∂(modularMeasure p μ f : Measure Ω)) := by
  let ν := modularMeasure p μ f
  have hν : ν ≠ 0 := modularMeasure_ne_zero_of_toReal_pos p μ f hpos
  have hνuniv : (ν : Measure Ω) Set.univ ≠ 0 := by
    intro hzero
    have hreal := congrArg ENNReal.toReal hzero
    rw [show (ν : Measure Ω) =
      (modularMeasure p μ f : Measure Ω) from rfl,
      modularMeasure_univ] at hreal
    simp only [ENNReal.toReal_zero] at hreal
    linarith
  obtain ⟨ω, _hω⟩ := nonempty_of_measure_ne_zero hνuniv
  letI : Nonempty Ω := ⟨ω⟩
  rw [show (modularMeasure p μ f : FiniteMeasure Ω) = ν from rfl,
    ν.average_eq_integral_normalize hν]
  exact integral_exp_pos
    (integrable_exp_mul_of_ae_mem_Icc (ν.normalize : Measure Ω)
      p.measurable_toFun.aemeasurable
      (Filter.Eventually.of_forall fun x ↦ ⟨p.lower_le x, p.le_upper x⟩) t)

/-- The interval-support estimate rewritten entirely as logarithms of modular
ratios.  The interval need hold only almost everywhere for the modular
measure, not for the base measure. -/
theorem log_modularRatios_le_of_ae_mem_Icc
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    (hpos : 0 < (p.modular μ f).toReal)
    {a b : ℝ}
    (hprange : ∀ᵐ ω ∂(modularMeasure p μ f : Measure Ω),
      a ≤ p ω ∧ p ω ≤ b)
    (t : ℝ) :
    Real.log ((p.modular μ ((Real.exp t) • f)).toReal /
        (p.modular μ f).toReal) +
      Real.log ((p.modular μ ((Real.exp (-t)) • f)).toReal /
        (p.modular μ f).toReal) ≤
      (b - a) ^ 2 * t ^ 2 / 4 := by
  let ν := modularMeasure p μ f
  have hν : ν ≠ 0 := modularMeasure_ne_zero_of_toReal_pos p μ f hpos
  have hνuniv : (ν : Measure Ω) Set.univ ≠ 0 := by
    intro hzero
    have hreal := congrArg ENNReal.toReal hzero
    rw [show (ν : Measure Ω) =
      (modularMeasure p μ f : Measure Ω) from rfl,
      modularMeasure_univ] at hreal
    simp only [ENNReal.toReal_zero] at hreal
    linarith
  obtain ⟨ω, _hω⟩ := nonempty_of_measure_ne_zero hνuniv
  letI : Nonempty Ω := ⟨ω⟩
  have hprangeNorm : ∀ᵐ x ∂(ν.normalize : Measure Ω),
      a ≤ p x ∧ p x ≤ b := by
    rw [ν.toMeasure_normalize_eq_of_nonzero hν]
    apply Measure.ae_smul_measure
    simpa [ν] using hprange
  have hbound := log_integral_exp_add_log_integral_exp_neg_le
    (ν.normalize : Measure Ω) p.measurable_toFun.aemeasurable hprangeNorm t
  rw [← ν.average_eq_integral_normalize hν,
    ← ν.average_eq_integral_normalize hν] at hbound
  rw [show ν = modularMeasure p μ f from rfl,
    average_exp_mul_modularMeasure_eq_div,
    average_exp_mul_modularMeasure_eq_div] at hbound
  simpa only [neg_mul] using hbound

/-- An indicator-cell modular measure sees only the exponent interval
containing that cell. -/
theorem ae_mem_Icc_modularMeasure_indicatorPart
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) {a b : ℝ}
    (hsrange : ∀ ω ∈ s, a ≤ p ω ∧ p ω ≤ b) :
    ∀ᵐ ω ∂(modularMeasure p μ (Space.indicatorPart p f s hs) : Measure Ω),
      a ≤ p ω ∧ p ω ≤ b := by
  let piece := Space.indicatorPart p f s hs
  have hdensity : Measurable (variablePower p (piece : Ω → ℝ)) :=
    variablePower_measurable p.measurable_toFun
      (piece : Ω →ₘ[μ] ℝ).measurable p.one_le
  rw [show (modularMeasure p μ piece : Measure Ω) =
    μ.withDensity (variablePower p piece) from rfl,
    ae_withDensity_iff hdensity]
  filter_upwards [aeIndicator_coeFn s hs (f : Ω →ₘ[μ] ℝ)] with ω hpiece
  intro hpower
  apply hsrange ω
  by_contra hω
  apply hpower
  unfold variablePower
  rw [show (piece : Ω → ℝ) ω = s.indicator (f : Ω → ℝ) ω by
    exact hpiece]
  simp only [Set.indicator_of_notMem hω, abs_zero, ENNReal.ofReal_zero]
  exact ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))

/-- The two modular ratios of a positive-mass exponent-cell piece obey the
exact logarithmic interval-defect estimate. -/
theorem log_modularRatios_indicatorPart_le
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) {a b c : ℝ}
    (hsrange : ∀ ω ∈ s, a ≤ p ω ∧ p ω ≤ b)
    (hpiecepos : 0 <
      (p.modular μ (Space.indicatorPart p f s hs)).toReal)
    (hc : 0 < c) :
    Real.log
        ((p.modular μ (c • Space.indicatorPart p f s hs)).toReal /
          (p.modular μ (Space.indicatorPart p f s hs)).toReal) +
      Real.log
        ((p.modular μ (c⁻¹ • Space.indicatorPart p f s hs)).toReal /
          (p.modular μ (Space.indicatorPart p f s hs)).toReal) ≤
      (b - a) ^ 2 * (Real.log c) ^ 2 / 4 := by
  let piece := Space.indicatorPart p f s hs
  have hbound := log_modularRatios_le_of_ae_mem_Icc p μ piece hpiecepos
    (ae_mem_Icc_modularMeasure_indicatorPart p f s hs hsrange) (Real.log c)
  rw [Real.exp_log hc, Real.exp_neg, Real.exp_log hc] at hbound
  exact hbound

/-- Multiplying by the cell mass and taking the positive logarithmic part
gives the exact weighted profile-defect bound for one nonzero exponent cell. -/
theorem weightedLogModularDefect_indicatorPart_le
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) {a b c : ℝ}
    (hsrange : ∀ ω ∈ s, a ≤ p ω ∧ p ω ≤ b)
    (hpiecepos : 0 <
      (p.modular μ (Space.indicatorPart p f s hs)).toReal)
    (hc : 0 < c) :
    let piece := Space.indicatorPart p f s hs
    let mass := (p.modular μ piece).toReal
    mass * max (Real.log
        (((p.modular μ (c • piece)).toReal / mass) *
          ((p.modular μ (c⁻¹ • piece)).toReal / mass))) 0 ≤
      mass * ((b - a) ^ 2 * (Real.log c) ^ 2 / 4) := by
  dsimp only
  let piece := Space.indicatorPart p f s hs
  have hforward : 0 <
      (p.modular μ (c • piece)).toReal /
        (p.modular μ piece).toReal := by
    have havg := average_exp_mul_modularMeasure_pos p μ piece hpiecepos
      (Real.log c)
    rw [average_exp_mul_modularMeasure_eq_div, Real.exp_log hc] at havg
    exact havg
  have hbackward : 0 <
      (p.modular μ (c⁻¹ • piece)).toReal /
        (p.modular μ piece).toReal := by
    have havg := average_exp_mul_modularMeasure_pos p μ piece hpiecepos
      (-Real.log c)
    rw [average_exp_mul_modularMeasure_eq_div, Real.exp_neg,
      Real.exp_log hc] at havg
    exact havg
  have hlog := log_modularRatios_indicatorPart_le p f s hs hsrange
    hpiecepos hc
  have hfactor : max (Real.log
      (((p.modular μ (c • piece)).toReal /
          (p.modular μ piece).toReal) *
        ((p.modular μ (c⁻¹ • piece)).toReal /
          (p.modular μ piece).toReal))) 0 ≤
      (b - a) ^ 2 * (Real.log c) ^ 2 / 4 := by
    rw [Real.log_mul hforward.ne' hbackward.ne']
    apply max_le hlog
    positivity
  exact mul_le_mul_of_nonneg_left hfactor hpiecepos.le

end Exponent

end
end Nakano.Analysis
