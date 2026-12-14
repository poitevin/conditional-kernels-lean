import Nakano.Analysis.ModularLaplace
import Nakano.Analysis.FiniteDisjointSpan

/-! Modular-measure support transfers under scalar multiplication and
absolute-value domination. The ambient measure may be arbitrary. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Exponential rescaling reweights the vector's finite modular measure. -/
theorem modularMeasure_exp_smul (z : p.Space μ) (r : ℝ) :
    (p.modularMeasure μ (Real.exp r • z) : Measure Ω) =
      (p.modularMeasure μ z : Measure Ω).withDensity
        (fun ω => ENNReal.ofReal (Real.exp (r * p ω))) := by
  have hdensity : variablePower p ((Real.exp r • z : p.Space μ) : Ω → ℝ) =ᵐ[μ]
      variablePower p (z : Ω → ℝ) *
        (fun ω => ENNReal.ofReal (Real.exp (r * p ω))) := by
    filter_upwards [AEEqFun.coeFn_smul (Real.exp r) z.1] with ω hω
    have hval : ((Real.exp r • z : p.Space μ) : Ω → ℝ) ω =
        Real.exp r * (z : Ω → ℝ) ω := hω
    have h := variablePower_exp_smul (p : Ω → ℝ) (z : Ω → ℝ) ω r (p.nonneg ω)
    simpa only [variablePower, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hval] using h
  rw [p.modularMeasure_toMeasure, p.modularMeasure_toMeasure,
    withDensity_congr_ae hdensity,
    withDensity_mul μ (variablePower_measurable p.measurable_toFun z.1.measurable p.one_le)
      (p.measurable_toFun.const_mul r).exp.ennreal_ofReal]

theorem modularMeasure_exp_smul_absolutelyContinuous (z : p.Space μ) (r : ℝ) :
    (p.modularMeasure μ (Real.exp r • z) : Measure Ω) ≪
      (p.modularMeasure μ z : Measure Ω) := by
  rw [modularMeasure_exp_smul]
  exact withDensity_absolutelyContinuous _ _

/-- In particular, positive normalization preserves every modular-measure
almost-everywhere support condition. -/
theorem modularMeasure_smul_absolutelyContinuous_of_pos (z : p.Space μ)
    {c : ℝ} (hc : 0 < c) :
    (p.modularMeasure μ (c • z) : Measure Ω) ≪ (p.modularMeasure μ z : Measure Ω) := by
  simpa only [Real.exp_log hc] using modularMeasure_exp_smul_absolutelyContinuous z (Real.log c)

/-- Absolute-value domination implies domination of the finite modular
measures, and consequently transfers all their a.e. conditions. -/
theorem modularMeasure_mono_of_abs_le {f g : p.Space μ} (hfg : |f| ≤ |g|) :
    (p.modularMeasure μ f : Measure Ω) ≤ (p.modularMeasure μ g : Measure Ω) := by
  apply withDensity_mono
  have hfg' : |f.1| ≤ |g.1| := hfg
  filter_upwards [AEEqFun.coeFn_le.mpr hfg', AEEqFun.coeFn_abs f.1,
    AEEqFun.coeFn_abs g.1] with ω hω hf hg
  apply ENNReal.rpow_le_rpow _ (p.nonneg ω)
  apply ENNReal.ofReal_le_ofReal
  simpa only [hf, hg] using hω

theorem modularMeasure_absolutelyContinuous_of_abs_le {f g : p.Space μ}
    (hfg : |f| ≤ |g|) :
    (p.modularMeasure μ f : Measure Ω) ≪ (p.modularMeasure μ g : Measure Ω) :=
  (modularMeasure_mono_of_abs_le hfg).absolutelyContinuous

end ConditionalKernelsNondividing
