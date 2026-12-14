import ConditionalKernelsNondividing.ModularNormConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Dominated a.e. convergence implies Luxemburg norm convergence.
The dominating vector has finite modular, and bounded exponents give
finite modular for every scalar multiple needed by the norm criterion. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis
open scoped ENNReal Topology

/-- A sequence dominated in absolute value by a finite-modular vector
and converging a.e. to zero converges to zero in Luxemburg norm. Neither
finiteness nor localizability of the underlying measure is required. -/
theorem tendsto_zero_of_ae_tendsto_zero_of_dominated
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    (f : ℕ → p.Space μ) (g : p.Space μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |(f n).1 ω| ≤ |g.1 ω|)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (f n).1 ω) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have htests (c : ℚ) (_hc : 0 < c) :
      Tendsto (fun n => p.realModular μ ((c : ℝ) • f n)) atTop
        (𝓝 (p.realModular μ ((c : ℝ) • (0 : p.Space μ)))) := by
    let F (n : ℕ) (ω : Ω) :=
      variablePower p (((c : ℝ) • (f n).1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω
    let G (ω : Ω) := variablePower p (((c : ℝ) • g.1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω
    have hmeas (n : ℕ) : Measurable (F n) :=
      variablePower_measurable p.measurable_toFun ((c : ℝ) • (f n).1).measurable p.one_le
    have hdom (n : ℕ) : F n ≤ᵐ[μ] G := by
      filter_upwards [hbound n, AEEqFun.coeFn_smul (c : ℝ) (f n).1,
        AEEqFun.coeFn_smul (c : ℝ) g.1] with ω hω hf hg
      change ENNReal.ofReal |((c : ℝ) • (f n).1) ω| ^ p ω ≤
        ENNReal.ofReal |((c : ℝ) • g.1) ω| ^ p ω
      simp only [hf, hg, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hω (abs_nonneg (c : ℝ)))) (p.nonneg ω)
    have hfin : (∫⁻ ω, G ω ∂μ) ≠ ∞ := by
      change p.modular μ ((c : ℝ) • g : p.Space μ).1 ≠ ∞
      exact ((c : ℝ) • g : p.Space μ).property.ne
    have hsmul : ∀ᵐ ω ∂μ, ∀ n,
        ((c : ℝ) • (f n).1) ω = (c : ℝ) * (f n).1 ω :=
      ae_all_iff.mpr fun n => AEEqFun.coeFn_smul (c : ℝ) (f n).1
    have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
      filter_upwards [hlim, hsmul] with ω hω hsmulω
      have hscaled : Tendsto (fun n => ((c : ℝ) • (f n).1) ω) atTop (𝓝 0) := by
        simpa only [hsmulω, mul_zero] using hω.const_mul (c : ℝ)
      have h := (ENNReal.continuous_rpow_const (y := p ω)).tendsto
        (ENNReal.ofReal |(0 : ℝ)|) |>.comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hscaled.abs)
      simpa only [abs_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))] using h
    have hmod : Tendsto (fun n => p.modular μ ((c : ℝ) • f n : p.Space μ).1)
        atTop (𝓝 0) := by
      change Tendsto (fun n => ∫⁻ ω, F n ω ∂μ) atTop (𝓝 0)
      simpa only [lintegral_zero] using
        (tendsto_lintegral_of_dominated_convergence G hmeas hdom hfin hpoint)
    have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hmod
    rw [smul_zero]
    change Tendsto (fun n => (p.modular μ ((c : ℝ) • f n : p.Space μ).1).toReal)
      atTop (𝓝 (p.modular μ (0 : Ω →ₘ[μ] ℝ)).toReal)
    rw [p.modular_zero μ, ENNReal.toReal_zero]
    exact hreal
  have hnorm := tendsto_norm_of_rat_scaled_modulars_tendsto (f := (0 : p.Space μ)) htests
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_zero] using hnorm)

end ConditionalKernelsNondividing
