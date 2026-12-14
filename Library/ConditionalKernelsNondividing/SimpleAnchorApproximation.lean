import ConditionalKernelsNondividing.SignedSimpleApproximation
import ConditionalKernelsNondividing.ModularDominatedConvergence
import ConditionalKernelsNondividing.ProjectiveMultiples

/-! Concrete norm-controlled approximation by finite simple multiples
of an anchor, on arbitrary measurable source spaces. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
open scoped ENNReal Topology

noncomputable section

/-- A measurable anchor ratio has finite signed simple approximants
whose products remain in the exact source norm ball and converge in
Luxemburg norm. No positivity or nonzero-anchor hypothesis is needed
once the product identity is given. -/
theorem exists_tendsto_simpleAnchorMultiples
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    (a z : p.Space μ) (r : Ω → ℝ) (hr : Measurable r)
    (hproduct : (z.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * r ω) :
    ∃ s : ℕ → SimpleFunc Ω ℝ, ∃ u : ℕ → p.Space μ,
      (∀ n ω, |s n ω| ≤ |r ω|) ∧
      (∀ n, ((u n).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * s n ω) ∧
      (∀ n, ‖u n‖ ≤ ‖z‖) ∧ Tendsto u atTop (𝓝 z) := by
  let s := signedSimpleApprox r
  have hmeas (n : ℕ) : Measurable (fun ω => a.1 ω * s n ω) :=
    a.1.measurable.mul (s n).measurable
  let raw (n : ℕ) : Ω →ₘ[μ] ℝ := AEEqFun.mk _ (hmeas n).aestronglyMeasurable
  have hraw (n : ℕ) : (raw n : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * s n ω :=
    AEEqFun.coeFn_mk _ _
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, |raw n ω| ≤ |z.1 ω| := by
    filter_upwards [hraw n, hproduct] with ω hu hz
    rw [hu, hz, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_signedSimpleApprox_le r hr n ω) (abs_nonneg _)
  have hdom (n : ℕ) : |raw n| ≤ |z.1| := by
    apply AEEqFun.coeFn_le.mp
    filter_upwards [hbound n, AEEqFun.coeFn_abs (raw n), AEEqFun.coeFn_abs z.1] with ω hω hu hz
    simpa only [hu, hz] using hω
  let u (n : ℕ) : p.Space μ := ⟨raw n, Exponent.memFinite_mono_abs (hdom n) z.property⟩
  have hnorm (n : ℕ) : ‖u n‖ ≤ ‖z‖ := norm_le_norm_of_abs_le_abs (hdom n)
  let error (n : ℕ) : p.Space μ := u n - z
  have herrbound (n : ℕ) : ∀ᵐ ω ∂μ,
      |(error n).1 ω| ≤ |((2 : ℝ) • z : p.Space μ).1 ω| := by
    filter_upwards [hbound n, AEEqFun.coeFn_sub (u n).1 z.1,
      AEEqFun.coeFn_smul (2 : ℝ) z.1] with ω hω hsub hsmul
    change |((u n).1 - z.1) ω| ≤ |((2 : ℝ) • z.1) ω|
    rw [hsub, hsmul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (abs_sub _ _).trans (by change |raw n ω| + |z.1 ω| ≤ 2 * |z.1 ω|; linarith)
  have hrawall : ∀ᵐ ω ∂μ, ∀ n, (u n).1 ω = a.1 ω * s n ω :=
    ae_all_iff.mpr hraw
  have hsuball : ∀ᵐ ω ∂μ, ∀ n, (error n).1 ω = (u n).1 ω - z.1 ω :=
    ae_all_iff.mpr fun n => AEEqFun.coeFn_sub (u n).1 z.1
  have herrlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (error n).1 ω) atTop (𝓝 0) := by
    filter_upwards [hrawall, hsuball, hproduct] with ω hrawω hsubω hz
    have h := ((tendsto_signedSimpleApprox r hr ω).const_mul (a.1 ω)).sub_const (z.1 ω)
    simpa only [hsubω, hrawω, hz, sub_self] using h
  have herr := tendsto_zero_of_ae_tendsto_zero_of_dominated error ((2 : ℝ) • z) herrbound herrlim
  refine ⟨s, u, abs_signedSimpleApprox_le r hr, hraw, hnorm, ?_⟩
  simpa only [error, sub_add_cancel, zero_add] using herr.add (tendsto_const_nhds (x := z))

/-- Every vector in an anchor's principal band admits finite simple
ratio approximants in its exact original norm ball. The anchor may
vanish and need not be positive. -/
theorem exists_tendsto_simpleAnchorMultiples_of_mem_principalBand
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    (a z : p.Space μ) (hz : z ∈ principalBand a) :
    ∃ s : ℕ → SimpleFunc Ω ℝ, ∃ u : ℕ → p.Space μ,
      (∀ n ω, |s n ω| ≤ |z.1 ω / a.1 ω|) ∧
      (∀ n, ((u n).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * s n ω) ∧
      (∀ n, ‖u n‖ ≤ ‖z‖) ∧ Tendsto u atTop (𝓝 z) := by
  let r (ω : Ω) := z.1 ω / a.1 ω
  have hr : Measurable r := z.1.measurable.div a.1.measurable
  have hproduct : (z.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * r ω := by
    filter_upwards [mem_principalBand_iff_ae_vanishes.mp hz] with ω hω
    by_cases ha : a.1 ω = 0
    · simp only [r, ha, hω ha, zero_div, mul_zero]
    · dsimp [r]
      field_simp
  exact exists_tendsto_simpleAnchorMultiples a z r hr hproduct

end
end ConditionalKernelsNondividing
