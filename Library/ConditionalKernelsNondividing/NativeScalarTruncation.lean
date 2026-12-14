import ConditionalKernelsNondividing.ModularScalingBackground
import ConditionalKernelsNondividing.ModularDominatedConvergence

/-! Literal real truncations to [-N,N] of the ORIGINAL native vector,
including infinite ambient measures where a nonzero constant need not
be a vector. The actual truncated vector and dominated errors are
constructed, and both original norm and modular convergence are derived. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

noncomputable section

def scalarTruncation (N x : ℝ) : ℝ := max (-N) (min N x)

theorem continuous_scalarTruncation (N : ℝ) : Continuous (scalarTruncation N) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem scalarTruncation_abs_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    |scalarTruncation N x| ≤ |x| := by
  apply abs_le.mpr
  constructor
  · exact (le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hN) (neg_abs_le x)).trans
      (le_max_right (-N) (min N x))
  · exact max_le ((neg_nonpos.mpr hN).trans (abs_nonneg x))
      ((min_le_right N x).trans (le_abs_self x))

theorem scalarTruncation_error_abs_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) :
    |x - scalarTruncation N x| ≤ |x| := by
  have hlo : x - |x| ≤ scalarTruncation N x :=
    (le_min ((sub_nonpos.mpr (le_abs_self x)).trans hN)
      (sub_le_self x (abs_nonneg x))).trans (le_max_right (-N) (min N x))
  have hhi : scalarTruncation N x ≤ x + |x| := by
    apply max_le
    · linarith [neg_abs_le x]
    · exact (min_le_right N x).trans (le_add_of_nonneg_right (abs_nonneg x))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem scalarTruncation_eventually_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, scalarTruncation (n : ℝ) x = x := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  have hb : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hxlo : -(n : ℝ) ≤ x := by linarith [neg_abs_le x]
  simp only [scalarTruncation, min_eq_right ((le_abs_self x).trans hb), max_eq_right hxlo]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}

def nativeRealTruncation (f : p.Space μ) (N : ℝ) (hN : 0 ≤ N) : p.Space μ := by
  refine ⟨AEEqFun.comp (scalarTruncation N) (continuous_scalarTruncation N) f.1, ?_⟩
  change p.modular μ (AEEqFun.comp (scalarTruncation N) (continuous_scalarTruncation N) f.1) < ∞
  apply lt_of_le_of_lt _ f.property
  apply Nakano.Analysis.modular_mono (p : Ω → ℝ) _ _ (ae_of_all μ p.nonneg)
  filter_upwards [AEEqFun.coeFn_comp (scalarTruncation N) (continuous_scalarTruncation N) f.1]
    with x hx
  rw [hx]
  exact scalarTruncation_abs_le hN (f.1 x)

theorem nativeRealTruncation_ae (f : p.Space μ) (N : ℝ) (hN : 0 ≤ N) :
    ((nativeRealTruncation f N hN).1 : Ω → ℝ) =ᵐ[μ] fun x => scalarTruncation N (f.1 x) :=
  AEEqFun.coeFn_comp (scalarTruncation N) (continuous_scalarTruncation N) f.1

theorem nativeRealTruncation_error_ae (f : p.Space μ) (N : ℝ) (hN : 0 ≤ N) :
    ((f - nativeRealTruncation f N hN).1 : Ω → ℝ) =ᵐ[μ]
      fun x => f.1 x - scalarTruncation N (f.1 x) := by
  filter_upwards [AEEqFun.coeFn_sub f.1 (nativeRealTruncation f N hN).1,
    nativeRealTruncation_ae f N hN] with x hsub htrunc
  change (f.1 - (nativeRealTruncation f N hN).1) x = _
  rw [hsub]
  change f.1 x - (nativeRealTruncation f N hN).1 x = _
  rw [htrunc]

theorem nativeRealTruncation_error_bound (f : p.Space μ) (N : ℝ) (hN : 0 ≤ N) :
    ∀ᵐ x ∂μ, |(f - nativeRealTruncation f N hN).1 x| ≤ |f.1 x| := by
  filter_upwards [nativeRealTruncation_error_ae f N hN] with x hx
  rw [hx]
  exact scalarTruncation_error_abs_le hN (f.1 x)

/-- No boundedness/integrability convergence certificate is supplied:
the SAME original truncation errors are derived to converge pointwise AE. -/
theorem nativeRealTruncation_error_ae_tendsto_zero (f : p.Space μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (f - nativeRealTruncation f n (by positivity)).1 x)
      atTop (𝓝 0) := by
  have hall := ae_all_iff.mpr fun n : ℕ => nativeRealTruncation_error_ae f n (by positivity)
  filter_upwards [hall] with x hx
  have hzero : ∀ᶠ n : ℕ in atTop,
      (f - nativeRealTruncation f n (by positivity)).1 x = 0 := by
    filter_upwards [scalarTruncation_eventually_eq (f.1 x)] with n hn
    rw [hx n, hn, sub_self]
  exact (tendsto_congr' hzero).mpr tendsto_const_nhds

theorem nativeRealTruncation_error_tendsto_zero (f : p.Space μ) :
    Tendsto (fun n : ℕ => f - nativeRealTruncation f n (by positivity)) atTop (𝓝 0) :=
  tendsto_zero_of_ae_tendsto_zero_of_dominated _ f
    (fun n => nativeRealTruncation_error_bound f n (by positivity))
    (nativeRealTruncation_error_ae_tendsto_zero f)

theorem nativeRealTruncation_tendsto (f : p.Space μ) :
    Tendsto (fun n : ℕ => nativeRealTruncation f n (by positivity)) atTop (𝓝 f) := by
  have h := (tendsto_const_nhds (x := f)).sub (nativeRealTruncation_error_tendsto_zero f)
  simpa only [sub_sub_cancel, sub_zero] using h

/-- A reusable consequence using only the internally available native
exponent bounds, not a supplied model/language normalization. -/
theorem modular_tendsto_zero_of_native_tendsto_zero {ι : Type*} (f : ι → p.Space μ)
    {l : Filter ι} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i => p.modular μ (f i).1) l (𝓝 0) :=
  (tendsto_zero_iff_modular_tendsto_zero
    ⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩
    (ae_of_all μ fun x => ⟨p.lower_le x, p.le_upper x⟩) f l).mp hf

theorem nativeRealTruncation_modular_error_tendsto_zero (f : p.Space μ) :
    Tendsto (fun n : ℕ => p.modular μ (f - nativeRealTruncation f n (by positivity)).1)
      atTop (𝓝 0) :=
  modular_tendsto_zero_of_native_tendsto_zero _ (nativeRealTruncation_error_tendsto_zero f)

end
end ConditionalKernelsNondividing
