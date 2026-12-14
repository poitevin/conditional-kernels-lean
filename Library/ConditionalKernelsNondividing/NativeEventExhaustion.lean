import ConditionalKernelsNondividing.NativeScalarTruncation

/-! Original event restrictions: literal modular splitting and convergence
along increasing Boolean events covering a vector's support. Event order
is ONLY modulo null sets; no nested representatives or pointwise
convergence certificate is assumed. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}

theorem nativeIndicator_error_ae (f : p.Space μ) (E : Set Ω) (hE : MeasurableSet E) :
    ((f - Exponent.Space.indicatorPart p f E hE).1 : Ω → ℝ) =ᵐ[μ]
      fun x => f.1 x - E.indicator (f.1 : Ω → ℝ) x := by
  filter_upwards [AEEqFun.coeFn_sub f.1 (Exponent.Space.indicatorPart p f E hE).1,
    aeIndicator_coeFn E hE f.1] with x hsub hind
  change (f.1 - (aeIndicator E hE f.1)) x = _
  change (f.1 - aeIndicator E hE f.1) x = f.1 x - (aeIndicator E hE f.1) x at hsub
  rw [hsub]
  rw [hind]

theorem nativeIndicator_error_bound (f : p.Space μ) (E : Set Ω) (hE : MeasurableSet E) :
    ∀ᵐ x ∂μ, |(f - Exponent.Space.indicatorPart p f E hE).1 x| ≤ |f.1 x| := by
  filter_upwards [nativeIndicator_error_ae f E hE] with x hx
  rw [hx]
  by_cases h : x ∈ E <;> simp [h]

/-- Exact original modular additivity on complementary event components. -/
theorem nativeIndicator_modular_splitting (f : p.Space μ) (E : Set Ω) (hE : MeasurableSet E) :
    p.modular μ f.1 = p.modular μ (Exponent.Space.indicatorPart p f E hE).1 +
      p.modular μ (Exponent.Space.indicatorPart p f Eᶜ hE.compl).1 := by
  change p.modular μ f.1 = p.modular μ (aeIndicator E hE f.1) +
    p.modular μ (aeIndicator Eᶜ hE.compl f.1)
  rw [p.modular_indicatorPart, p.modular_indicatorPart]
  have h := measure_add_measure_compl (μ := μ.withDensity (variablePower p f.1)) hE
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
  exact h.symm

variable (f : p.Space μ) (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
  (hmono : ∀ n m, n ≤ m → E n ≤ᵐ[μ] E m)
  (hcover : ∀ᵐ x ∂μ, f.1 x ≠ 0 → x ∈ ⋃ n, E n)

include hmono hcover in
/-- AE pointwise convergence is DERIVED from original Boolean event
order and the original countable support cover. -/
theorem nativeIndicator_exhaustion_error_ae_tendsto_zero :
    ∀ᵐ x ∂μ, Tendsto (fun n => (f - Exponent.Space.indicatorPart p f (E n) (hE n)).1 x)
      atTop (𝓝 0) := by
  have hall := ae_all_iff.mpr fun n => nativeIndicator_error_ae f (E n) (hE n)
  have hmon : ∀ᵐ x ∂μ, ∀ n m, n ≤ m → x ∈ E n → x ∈ E m := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm : n ≤ m
    · exact (hmono n m hnm).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hn => False.elim (hnm hn)
  filter_upwards [hall, hmon, hcover] with x hx hm hc
  have hzero : ∀ᶠ n : ℕ in atTop,
      (f - Exponent.Space.indicatorPart p f (E n) (hE n)).1 x = 0 := by
    by_cases hf0 : f.1 x = 0
    · exact Eventually.of_forall fun n => by rw [hx n]; simp [hf0]
    · obtain ⟨N, hN⟩ := mem_iUnion.mp (hc hf0)
      refine eventually_atTop.mpr ⟨N, ?_⟩
      intro n hn
      rw [hx n, indicator_of_mem (hm N n hn hN), sub_self]
  exact (tendsto_congr' hzero).mpr tendsto_const_nhds

include hmono hcover in
theorem nativeIndicator_exhaustion_error_tendsto_zero :
    Tendsto (fun n => f - Exponent.Space.indicatorPart p f (E n) (hE n)) atTop (𝓝 0) :=
  tendsto_zero_of_ae_tendsto_zero_of_dominated _ f
    (fun n => nativeIndicator_error_bound f (E n) (hE n))
    (nativeIndicator_exhaustion_error_ae_tendsto_zero f E hE hmono hcover)

include hmono hcover in
theorem nativeIndicator_exhaustion_tendsto :
    Tendsto (fun n => Exponent.Space.indicatorPart p f (E n) (hE n)) atTop (𝓝 f) := by
  have h := (tendsto_const_nhds (x := f)).sub
    (nativeIndicator_exhaustion_error_tendsto_zero f E hE hmono hcover)
  simpa only [sub_sub_cancel, sub_zero] using h

include hmono hcover in
theorem nativeIndicator_exhaustion_modular_error_tendsto_zero :
    Tendsto (fun n => p.modular μ (f - Exponent.Space.indicatorPart p f (E n) (hE n)).1)
      atTop (𝓝 0) :=
  modular_tendsto_zero_of_native_tendsto_zero _
    (nativeIndicator_exhaustion_error_tendsto_zero f E hE hmono hcover)

end ConditionalKernelsNondividing
