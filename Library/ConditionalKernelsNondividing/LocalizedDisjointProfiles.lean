import ConditionalKernelsNondividing.LocalizedPowerProfiles

/-! Localized power-profile witnesses with small actual lattice
disjointness defects against a finite named family. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis
open scoped ENNReal

/-- Support inside an event bounds a lattice overlap by the restriction
of the other vector to that event. -/
theorem norm_abs_inf_le_indicatorPart_of_supported
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    (f v : p.Space μ) {s : Set Ω} (hs : MeasurableSet s)
    (hv : ∀ᵐ ω ∂μ, v.1 ω ≠ 0 → ω ∈ s) :
    ‖|f| ⊓ |v|‖ ≤ ‖Exponent.Space.indicatorPart p f s hs‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (le_inf (abs_nonneg f) (abs_nonneg v))]
  change |f.1| ⊓ |v.1| ≤ |aeIndicator s hs f.1|
  apply AEEqFun.coeFn_le.mp
  filter_upwards [hv, AEEqFun.coeFn_inf |f.1| |v.1|,
    AEEqFun.coeFn_abs f.1, AEEqFun.coeFn_abs v.1,
    AEEqFun.coeFn_abs (aeIndicator s hs f.1), aeIndicator_coeFn s hs f.1]
    with ω hvω hinf hfω hvabs hpart hind
  simp only [hinf, hfω, hvabs, hpart, hind]
  by_cases hmem : ω ∈ s
  · rw [Set.indicator_of_mem hmem]
    exact min_le_left _ _
  · have hz : v.1 ω = 0 := by
      by_contra hne
      exact hmem (hvω hne)
    simp only [Set.indicator_of_notMem hmem, hz, abs_zero]
    exact min_le_right _ _

/-- Every essential exponent has finite-test unit witnesses whose
actual lattice disjointness defects against a finite named tuple are
as small as prescribed. This is an analytic finite-satisfiability
input; exact fresh realization still requires saturation. -/
theorem exists_unit_powerProfile_small_disjointnessDefects
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {p : Exponent Ω} {μ : Measure Ω}
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K) {t : ℝ} (ht : t ∈ K)
    {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (f : ι → p.Space μ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ v : p.Space μ, 0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ i, |p.realModular μ (c i • v) - c i ^ t| < ε) ∧
      ∀ j, ‖|f j| ⊓ |v|‖ ≤ τ := by
  obtain ⟨s, hs, v, hv, hvnorm, hvmod, hvsupport, _, htests, hrestr⟩ :=
    exists_localized_unit_approx_powerProfile D hμ hessential ht c hc f hε hτ
      (η := 1) (by simp)
  exact ⟨v, hv, hvnorm, hvmod, htests,
    fun j => (norm_abs_inf_le_indicatorPart_of_supported (f j) v hs hvsupport).trans (hrestr j)⟩

end ConditionalKernelsNondividing
