import ConditionalKernelsNondividing.SmallWindowSupports
import ConditionalKernelsNondividing.ModularNormalization

/-! Positive normalized indicators of finite-measure events inside an
arbitrary ambient measure space, and small-window unit witnesses. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal BigOperators

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}

/-- A finite-measure event has a characteristic vector even when the
whole ambient measure is infinite. -/
def finiteEventIndicator (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) : p.Space μ :=
  ⟨aeIndicator s hs (1 : Ω →ₘ[μ] ℝ), by
    change p.modular μ (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)) < ∞
    rw [p.modular_aeIndicator_one μ s hs]
    exact hfin⟩

@[simp]
theorem modular_finiteEventIndicator (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) :
    p.modular μ (finiteEventIndicator (p := p) s hs hfin).1 = μ s :=
  p.modular_aeIndicator_one μ s hs

theorem finiteEventIndicator_nonneg (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) :
    0 ≤ finiteEventIndicator (p := p) s hs hfin := by
  change (0 : Ω →ₘ[μ] ℝ) ≤ aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)
  apply aeIndicator_nonneg s hs
  apply AEEqFun.coeFn_le.mp
  filter_upwards [AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ),
    AEEqFun.coeFn_one (α := Ω) (μ := μ) (β := ℝ)] with ω hz ho
  simpa only [hz, ho, Pi.zero_apply, Pi.one_apply] using (show (0 : ℝ) ≤ 1 from zero_le_one)

theorem finiteEventIndicator_ne_zero (s : Set Ω) (hs : MeasurableSet s)
    (hfin : μ s < ∞) (hpos : 0 < μ s) : finiteEventIndicator (p := p) s hs hfin ≠ 0 := by
  intro hz
  have hmod := modular_finiteEventIndicator (p := p) s hs hfin
  rw [hz] at hmod
  change p.modular μ (0 : Ω →ₘ[μ] ℝ) = μ s at hmod
  rw [p.modular_zero μ] at hmod
  exact hpos.ne' hmod.symm

theorem finiteEventIndicator_supported (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) :
    ∀ᵐ ω ∂μ, (finiteEventIndicator (p := p) s hs hfin).1 ω ≠ 0 → ω ∈ s := by
  filter_upwards [aeIndicator_coeFn s hs (1 : Ω →ₘ[μ] ℝ)] with ω hω hne
  by_contra hnot
  apply hne
  exact hω.trans (indicator_of_notMem hnot _)

def normalizedFiniteEventIndicator (s : Set Ω) (hs : MeasurableSet s) (hfin : μ s < ∞) :
    p.Space μ :=
  ‖finiteEventIndicator (p := p) s hs hfin‖⁻¹ • finiteEventIndicator (p := p) s hs hfin

theorem norm_normalizedFiniteEventIndicator (s : Set Ω) (hs : MeasurableSet s)
    (hfin : μ s < ∞) (hpos : 0 < μ s) :
    ‖normalizedFiniteEventIndicator (p := p) s hs hfin‖ = 1 := by
  rw [normalizedFiniteEventIndicator, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_pos_iff.mpr (finiteEventIndicator_ne_zero s hs hfin hpos)).ne'

theorem normalizedFiniteEventIndicator_nonneg (s : Set Ω) (hs : MeasurableSet s)
    (hfin : μ s < ∞) : 0 ≤ normalizedFiniteEventIndicator (p := p) s hs hfin :=
  smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (finiteEventIndicator_nonneg s hs hfin)

theorem modular_normalizedFiniteEventIndicator (s : Set Ω) (hs : MeasurableSet s)
    (hfin : μ s < ∞) (hpos : 0 < μ s) :
    p.modular μ (normalizedFiniteEventIndicator (p := p) s hs hfin).1 = 1 :=
  modular_eq_one_of_norm_eq_one _ (norm_normalizedFiniteEventIndicator s hs hfin hpos)

theorem normalizedFiniteEventIndicator_supported (s : Set Ω) (hs : MeasurableSet s)
    (hfin : μ s < ∞) :
    ∀ᵐ ω ∂μ, (normalizedFiniteEventIndicator (p := p) s hs hfin).1 ω ≠ 0 → ω ∈ s := by
  let f := finiteEventIndicator (p := p) s hs hfin
  filter_upwards [finiteEventIndicator_supported (p := p) s hs hfin,
    AEEqFun.coeFn_smul ‖f‖⁻¹ f.1] with ω hsω hsmul hne
  apply hsω
  intro hz
  apply hne
  change ((‖f‖⁻¹ : ℝ) • f.1 : Ω →ₘ[μ] ℝ) ω = 0
  rw [hsmul, Pi.smul_apply, hz, smul_zero]

/-- Unit vectors can be localized in any essential exponent window,
with arbitrarily small support and small overlap with a named vector.
Only strict localization and atomlessness of the target are used. -/
theorem exists_unit_exponentWindow_small_indicatorNorm
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t a b : ℝ} (ht : t ∈ K) (ha : a < t) (hb : t < b)
    (g : p.Space μ) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ s : Set Ω, ∃ hs : MeasurableSet s, ∃ v : p.Space μ,
      0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ᵐ ω ∂μ, v.1 ω ≠ 0 → ω ∈ s) ∧
      μ s < η ∧ (∀ ω ∈ s, a < p ω ∧ p ω < b) ∧
      ‖Exponent.Space.indicatorPart p g s hs‖ ≤ ε := by
  obtain ⟨s, hs, hspos, hsfin, hsmass, hwindow, hnorm⟩ :=
    exists_exponentWindow_small_indicatorNorm D hμ hessential ht ha hb g hε hη
  exact ⟨s, hs, normalizedFiniteEventIndicator s hs hsfin,
    normalizedFiniteEventIndicator_nonneg s hs hsfin,
    norm_normalizedFiniteEventIndicator s hs hsfin hspos,
    modular_normalizedFiniteEventIndicator s hs hsfin hspos,
    normalizedFiniteEventIndicator_supported s hs hsfin, hsmass, hwindow, hnorm⟩

/-- The same localized unit witness has small overlap with every
member of a prescribed finite family, using their common absolute
sum as the dominating named vector. -/
theorem exists_unit_exponentWindow_small_familyRestrictions
    {ι : Type*} [Fintype ι]
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t a b : ℝ} (ht : t ∈ K) (ha : a < t) (hb : t < b)
    (f : ι → p.Space μ) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ s : Set Ω, ∃ hs : MeasurableSet s, ∃ v : p.Space μ,
      0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ᵐ ω ∂μ, v.1 ω ≠ 0 → ω ∈ s) ∧
      μ s < η ∧ (∀ ω ∈ s, a < p ω ∧ p ω < b) ∧
      ∀ i, ‖Exponent.Space.indicatorPart p (f i) s hs‖ ≤ ε := by
  let g : p.Space μ := ∑ i, |f i|
  have hg : 0 ≤ g := Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
  have hdom (i : ι) : |f i| ≤ |g| := by
    rw [abs_of_nonneg hg]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
  obtain ⟨s, hs, v, hv, hvnorm, hvmod, hvsupport, hmass, hwindow, hnorm⟩ :=
    exists_unit_exponentWindow_small_indicatorNorm D hμ hessential ht ha hb g hε hη
  exact ⟨s, hs, v, hv, hvnorm, hvmod, hvsupport, hmass, hwindow,
    fun i => (norm_indicatorPart_le_of_abs_le (f i) g (hdom i) hs).trans hnorm⟩

end
end ConditionalKernelsNondividing
