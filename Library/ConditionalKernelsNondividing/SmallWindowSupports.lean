import ConditionalKernelsNondividing.ProjectiveMultiples
import Axioms2.SigmaMeasure
import Nakano.Analysis.EssentialRange

/-! Positive finite exponent-window supports with small restrictions
of a prescribed Nakano vector. No globally finite base is required. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}

/-- Strict localization supplies a finite positive piece of every
positive measurable set. -/
theorem exists_finite_positive_subset_of_strictLocalization
    (D : Axioms2.StrictLocalization μ) {s : Set Ω} (hs : MeasurableSet s)
    (hspos : 0 < μ s) :
    ∃ t : Set Ω, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < ∞ := by
  have hi : ∃ i, μ (s ∩ D.piece i) ≠ 0 := by
    by_contra! hzero
    have hz : μ s = 0 := by
      rw [D.measure_eq_tsum hs]
      simp [hzero]
    exact hspos.ne' hz
  obtain ⟨i, hi⟩ := hi
  exact ⟨s ∩ D.piece i, hs.inter (D.measurableSet_piece i), inter_subset_left,
    bot_lt_iff_ne_bot.mpr hi,
    (measure_mono inter_subset_right).trans_lt (D.measure_piece_lt_top i)⟩

/-- Scalar multiplication commutes with measurable restriction. -/
theorem smul_indicatorPart_eq (c : ℝ) (f : p.Space μ) {s : Set Ω} (hs : MeasurableSet s) :
    c • Exponent.Space.indicatorPart p f s hs = Exponent.Space.indicatorPart p (c • f) s hs := by
  apply Subtype.ext
  apply AEEqFun.ext
  change (c • aeIndicator s hs f.1 : Ω →ₘ[μ] ℝ) =ᵐ[μ] aeIndicator s hs (c • f.1)
  filter_upwards [AEEqFun.coeFn_smul c (aeIndicator s hs f.1),
    AEEqFun.coeFn_smul c f.1, aeIndicator_coeFn s hs f.1,
    aeIndicator_coeFn s hs (c • f.1)] with ω hl hr hl' hr'
  rw [hl, hr', Pi.smul_apply, hl']
  by_cases hmem : ω ∈ s
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, hr, Pi.smul_apply]
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, smul_zero]

/-- Restricting both vectors to the same event preserves an absolute
order bound, and therefore the associated norm bound. -/
theorem norm_indicatorPart_le_of_abs_le (f g : p.Space μ) (hfg : |f| ≤ |g|)
    {s : Set Ω} (hs : MeasurableSet s) :
    ‖Exponent.Space.indicatorPart p f s hs‖ ≤ ‖Exponent.Space.indicatorPart p g s hs‖ := by
  have hpoint : ∀ᵐ ω ∂μ, |f.1 ω| ≤ |g.1 ω| := by
    filter_upwards [AEEqFun.coeFn_le.mpr (show |f.1| ≤ |g.1| from hfg),
      AEEqFun.coeFn_abs f.1, AEEqFun.coeFn_abs g.1] with ω hω hf hg
    simpa only [hf, hg] using hω
  apply norm_le_norm_of_abs_le_abs
  change |aeIndicator s hs f.1| ≤ |aeIndicator s hs g.1|
  apply AEEqFun.coeFn_le.mp
  filter_upwards [hpoint, AEEqFun.coeFn_abs (aeIndicator s hs f.1),
    AEEqFun.coeFn_abs (aeIndicator s hs g.1), aeIndicator_coeFn s hs f.1,
    aeIndicator_coeFn s hs g.1] with ω hω hf hg hf' hg'
  rw [hf, hg, hf', hg']
  by_cases hmem : ω ∈ s
  · simpa only [indicator_of_mem hmem] using hω
  · simp only [indicator_of_notMem hmem, abs_zero, le_refl]

/-- Atomless selection and absolute continuity of the scaled modular
give a positive small subset on which a named vector has small norm. -/
theorem exists_positive_subset_small_indicatorNorm
    (hμ : IsAtomlessMeasure μ) {s : Set Ω} (hs : MeasurableSet s)
    (hspos : 0 < μ s) (hsfin : μ s < ∞) (f : p.Space μ)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ t : Set Ω, ∃ ht : MeasurableSet t,
      t ⊆ s ∧ 0 < μ t ∧ μ t < ∞ ∧ μ t < η ∧
        ‖Exponent.Space.indicatorPart p f t ht‖ ≤ ε := by
  let g : p.Space μ := ε⁻¹ • f
  have hgfin : (∫⁻ ω, variablePower p g.1 ω ∂μ) ≠ ∞ := g.property.ne
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hgfin
    (by simp : (1 : ℝ≥0∞) ≠ 0)
  let d := min δ (min η 1)
  have hdpos : 0 < d := lt_min hδ (lt_min hη zero_lt_one)
  have hdfin : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((min_le_right δ _).trans (min_le_right η 1))
  have hsreal : 0 < μ.real s := ENNReal.toReal_pos hspos.ne' hsfin.ne
  obtain ⟨t, ht, hts, htpos, htlt⟩ := hμ.exists_subset_measureReal_lt hs hsreal hsfin.ne
    (ENNReal.toReal_pos hdpos.ne' hdfin)
  have htfin : μ t < ∞ := (measure_mono hts).trans_lt hsfin
  have htd : μ t < d := (ENNReal.toReal_lt_toReal htfin.ne hdfin).mp htlt
  have hmod : p.modular μ (ε⁻¹ • Exponent.Space.indicatorPart p f t ht : p.Space μ).1 ≤ 1 := by
    rw [smul_indicatorPart_eq ε⁻¹ f ht, Exponent.Space.coe_indicatorPart, p.modular_indicatorPart]
    change (μ.withDensity (variablePower p g.1)) t ≤ 1
    rw [withDensity_apply _ ht]
    exact (hsmall t (htd.trans_le (min_le_left δ _))).le
  have hn := (p.luxemburgGauge_le_one_iff_modular_le_one μ _).mpr hmod
  change ‖ε⁻¹ • Exponent.Space.indicatorPart p f t ht‖ ≤ 1 at hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hn
  refine ⟨t, ht, hts, (ENNReal.toReal_pos_iff.mp htpos).1, htfin,
    htd.trans_le ((min_le_right δ _).trans (min_le_left η 1)), ?_⟩
  exact (inv_mul_le_one₀ hε).mp hn

/-- Essential exponent windows admit positive finite supports as small
as prescribed, while every restriction of the chosen named vector has
norm at most the requested tolerance. -/
theorem exists_exponentWindow_small_indicatorNorm
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t a b : ℝ} (ht : t ∈ K) (ha : a < t) (hb : t < b)
    (f : p.Space μ) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ s : Set Ω, ∃ hs : MeasurableSet s,
      0 < μ s ∧ μ s < ∞ ∧ μ s < η ∧
      (∀ ω ∈ s, a < p ω ∧ p ω < b) ∧
      ‖Exponent.Space.indicatorPart p f s hs‖ ≤ ε := by
  obtain ⟨W, hW, hWpos, hwindow⟩ :=
    p.exists_positive_measure_exponent_between μ hessential ht ha hb
  obtain ⟨S, hS, hSW, hSpos, hSfin⟩ :=
    exists_finite_positive_subset_of_strictLocalization D hW hWpos
  obtain ⟨s, hs, hsS, hspos, hsfin, hsmass, hnorm⟩ :=
    exists_positive_subset_small_indicatorNorm hμ hS hSpos hSfin f hε hη
  exact ⟨s, hs, hspos, hsfin, hsmass, fun ω hω => hwindow ω (hSW (hsS hω)), hnorm⟩

end ConditionalKernelsNondividing
