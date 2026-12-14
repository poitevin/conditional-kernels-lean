import Axioms2.SigmaMeasure
import Nakano.Analysis.ModularLaplace
import Nakano.Analysis.FiniteDisjointSpan
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Finite positive sections and prescribed modular masses on atomless bases. -/

namespace Axioms2

open MeasureTheory Set Nakano.Analysis
open scoped ENNReal

namespace StrictLocalization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : StrictLocalization μ)

include D

/-- A positive measurable set meets some finite piece in positive measure. -/
theorem exists_finite_positive_subset {s : Set Ω} (hs : MeasurableSet s)
    (hpos : 0 < μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < ∞ := by
  have hex : ∃ i, μ (s ∩ D.piece i) ≠ 0 := by
    by_contra! h
    exact hpos.ne' ((D.measure_eq_tsum hs).trans (ENNReal.tsum_eq_zero.mpr h))
  obtain ⟨i, hi⟩ := hex
  exact ⟨s ∩ D.piece i, inter_subset_left, hs.inter (D.measurableSet_piece i),
    bot_lt_iff_ne_bot.mpr hi, (measure_mono inter_subset_right).trans_lt (D.measure_piece_lt_top i)⟩

end StrictLocalization

section Density

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ≥0∞}

private theorem withDensity_atomless_of_finite_sections (hμ : IsAtomlessMeasure μ)
    (hf : Measurable f)
    (hsections : ∀ s, MeasurableSet s → (μ.withDensity f) s ≠ 0 →
      ∃ b ⊆ s, MeasurableSet b ∧ (μ.withDensity f) b ≠ 0 ∧ μ b < ∞) :
    IsAtomlessMeasure (μ.withDensity f) := by
  let ν := μ.withDensity f
  intro s hs hspos hsfin
  have hsne : ν s ≠ 0 := (ENNReal.toReal_pos_iff.mp hspos).1.ne'
  obtain ⟨b, hbs, hb, hbν, hbfin⟩ := hsections s hs hsne
  letI : IsFiniteMeasure (μ.restrict b) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbfin⟩
  have hνb : IsAtomlessMeasure (ν.restrict b) := by
    rw [show ν = μ.withDensity f from rfl, restrict_withDensity hb]
    exact (hμ.restrict b hb).withDensity hf
  have hνbfin : ν b ≠ ∞ := measure_ne_top_of_subset hbs hsfin
  have hpos : 0 < (ν.restrict b).real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hbν hνbfin
  obtain ⟨t, ht, _, htpos, htlt⟩ := hνb MeasurableSet.univ hpos
    (by rwa [Measure.restrict_apply_univ])
  have hpos' : 0 < ν.real (t ∩ b) := by
    simpa only [measureReal_def, Measure.restrict_apply ht] using htpos
  have hlt' : ν.real (t ∩ b) < ν.real b := by
    simpa only [measureReal_def, Measure.restrict_apply ht, Measure.restrict_apply_univ] using htlt
  exact ⟨t ∩ b, ht.inter hb, inter_subset_right.trans hbs, hpos',
    hlt'.trans_le (measureReal_mono hbs hsfin)⟩

/-- A density of finite integral gives an atomless weighted measure on
any atomless base. Its positive level sets have finite base measure. -/
theorem withDensity_atomless_of_lintegral_ne_top (hμ : IsAtomlessMeasure μ)
    (hf : Measurable f) (hfin : (∫⁻ ω, f ω ∂μ) ≠ ∞) :
    IsAtomlessMeasure (μ.withDensity f) := by
  apply withDensity_atomless_of_finite_sections hμ hf
  intro s hs hsne
  let level (n : ℕ) := s ∩ {ω | ((n : ℝ≥0∞)⁻¹) ≤ f ω}
  have hthreshold (n : ℕ) : 0 < ((n : ℝ≥0∞)⁻¹) :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  have hcover : (⋃ n, level n) = {ω | f ω ≠ 0} ∩ s := by
    ext ω
    constructor
    · intro h
      obtain ⟨n, hωs, hω⟩ := mem_iUnion.mp h
      exact ⟨(ne_of_gt ((hthreshold n).trans_le hω)), hωs⟩
    · rintro ⟨hω, hωs⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hω
      exact mem_iUnion.mpr ⟨n, hωs, hn.le⟩
  have hne : μ (⋃ n, level n) ≠ 0 := by
    rw [hcover]
    exact fun h => hsne ((withDensity_apply_eq_zero hf).mpr h)
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  have hsubset : level n ⊆ {ω | ((n : ℝ≥0∞)⁻¹) ≤ f ω} := inter_subset_right
  have hbound := (mul_le_mul_right (measure_mono (μ := μ) hsubset) ((n : ℝ≥0∞)⁻¹)).trans
    (mul_meas_ge_le_lintegral hf ((n : ℝ≥0∞)⁻¹))
  have hnfin : μ (level n) < ∞ := by
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top (hthreshold n).ne'] at hbound
    exact hfin (top_le_iff.mp hbound)
  have hweighted : (μ.withDensity f) (level n) ≠ 0 := by
    intro h
    have hz := (withDensity_apply_eq_zero hf).mp h
    have hsupport : level n ⊆ {ω | f ω ≠ 0} :=
      fun ω hω => ne_of_gt ((hthreshold n).trans_le hω.2)
    rw [inter_eq_right.mpr hsupport] at hz
    exact hn.ne' hz
  exact ⟨level n, inter_subset_left, hs.inter (measurableSet_le measurable_const hf),
    hweighted, hnfin⟩

end Density

namespace StrictLocalization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : StrictLocalization μ)

include D in
/-- Atomlessness of a strictly localizable base passes to measurable densities. -/
theorem withDensity_atomless (hμ : IsAtomlessMeasure μ)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    IsAtomlessMeasure (μ.withDensity f) := by
  apply withDensity_atomless_of_finite_sections hμ hf
  intro s hs hsne
  let a : Set Ω := {ω | f ω ≠ 0} ∩ s
  have ha : MeasurableSet a := (measurableSet_support hf).inter hs
  have hapos : 0 < μ a := bot_lt_iff_ne_bot.mpr fun h =>
    hsne ((withDensity_apply_eq_zero hf).mpr h)
  obtain ⟨b, hba, hb, hbpos, hbfin⟩ := D.exists_finite_positive_subset ha hapos
  refine ⟨b, hba.trans inter_subset_right, hb, ?_, hbfin⟩
  intro h
  have hbzero := (withDensity_apply_eq_zero hf).mp h
  rw [inter_eq_right.mpr (hba.trans inter_subset_left)] at hbzero
  exact hbpos.ne' hbzero

end StrictLocalization

section ModularSplit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite-modular vector on an atomless base has
complementary indicator pieces of any prescribed modular proportions. -/
theorem exists_indicatorPart_modular_split (hμ : IsAtomlessMeasure μ)
    (p : Exponent Ω) (f : p.Space μ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∃ (s : Set Ω) (hs : MeasurableSet s),
      p.realModular μ (Exponent.Space.indicatorPart p f s hs) = τ * p.realModular μ f ∧
      p.realModular μ (Exponent.Space.indicatorPart p f sᶜ hs.compl) =
        (1 - τ) * p.realModular μ f := by
  let ν : Measure Ω := p.modularMeasure μ f
  have hν : IsAtomlessMeasure ν :=
    withDensity_atomless_of_lintegral_ne_top hμ
      (variablePower_measurable p.measurable_toFun f.1.measurable p.one_le) f.property.ne
  have hνfin : ν univ ≠ ∞ := by
    change (p.modularMeasure μ f : Measure Ω) univ ≠ ∞
    rw [p.modularMeasure_univ]
    exact f.property.ne
  have hνuniv : ν.real univ = p.realModular μ f := p.modularMeasure_real_univ μ f
  obtain ⟨s, hs, _, hsmass⟩ := hν.exists_subset_measureReal_eq MeasurableSet.univ hνfin
    (mul_nonneg hτ0 measureReal_nonneg) (mul_le_of_le_one_left measureReal_nonneg hτ1)
  have hmass (t : Set Ω) (ht : MeasurableSet t) :
      p.realModular μ (Exponent.Space.indicatorPart p f t ht) = ν.real t := by
    change (p.modular μ (aeIndicator t ht f.1)).toReal = _
    rw [p.modular_indicatorPart]
    rfl
  refine ⟨s, hs, ?_, ?_⟩
  · rw [hmass s hs, hsmass, hνuniv]
  · have hcomp : ν.real sᶜ = ν.real univ - ν.real s := by
      simpa only [diff_eq, univ_inter] using measureReal_diff (subset_univ s) hs hνfin
    rw [hmass sᶜ hs.compl, hcomp, hsmass, hνuniv]
    ring

/-- The prescribed-mass split specialized to a strictly localizable base. -/
theorem StrictLocalization.exists_indicatorPart_modular_split (_D : StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (p : Exponent Ω) (f : p.Space μ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∃ (s : Set Ω) (hs : MeasurableSet s),
      p.realModular μ (Exponent.Space.indicatorPart p f s hs) = τ * p.realModular μ f ∧
      p.realModular μ (Exponent.Space.indicatorPart p f sᶜ hs.compl) =
        (1 - τ) * p.realModular μ f :=
  Axioms2.exists_indicatorPart_modular_split hμ p f hτ0 hτ1

end ModularSplit
end Axioms2
