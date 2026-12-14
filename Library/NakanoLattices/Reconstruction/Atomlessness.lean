import Axioms2.LocalizedNecessity
import ConditionalKernelsNondividing.LocalizableMeasures
import ConditionalKernelsNondividing.StrictLocalizationMeasureAlgebra
import NakanoLattices.Reconstruction.ModelOrderBandAtomlessness

/-! The splitting axioms detect atomlessness on the actual Boolean measure
algebra of the reconstruction from the five families. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every nonzero event on the original Boolean quotient has a nonzero proper subevent. -/
def AtomlessBooleanPresentation (D : StrictLocalization μ) : Prop :=
  letI := strictLocalizationCompleteBooleanAlgebra D
  ∀ a : MeasureAlgebra μ, a ≠ ⊥ → ∃ b, ⊥ < b ∧ b < a

/-- On a strictly localizable base, measurable splitting and splitting the
original event classes are equivalent. -/
theorem isAtomlessMeasure_iff_atomlessBooleanPresentation (D : StrictLocalization μ) :
    IsAtomlessMeasure μ ↔ AtomlessBooleanPresentation D := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  constructor
  · intro h a ha
    obtain ⟨c, hca, hc, hcfin⟩ := strictLocalizationBooleanSigmaMeasureData_semifinite D a ha
    let s := MeasureAlgebra.representative μ c
    have hspos : 0 < μ.real s.1 :=
      ENNReal.toReal_pos ((strictLocalization_mass_eq_zero_iff D c).not.mpr hc) hcfin.ne
    obtain ⟨t, ht, hts, htpos, htlt⟩ := h s.2 hspos hcfin.ne
    let b := MeasureAlgebra.ofSet μ t ht
    have hbpos : ⊥ < b := by
      refine bot_lt_iff_ne_bot.mpr fun hz => htpos.ne' ?_
      exact congrArg ENNReal.toReal ((MeasureAlgebra.mass_ofSet μ t ht).symm.trans
        ((strictLocalization_mass_eq_zero_iff D b).mpr hz))
    have hbc : b ≤ c := by
      rw [← MeasureAlgebra.ofSet_representative μ c]
      exact (MeasureAlgebra.ofSet_le_iff μ ht s.2).mpr (Eventually.of_forall fun _ hw => hts hw)
    have hne : b ≠ c := by
      intro heq
      apply htlt.ne
      exact congrArg ENNReal.toReal ((MeasureAlgebra.mass_ofSet μ t ht).symm.trans
        (congrArg (MeasureAlgebra.mass μ) heq))
    exact ⟨b, hbpos, (lt_of_le_of_ne hbc hne).trans_le hca⟩
  · intro h s hs hspos hsfin
    let a := MeasureAlgebra.ofSet μ s hs
    have ha : a ≠ ⊥ := by
      intro hz
      exact hspos.ne' (congrArg ENNReal.toReal ((MeasureAlgebra.mass_ofSet μ s hs).symm.trans
        ((strictLocalization_mass_eq_zero_iff D a).mpr hz)))
    obtain ⟨b, hbpos, hba⟩ := h a ha
    let r := MeasureAlgebra.representative μ b
    let t := r.1 ∩ s
    have ht : MeasurableSet t := r.2.inter hs
    have hts : t ⊆ s := inter_subset_right
    have hclass : MeasureAlgebra.ofSet μ t ht = b := by
      rw [strictLocalizationBoolean_ofSet_inter D r.1 s r.2 hs,
        MeasureAlgebra.ofSet_representative, inf_eq_left.mpr hba.le]
    have htpos : 0 < μ.real t := by
      apply ENNReal.toReal_pos _ (measure_ne_top_of_subset hts hsfin)
      rw [← MeasureAlgebra.mass_ofSet μ t ht, hclass]
      exact (strictLocalization_mass_eq_zero_iff D b).not.mpr hbpos.ne'
    refine ⟨t, ht, hts, htpos, ?_⟩
    have hdiff : μ (s \ t) ≠ 0 := by
      intro hz
      have hle := (MeasureAlgebra.ofSet_le_iff μ hs ht).mpr (ae_le_set.mpr hz)
      rw [hclass] at hle
      exact hba.not_ge hle
    have hdpos : 0 < μ.real (s \ t) :=
      ENNReal.toReal_pos hdiff (measure_ne_top_of_subset diff_subset hsfin)
    rw [measureReal_diff hts ht hsfin] at hdpos
    linarith

universe v

section Model

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hCore : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false in
local notation "R" => modelGlobalNakanoRepresentation hCore

set_option maxHeartbeats 800000 in
/-- Transfer splitting from the original band algebras to the measure of the
strictly localizable presentation. -/
theorem modelGlobalNakano_atomless_of_orderBand_fragmentation
    (hfrag : Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule)
      M.toPrestructure) : @IsAtomlessMeasure _ (R).measurable (R).measure := by
  let E := ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore)
  letI : RealBanachLattice E :=
    { toCompleteSpace := inferInstance
      toIsOrderedAddMonoid := inferInstance
      toIsOrderedModule := inferInstance
      toHasSolidNorm := inferInstance }
  letI := modelConditionallyCompleteLattice hCore
  let C := maximalPrincipalBandCover E
  let band (i : C.Index) := modelPrincipalBandNakanoRepresentation hCore (C.generator i) (C.nonneg i)
  letI (i : C.Index) : MeasurableSpace (band i).coordinates.carrier :=
    (band i).coordinates.measurable
  change IsAtomlessMeasure (SigmaMeasure.measure (fun i => (band i).measure))
  apply SigmaMeasure.isAtomlessMeasure
  intro i
  letI : IsFiniteMeasure (band i).measure := (band i).finite
  let D := strictLocalizationOfFiniteMeasure.{0} (band i).measure
  apply (isAtomlessMeasure_iff_atomlessBooleanPresentation D).mpr
  letI := strictLocalizationCompleteBooleanAlgebra D
  intro a ha
  letI := (principalBandSublattice (C.generator i) (C.nonneg i)).spaceRealBanachLattice
  let e := (band i).bandEventIso
  letI := modelOrderBandAlgebra hCore (C.generator i) (C.nonneg i)
  have hne : e.symm a ≠ ⊥ := fun h => ha (by
    rw [← e.apply_symm_apply a, h, e.map_bot])
  obtain ⟨b, hbpos, hba⟩ := modelOrderBand_exists_nonzero_proper_of_fragmentation
    hCore hfrag (C.generator i) (C.nonneg i) (e.symm a) hne
  exact ⟨e b, e.map_bot ▸ e.strictMono hbpos, e.apply_symm_apply a ▸ e.strictMono hba⟩

/-- The splitting clauses hold precisely when the recovered measure is atomless.
Only the five reconstruction families are assumed here. -/
theorem modelGlobalNakano_fragmentation_iff_atomless
    (hbound : (2 : ℝ≥0∞) ^ I.upper ≤ (L.k₀ : ℝ≥0∞)) :
    Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure ↔
      @IsAtomlessMeasure _ (R).measurable (R).measure := by
  constructor
  · exact modelGlobalNakano_atomless_of_orderBand_fragmentation hCore
  · intro hμ
    letI := (R).measurable
    have hL : L.Compatible (R).exponent := by
      change (2 : ℝ≥0∞) ^ (R).exponent.upper ≤ _
      rwa [(R).upper_eq]
    let iso := modelCanonicalNakanoIsomorphism hCore hL
    exact ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
      (atomless_standard_models_fragmentationTheory L (R).exponent (R).measure hL hμ)

/-- The atomlessness clause of the range-and-atomlessness proposition,
on the original Boolean measure algebra of the recovered base. -/
theorem modelGlobalNakano_fragmentation_iff_atomlessBoolean
    (hbound : (2 : ℝ≥0∞) ^ I.upper ≤ (L.k₀ : ℝ≥0∞)) :
    Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure ↔
      @AtomlessBooleanPresentation _ (R).measurable (R).measure (R).localization := by
  letI := (R).measurable
  exact (modelGlobalNakano_fragmentation_iff_atomless hCore hbound).trans
    (isAtomlessMeasure_iff_atomlessBooleanPresentation (R).localization)

end Model

end
end NakanoLattices
