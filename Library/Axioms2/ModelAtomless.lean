import Axioms2.ModelFragmentationWitnesses
import Axioms2.ModelGlobalNakano

/-! Atomlessness of the representing measure in `lem:direct-atomless`. -/

namespace Axioms2

open Set MeasureTheory GurarijBanachLattice
open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hCore : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore)

@[implicit_reducible]
private def modelAtomlessBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

set_option maxHeartbeats 800000 in
/-- The modular indicator measure on each principal band is atomless. -/
theorem modelPrincipalBandNakano_atomless_of_fragmentation
    (hfrag : Theory.Models (fragmentationTheory parameters standardFragmentationGuardSchedule)
      M.toPrestructure) (u : E) (hu : 0 ≤ u) :
    @IsAtomlessMeasure _ (modelPrincipalBandNakanoRepresentation hCore u hu).coordinates.measurable
      (modelPrincipalBandNakanoRepresentation hCore u hu).measure := by
  letI := modelAtomlessBanachLattice hCore
  letI := modelConditionallyCompleteLattice hCore
  letI := (principalBandSublattice u hu).spaceRealBanachLattice
  let R := modelPrincipalBandNakanoRepresentation hCore u hu
  letI := R.coordinates.measurable
  letI : IsFiniteMeasure R.measure := R.finite
  change IsAtomlessMeasure R.measure
  intro s hs hspos _
  let x : E := (R.coordinates.indicator hs).1
  have hm {a : Set R.coordinates.carrier} (ha : MeasurableSet a) :
      R.measure.real a = modelModular hCore (R.coordinates.indicator ha).1 := by
    exact indicatorMeasure_real R.coordinates (modelPrincipalBandScalingModular hCore u hu).toIndicatorModular
      (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hCore) hu) ha
  let mass := modelModular hCore x
  have hmass : 0 < mass := by simpa only [hm hs, mass, x] using hspos
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp
    ((continuous_modelModular hCore).continuousAt (x := (0 : E))) (mass / 4) (by positivity)
  let η := min (δ / 56) (mass / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨e, hsum, hclip, hcomp, hbalance⟩ :=
    model_exists_balanced_fragments_of_fragmentation hCore hfrag x (R.coordinates.indicator_nonneg hs) hmass hη
  obtain ⟨p, hp, hpdisj, hcover, hcorr⟩ :=
    exists_principalBand_indicator_partition_of_decomposition hu R.coordinates (by decide : 0 < 2)
      hs e hsum hclip hcomp
  have hpos (i : Fin 2) : 0 < R.measure.real (p i) := by
    rw [hm (hp i)]
    apply lt_of_le_of_ne (modelModular_nonneg hCore _)
    intro hzero
    have hz := (modelModular_eq_zero_iff hCore _).mp hzero.symm
    have hnorm := (hcorr i).1
    rw [hz, sub_zero] at hnorm
    have hdist : dist (e i) (0 : E) < δ := by
      rw [dist_zero_right]
      have hηδ : η ≤ δ / 56 := min_le_left _ _
      norm_num at hnorm
      linarith
    have hsml := hsmall hdist
    rw [Real.dist_eq, modelModular_zero hCore, sub_zero,
      abs_of_nonneg (modelModular_nonneg hCore _)] at hsml
    have hlower := (abs_lt.mp (hbalance i)).1
    have hηmass : η ≤ mass / 4 := min_le_right _ _
    change -η < modelModular hCore (e i) - mass / 2 at hlower
    linarith
  have hpcover : p 0 ∪ p 1 = s := by
    rw [← hcover]
    ext ω
    constructor
    · rintro (h | h)
      · exact mem_iUnion.mpr ⟨0, h⟩
      · exact mem_iUnion.mpr ⟨1, h⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
  have hpd := hpdisj (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨p 0, hp 0, hpcover ▸ subset_union_left, hpos 0, ?_⟩
  rw [← hpcover, measureReal_union hpd (hp 1)]
  linarith [hpos 1]

set_option maxHeartbeats 800000 in
/-- The strictly localizable representing measure of a complete model is atomless. -/
theorem modelGlobalNakano_atomless_of_fragmentation
    (hfrag : Theory.Models (fragmentationTheory parameters standardFragmentationGuardSchedule)
      M.toPrestructure) :
    @IsAtomlessMeasure _ (modelGlobalNakanoRepresentation hCore).measurable
      (modelGlobalNakanoRepresentation hCore).measure := by
  letI := modelAtomlessBanachLattice hCore
  letI := modelConditionallyCompleteLattice hCore
  let C := maximalPrincipalBandCover E
  let R (i : C.Index) := modelPrincipalBandNakanoRepresentation hCore (C.generator i) (C.nonneg i)
  letI (i : C.Index) : MeasurableSpace (R i).coordinates.carrier := (R i).coordinates.measurable
  change IsAtomlessMeasure (SigmaMeasure.measure (fun i => (R i).measure))
  exact SigmaMeasure.isAtomlessMeasure _ fun i =>
    modelPrincipalBandNakano_atomless_of_fragmentation hCore hfrag (C.generator i) (C.nonneg i)

omit hCore in
/-- The principal-band atomlessness theorem for the seven-family theory. -/
theorem modelPrincipalBandNakano_atomless
    (hM : Theory.Models (theory parameters interval) M.toPrestructure) :
    let hCore := models_reconstructionTheory_of_models hM
    ∀ (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore)) (hu : 0 ≤ u),
      @IsAtomlessMeasure _ (modelPrincipalBandNakanoRepresentation hCore u hu).coordinates.measurable
        (modelPrincipalBandNakanoRepresentation hCore u hu).measure :=
  modelPrincipalBandNakano_atomless_of_fragmentation (models_reconstructionTheory_of_models hM)
    (model_fragmentationTheory hM)

omit hCore in
/-- The global atomlessness theorem for the seven-family theory. -/
theorem modelGlobalNakano_atomless
    (hM : Theory.Models (theory parameters interval) M.toPrestructure) :
    let R := modelGlobalNakanoRepresentation (models_reconstructionTheory_of_models hM)
    @IsAtomlessMeasure _ R.measurable R.measure :=
  modelGlobalNakano_atomless_of_fragmentation (models_reconstructionTheory_of_models hM)
    (model_fragmentationTheory hM)

end
end Axioms2
