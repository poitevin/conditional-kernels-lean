import NakanoLattices.MeasureAlgebras.CoordinateDistribution
import ConditionalKernelsNondividing.StrictLocalizationMeasureAlgebra

/-! The generating coordinate of a sigma-finite measure and its measurable scalars. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [SigmaFinite ρ]

private def coordinateModelLocalization : Axioms2.StrictLocalization.{0} ρ := by
  let pieces := disjointed (spanningSets ρ)
  have hm : ∀ n, MeasurableSet (pieces n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets ρ)
  have hU : (⋃ n, pieces n) = univ := by
    change (⋃ n, disjointed (spanningSets ρ) n) = univ
    rw [iUnion_disjointed, iUnion_spanningSets]
  have hd : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) := disjoint_disjointed _
  refine {
    Index := ℕ
    piece := pieces
    measurableSet_piece := hm
    measure_piece_lt_top := fun n =>
      (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ρ n)
    pairwise := hd
    iUnion_piece := hU
    measurableSet_iff := ?_
    measure_eq_tsum := ?_ }
  · intro s
    exact ⟨fun hs n => hs.inter (hm n), fun hs => by
      have h := MeasurableSet.iUnion hs
      rwa [← inter_iUnion, hU, inter_univ] at h⟩
  · intro s hs
    have hdis : Pairwise (fun i j => Disjoint (s ∩ pieces i) (s ∩ pieces j)) :=
      fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right
    rw [← measure_iUnion hdis (fun i => hs.inter (hm i)), ← inter_iUnion, hU, inter_univ]

/-- The Boolean structure on the original measurable-set classes of the sigma-finite measure.
Install it with `letI := coordinateModelBooleanAlgebra ρ` when using the generic coordinate API. -/
abbrev coordinateModelBooleanAlgebra : CompleteBooleanAlgebra (MeasureAlgebra ρ) :=
  strictLocalizationCompleteBooleanAlgebra (coordinateModelLocalization ρ)

local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ

abbrev coordinateModelCountableSup (a : ℕ → MeasureAlgebra ρ) : MeasureAlgebra ρ := ⨆ n, a n

theorem coordinateModelCountableSup_isLUB (a : ℕ → MeasureAlgebra ρ) :
    IsLUB (range a) (coordinateModelCountableSup ρ a) :=
  isLUB_iSup

/-- The mass on the quotient is the mass of a measurable representative for the given measure. -/
abbrev coordinateModelMeasureData : BooleanSigmaMeasureData
    (MeasureAlgebra ρ) (coordinateModelCountableSup ρ) :=
  strictLocalizationBooleanSigmaMeasureData (coordinateModelLocalization ρ)

/-- The canonical coordinate sends each measurable set to its class for the given measure. -/
def canonicalCoordinate : SigmaBooleanEvaluation Z (MeasureAlgebra ρ) (coordinateModelCountableSup ρ) where
  value := MeasureAlgebra.ofSet ρ
  map_empty := strictLocalizationBoolean_ofSet_empty (coordinateModelLocalization ρ)
  map_compl := strictLocalizationBoolean_ofSet_compl (coordinateModelLocalization ρ)
  map_iUnion := strictLocalizationBoolean_ofSet_iUnion (coordinateModelLocalization ρ)

@[simp] theorem canonicalCoordinate_value (s : Set Z) (hs : MeasurableSet s) :
    (canonicalCoordinate ρ).value s hs = MeasureAlgebra.ofSet ρ s hs :=
  rfl

/-- Every element of the measure algebra is a value of the canonical coordinate. -/
theorem canonicalCoordinate_generates (a : MeasureAlgebra ρ) :
    ∃ s : Set Z, ∃ hs : MeasurableSet s, (canonicalCoordinate ρ).value s hs = a :=
  ⟨(MeasureAlgebra.representative ρ a).1, (MeasureAlgebra.representative ρ a).2,
    MeasureAlgebra.ofSet_representative ρ a⟩

/-- The distribution of the canonical coordinate is the original measure. -/
@[simp] theorem canonicalCoordinate_distribution :
    coordinateDistribution (canonicalCoordinate ρ) (coordinateModelCountableSup_isLUB ρ)
      (coordinateModelMeasureData ρ) = ρ := by
  ext s hs
  rw [coordinateDistribution_apply _ _ _ hs, canonicalCoordinate_value]
  exact MeasureAlgebra.mass_ofSet ρ s hs

local notation "S" => IntrinsicRationalScalar (MeasureAlgebra ρ) ⊥ ⊤
local notation "T" => IntrinsicRealScalar (MeasureAlgebra ρ) ⊥ ⊤
local notation "D" => coordinateModelLocalization ρ

/-- The scalar obtained by applying a measurable real function to the canonical coordinate. -/
abbrev coordinateModelScalar (h : Z → ℝ) (hh : Measurable h) : T :=
  coordinateScalar (canonicalCoordinate ρ) (coordinateModelCountableSup_isLUB ρ) h hh

@[simp] theorem coordinateModelScalar_cut (h : Z → ℝ) (hh : Measurable h) (t : ℝ) :
    (coordinateModelScalar ρ h hh).cut t =
      MeasureAlgebra.ofSet ρ (h ⁻¹' Ioi t) (hh measurableSet_Ioi) :=
  rfl

/-- The rational-cut representation on the space of the original coordinate measure. -/
abbrev coordinateModelRepresentation : S ≃o (Z →ₘ[ρ] ℝ) :=
  intrinsicScalarRepresentation ρ (OrderIso.refl _)
    (strictLocalizationBoolean_ofSet_empty D).symm (strictLocalizationBoolean_ofSet_univ D).symm

theorem coordinateModelScalar_rep (h : Z → ℝ) (hh : Measurable h) :
    coordinateModelRepresentation ρ (coordinateModelScalar ρ h hh).toRational =
      AEEqFun.mk h hh.aestronglyMeasurable := by
  let f := (coordinateModelScalar ρ h hh).toRational
  apply scalar_eq_of_rat_upper_events_eq
  intro q
  have hcut := intrinsicScalarRepresentation_cut ρ (OrderIso.refl _)
    (strictLocalizationBoolean_ofSet_empty D).symm (strictLocalizationBoolean_ofSet_univ D).symm f q
  refine hcut.symm.trans ?_
  change MeasureAlgebra.ofSet ρ (h ⁻¹' Ioi (q : ℝ)) (hh measurableSet_Ioi) = _
  apply (MeasureAlgebra.ofSet_eq_iff ρ _ _).mpr
  exact (AEEqFun.coeFn_mk h hh.aestronglyMeasurable).symm.mono fun _ heq =>
    congrArg (fun x : ℝ => (q : ℝ) < x) heq

/-- Every rational-cut scalar is obtained from a measurable function of the canonical coordinate. -/
theorem exists_coordinateModelScalar_toRational_eq (f : S) :
    ∃ h : Z → ℝ, ∃ hh : Measurable h, (coordinateModelScalar ρ h hh).toRational = f :=
  exists_coordinateScalar_of_liftable_rationalCuts
    (canonicalCoordinate ρ) (coordinateModelCountableSup_isLUB ρ) f
    (fun q => canonicalCoordinate_generates ρ (f.cut q))

/-- The canonical coordinate also represents every scalar with cuts at all real levels. -/
theorem exists_coordinateModelScalar_eq (f : T) :
    ∃ h : Z → ℝ, ∃ hh : Measurable h, coordinateModelScalar ρ h hh = f := by
  obtain ⟨h, hh, heq⟩ := exists_coordinateModelScalar_toRational_eq ρ f.toRational
  exact ⟨h, hh, IntrinsicRealScalar.toRational_injective heq⟩

/-- Two measurable functions give the same scalar exactly when they agree almost everywhere. -/
theorem coordinateModelScalar_toRational_eq_iff_ae {h g : Z → ℝ}
    (hh : Measurable h) (hg : Measurable g) :
    (coordinateModelScalar ρ h hh).toRational = (coordinateModelScalar ρ g hg).toRational ↔
      h =ᵐ[ρ] g := by
  rw [← (coordinateModelRepresentation ρ).injective.eq_iff,
    coordinateModelScalar_rep, coordinateModelScalar_rep, AEEqFun.mk_eq_mk]

theorem coordinateModelScalar_eq_iff_ae {h g : Z → ℝ} (hh : Measurable h) (hg : Measurable g) :
    coordinateModelScalar ρ h hh = coordinateModelScalar ρ g hg ↔ h =ᵐ[ρ] g :=
  IntrinsicRealScalar.toRational_injective.eq_iff.symm.trans
    (coordinateModelScalar_toRational_eq_iff_ae ρ hh hg)

end
end NakanoLattices
