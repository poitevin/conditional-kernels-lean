import Axioms2.ModelGlobalNakano
import ConditionalKernelsNondividing.StrictLocalizationMeasureAlgebra
import NakanoLattices.Reconstruction.ModelOrderBandCompatibility
import NakanoLattices.Reconstruction.ModelOrderProduct
import NakanoLattices.MeasureAlgebras.SumEvents

/-! The strictly localizable presentation and the original principal-band product
have the same masses, exponents, vector cuts, and modular. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance productCompatibilityAmbientBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance productCompatibilityAmbientOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

/-- The actual maximal disjoint principal-band cover of the global reconstruction. -/
abbrev modelOrderProductMaximalCover : PrincipalBandCover E := maximalPrincipalBandCover E

set_option quotPrecheck false
local notation "C" => modelOrderProductMaximalCover hM
local notation "R" => modelGlobalNakanoRepresentation hM
local notation "band" => fun i : (C).Index =>
  modelPrincipalBandNakanoRepresentation hM ((C).generator i) ((C).nonneg i)

local instance productCompatibilityBandAlgebra (i : (C).Index) :
    CompleteBooleanAlgebra (modelOrderProductEvent hM C i) := modelOrderProductBandAlgebra hM C i

set_option maxHeartbeats 600000

/-- Take a global event to the original band events of its sections. -/
def modelGlobalNakanoOrderProductEventIso :
    letI := (R).measurable
    MeasureAlgebra (R).measure ≃o (∀ i, modelOrderProductEvent hM C i) := by
  letI (i : (C).Index) : MeasurableSpace ((band) i).coordinates.carrier := ((band) i).coordinates.measurable
  let e (i : (C).Index) :=
    letI := (principalBandSublattice ((C).generator i) ((C).nonneg i)).spaceRealBanachLattice
    ((band) i).bandEventIso
  exact (sumEventOrderIso fun i => ((band) i).measure).trans
    { toEquiv := Equiv.piCongrRight fun i => (e i).symm.toEquiv
      map_rel_iff' := fun {_ _} => forall_congr' fun i => (e i).symm.le_iff_le }

/-- The final event comparison preserves the mass of every event, including infinite masses. -/
theorem modelGlobalNakanoOrderProductEventIso_mass :
    letI := (R).measurable
    ∀ a : MeasureAlgebra (R).measure,
      (modelOrderProductMeasure hM C).mass (modelGlobalNakanoOrderProductEventIso hM a) =
        MeasureAlgebra.mass (R).measure a := by
  letI (i : (C).Index) : MeasurableSpace ((band) i).coordinates.carrier := ((band) i).coordinates.measurable
  let μ (i : (C).Index) := ((band) i).measure
  intro a
  calc
    _ = ∑' i, MeasureAlgebra.mass (μ i) (sumEventOrderIso μ a i) := by
      apply tsum_congr
      intro i
      letI := (principalBandSublattice ((C).generator i) ((C).nonneg i)).spaceRealBanachLattice
      let e := ((band) i).bandEventIso
      let b := e.symm (sumEventOrderIso μ a i)
      change (modelOrderBandMeasureData hM ((C).generator i) ((C).nonneg i)).mass b = _
      rw [modelOrderBandMeasureData_mass, ← modelBandIndicator_eq_order]
      change ((band) i).bandMass b = _
      rw [BandNakanoRepresentation.bandMass_eq, e.apply_symm_apply]
    _ = _ := (sumEventOrderIso_mass μ a).symm

/-- A represented exponent preimage and the original product Borel value
give the same event after passing to section classes. -/
theorem modelGlobalNakanoOrderProductEventIso_exponent (A : Set ℝ) (hA : MeasurableSet A) :
    letI := (R).measurable
    modelGlobalNakanoOrderProductEventIso hM
      (MeasureAlgebra.ofSet (R).measure ((R).exponent ⁻¹' A) ((R).exponent.measurable_toFun hA)) =
        modelOrderProductExponentValue hM C A hA := by
  letI (i : (C).Index) : MeasurableSpace ((band) i).coordinates.carrier := ((band) i).coordinates.measurable
  funext i
  letI := (principalBandSublattice ((C).generator i) ((C).nonneg i)).spaceRealBanachLattice
  let e := ((band) i).bandEventIso
  apply e.injective
  change e (e.symm (sumEventOrderIso (fun i => ((band) i).measure)
    (MeasureAlgebra.ofSet _ ((R).exponent ⁻¹' A) _) i)) = _
  rw [e.apply_symm_apply, sumEventOrderIso_ofSet, modelOrderProductExponentValue_coordinate hM C i hA]
  exact (modelOrderBandExponentValue_event hM ((C).generator i) ((C).nonneg i) A hA).symm

/-- The strictly localizable presentation realizes the same vector cuts as the
lattice isometry into the original Boolean product. -/
theorem modelGlobalNakanoOrderProductEventIso_cut (x : E) (q : ℚ) :
    letI := (R).measurable
    modelGlobalNakanoOrderProductEventIso hM
      (MeasureAlgebra.ofSet (R).measure (((R).map x).1 ⁻¹' Ioi (q : ℝ))
        (((R).map x).1.measurable measurableSet_Ioi)) =
      ((modelOrderProductLatticeIsometry hM C x).scalar hM).cut q := by
  letI (i : (C).Index) : MeasurableSpace ((band) i).coordinates.carrier := ((band) i).coordinates.measurable
  let μ (i : (C).Index) := ((band) i).measure
  funext i
  letI := (principalBandSublattice ((C).generator i) ((C).nonneg i)).spaceRealBanachLattice
  let e := ((band) i).bandEventIso
  let y := modelOrderProductBandProjection hM C i x
  let f := ((R).map x).1
  apply e.injective
  change e (e.symm (sumEventOrderIso μ (MeasureAlgebra.ofSet _ (f ⁻¹' Ioi (q : ℝ)) _) i)) =
    e ((booleanProductScalarCoordinate (modelOrderProductScalar hM C x) i).cut q)
  rw [e.apply_symm_apply, sumEventOrderIso_ofSet, modelOrderProductScalar_coordinate hM C i x]
  have hf : SigmaMeasure.fiber μ i f = (((band) i).map y).1 := by
    simp only [f, modelGlobalNakanoRepresentation, PrincipalBandCover.nakanoRepresentation]
    erw [SigmaMeasure.gluedIsometry_coe, SigmaMeasure.fiber_glue]
    rfl
  have h := SigmaMeasure.ae_fiber μ i f
  rw [hf] at h
  exact ((MeasureAlgebra.ofSet_eq_iff _ _ _).mpr (h.symm.mono fun _ hω =>
    congrArg (fun t : ℝ => t ∈ Ioi (q : ℝ)) hω)).trans
      (modelOrderBand_cutScalar_event hM ((C).generator i) ((C).nonneg i) y q).symm

set_option autoImplicit false in
/-- Realize a scalar on the original product as a real class on the final measure space. -/
def modelGlobalNakanoOrderProductScalarIso :
    letI := (R).measurable
    IntrinsicRationalScalar (∀ i, modelOrderProductEvent hM C i) ⊥ ⊤ ≃o
      ((R).carrier →ₘ[(R).measure] ℝ) := by
  letI := (R).measurable
  letI := strictLocalizationCompleteBooleanAlgebra (R).localization
  let e := (modelGlobalNakanoOrderProductEventIso hM).symm
  exact intrinsicScalarRepresentation (R).measure e
    (e.map_bot.trans (strictLocalizationBoolean_ofSet_empty (R).localization).symm)
    (e.map_top.trans (strictLocalizationBoolean_ofSet_univ (R).localization).symm)

/-- Realizing the original lattice isometry gives the existing strictly localizable map. -/
theorem modelGlobalNakano_map_eq_orderProduct (x : E) :
    letI := (R).measurable
    ((R).map x).1 = modelGlobalNakanoOrderProductScalarIso hM
      ((modelOrderProductLatticeIsometry hM C x).scalar hM) := by
  letI := (R).measurable
  letI := strictLocalizationCompleteBooleanAlgebra (R).localization
  let e := modelGlobalNakanoOrderProductEventIso hM
  let f := (modelOrderProductLatticeIsometry hM C x).scalar hM
  apply scalar_eq_of_rat_upper_events_eq
  intro q
  have h := intrinsicScalarRepresentation_cut (R).measure e.symm
    (e.symm.map_bot.trans (strictLocalizationBoolean_ofSet_empty (R).localization).symm)
    (e.symm.map_top.trans (strictLocalizationBoolean_ofSet_univ (R).localization).symm) f q
  exact ((e.symm_apply_eq).mpr (modelGlobalNakanoOrderProductEventIso_cut hM x q).symm).symm.trans h

local notation "Events" => (∀ i, modelOrderProductEvent hM C i)
local notation "S" => IntrinsicRationalScalar Events ⊥ ⊤
local notation "joins" => fun a : ℕ → Events => fun i => ⨆ n, a n i
local notation "joinsLUB" => @isLUB_booleanProductSup _ (fun i => modelOrderProductEvent hM C i) _
  (fun _ a => ⨆ n, a n) (fun _ _ => isLUB_iSup)

private def modelGlobalNakanoOrderProductEvaluation :
    letI := (R).measurable
    SigmaBooleanEvaluation (R).carrier Events joins := by
  letI := (R).measurable
  letI := strictLocalizationCompleteBooleanAlgebra (R).localization
  let e := (modelGlobalNakanoOrderProductEventIso hM).symm
  exact representedSigmaBooleanEvaluation (R).measure e
    (e.map_bot.trans (strictLocalizationBoolean_ofSet_empty (R).localization).symm)
    (e.map_top.trans (strictLocalizationBoolean_ofSet_univ (R).localization).symm)
    joins joinsLUB id measurable_id

local notation "β" => modelGlobalNakanoOrderProductEvaluation hM

private theorem modelGlobalNakanoOrderProductEvaluation_distribution :
    letI := (R).measurable
    coordinateDistribution β joinsLUB (modelOrderProductMeasure hM C) = (R).measure := by
  letI := (R).measurable
  ext s hs
  rw [coordinateDistribution_apply β joinsLUB _ hs]
  change (modelOrderProductMeasure hM C).mass
    (modelGlobalNakanoOrderProductEventIso hM (MeasureAlgebra.ofSet (R).measure s hs)) = _
  rw [modelGlobalNakanoOrderProductEventIso_mass, MeasureAlgebra.mass_ofSet]

private theorem modelGlobalNakanoOrderProduct_coordinateScalar (f : S) :
    letI := (R).measurable
    let F := modelGlobalNakanoOrderProductScalarIso hM f
    (coordinateScalar β joinsLUB F F.measurable).toRational = f := by
  letI := (R).measurable
  letI := strictLocalizationCompleteBooleanAlgebra (R).localization
  let e := (modelGlobalNakanoOrderProductEventIso hM).symm
  apply IntrinsicRationalScalar.ext
  intro q
  apply e.injective
  change e (e.symm (MeasureAlgebra.ofSet (R).measure _ _)) = e (f.cut q)
  rw [e.apply_symm_apply]
  exact (intrinsicScalarRepresentation_cut (R).measure e
    (e.map_bot.trans (strictLocalizationBoolean_ofSet_empty (R).localization).symm)
    (e.map_top.trans (strictLocalizationBoolean_ofSet_univ (R).localization).symm) f q).symm

private theorem modelGlobalNakanoOrderProduct_exponent_eq_coordinateScalar :
    letI := (R).measurable
    modelOrderProductExponent hM C =
      (coordinateScalar β joinsLUB (R).exponent (R).exponent.measurable_toFun).toRational := by
  letI := (R).measurable
  apply IntrinsicRationalScalar.ext
  intro q
  change (modelOrderProductExponent hM C).cut q = modelGlobalNakanoOrderProductEventIso hM
    (MeasureAlgebra.ofSet (R).measure ((R).exponent ⁻¹' Ioi (q : ℝ)) _)
  rw [modelGlobalNakanoOrderProductEventIso_exponent hM _ measurableSet_Ioi, modelOrderProductExponentValue,
    booleanScalarEvaluation_cut]

/-- Realizing the original product exponent gives the exponent of the final presentation. -/
theorem modelGlobalNakanoOrderProductScalarIso_exponent :
    letI := (R).measurable
    (modelGlobalNakanoOrderProductScalarIso hM (modelOrderProductExponent hM C) : (R).carrier → ℝ)
      =ᵐ[(R).measure] (R).exponent := by
  letI := (R).measurable
  let F := modelGlobalNakanoOrderProductScalarIso hM (modelOrderProductExponent hM C)
  let P := AEEqFun.mk (R).exponent (R).exponent.measurable_toFun.aestronglyMeasurable
    (μ := (R).measure)
  have hP : P =ᵐ[(R).measure] (R).exponent := AEEqFun.coeFn_mk _ _
  change (F : (R).carrier → ℝ) =ᵐ[(R).measure] (R).exponent
  suffices h : F = P by rw [h]; exact hP
  apply scalar_eq_of_rat_upper_events_eq
  intro q
  calc
    _ = MeasureAlgebra.ofSet (R).measure ((R).exponent ⁻¹' Ioi (q : ℝ))
        ((R).exponent.measurable_toFun measurableSet_Ioi) := by
      apply (modelGlobalNakanoOrderProductEventIso hM).injective
      change ((coordinateScalar β joinsLUB F F.measurable).toRational).cut q =
        ((coordinateScalar β joinsLUB (R).exponent (R).exponent.measurable_toFun).toRational).cut q
      rw [modelGlobalNakanoOrderProduct_coordinateScalar,
        ← modelGlobalNakanoOrderProduct_exponent_eq_coordinateScalar]
    _ = _ := (MeasureAlgebra.ofSet_eq_iff _ _ _).mpr (hP.symm.mono fun _ hx =>
      congrArg (fun t : ℝ => t ∈ Ioi (q : ℝ)) hx)

/-- The comparison preserves the extended modular of every scalar, including scalars
outside the finite-modular space. -/
theorem modelGlobalNakanoOrderProduct_modular (f : S) :
    letI := (R).measurable
    booleanNakanoModular joins joinsLUB (modelOrderProductMeasure hM C) f
      (modelOrderProductExponent hM C) =
        (R).exponent.modular (R).measure (modelGlobalNakanoOrderProductScalarIso hM f) := by
  letI := (R).measurable
  let F := modelGlobalNakanoOrderProductScalarIso hM f
  calc
    _ = ∫⁻ x, ENNReal.ofReal (|F x| ^ max 1 ((R).exponent x)) ∂(R).measure := by
      conv_lhs =>
        rw [← modelGlobalNakanoOrderProduct_coordinateScalar hM f,
          modelGlobalNakanoOrderProduct_exponent_eq_coordinateScalar hM,
          booleanNakanoModular_coordinate, modelGlobalNakanoOrderProductEvaluation_distribution]
    _ = _ := by
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (|F x| ^ max 1 ((R).exponent x)) =
        ENNReal.ofReal |F x| ^ (R).exponent x
      rw [max_eq_right ((R).exponent.one_le x), ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        ((R).exponent.nonneg x)]

end
end NakanoLattices
