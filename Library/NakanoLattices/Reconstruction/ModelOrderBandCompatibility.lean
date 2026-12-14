import NakanoLattices.Reconstruction.ModelPrincipalBand

/-! Compatibility of the independently recovered exponents on each original band. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance orderBandCompatibilityAmbientLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance orderBandCompatibilityAmbientOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

local instance orderBandCompatibilityBandLattice {u : E} {hu : 0 ≤ u} :
    RealBanachLattice (principalBandSublattice u hu).Space :=
  (principalBandSublattice u hu).spaceRealBanachLattice

local instance orderBandCompatibilityEvents {u : E} {hu : 0 ≤ u} :
    CompleteBooleanAlgebra (BandEvents (principalBandSublattice u hu).Space) :=
  modelOrderBandAlgebra hM u hu

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 600000

local notation "U" => (principalBandSublattice u hu).Space
local notation "R" => modelPrincipalBandNakanoRepresentation hM u hu
local notation "ν" => (R).measure
local notation "Ω" => (R).coordinates.carrier
local notation "p" => (R).exponent
local notation "e" => (R).bandEventIso
local notation "joins" => fun a : ℕ → BandEvents U => ⨆ n, a n
local notation "isLUB_joins" => fun _ => isLUB_iSup

local instance orderBandCompatibilityMeasurable : MeasurableSpace Ω := (R).coordinates.measurable
local instance orderBandCompatibilityFinite : IsFiniteMeasure ν := (R).finite

private def modelOrderBandMeasureEvaluation : SigmaBooleanEvaluation Ω (BandEvents U) joins :=
  representedSigmaBooleanEvaluation ν e (by rw [(e).map_bot, MeasureAlgebra.ofSet_empty])
    (by rw [(e).map_top, MeasureAlgebra.ofSet_univ]) joins isLUB_joins id measurable_id

local notation "β" => modelOrderBandMeasureEvaluation hM u hu
local notation "m" => modelOrderBandMeasureData hM u hu

private theorem modelOrderBandMeasureEvaluation_distribution :
    coordinateDistribution β isLUB_joins m = ν := by
  ext s hs
  rw [coordinateDistribution_apply β isLUB_joins m hs, modelOrderBandMeasureData_mass,
    ← modelBandIndicator_eq_order]
  change (R).bandMass ((e).symm (MeasureAlgebra.ofSet ν s hs)) = ν s
  rw [(R).bandMass_eq, (e).apply_symm_apply, MeasureAlgebra.mass_ofSet]

/-- The represented exponent has the same cut scalar as the exponent
constructed from the original order-defined derivative measure. -/
private theorem modelOrderBandExponent_eq_coordinateScalar :
    modelOrderBandExponent hM u hu = (coordinateScalar β isLUB_joins p (p).measurable_toFun).toRational := by
  symm
  apply modelOrderBandExponent_unique hM u hu
  · intro q hq
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    change (β).value (p ⁻¹' Ioi (q : ℝ)) ((p).measurable_toFun measurableSet_Ioi) = ⊤
    have he : p ⁻¹' Ioi (q : ℝ) = univ :=
      eq_univ_of_forall fun x => hq'.trans_le ((p).nonneg x)
    exact (show (β).value (p ⁻¹' Ioi (q : ℝ)) ((p).measurable_toFun measurableSet_Ioi) =
      (β).value univ MeasurableSet.univ from by congr 1).trans (β).map_univ
  · intro A
    let s := MeasureAlgebra.representative ν (e A)
    have hs : (β).value s.1 s.2 = A := by
      change (e).symm (MeasureAlgebra.ofSet ν s.1 s.2) = A
      rw [MeasureAlgebra.ofSet_representative, (e).symm_apply_apply]
    have hpint : Integrable (p : Ω → ℝ) ν :=
      (integrable_const (p).upper).mono' (p).measurable_toFun.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg ((p).nonneg x)]
          exact (p).le_upper x)
    have hposInd : 0 ≤ᵐ[ν] s.1.indicator (p : Ω → ℝ) := ae_of_all _ fun x => by
      change 0 ≤ s.1.indicator (p : Ω → ℝ) x
      by_cases hx : x ∈ s.1
      · rw [indicator_of_mem hx]
        exact (p).nonneg x
      · simp [indicator_of_notMem hx]
    have hpart := booleanPositivePartOn_coordinate β s.2 p (p).measurable_toFun (p).nonneg
    rw [hs] at hpart
    rw [hpart, booleanPositiveIntegral_coordinate, modelOrderBandMeasureEvaluation_distribution,
      ← ofReal_integral_eq_lintegral_ofReal (hpint.indicator s.2) hposInd, integral_indicator s.2,
      modelOrderBandDerivativeData_mass]
    exact congrArg ENNReal.ofReal
      ((modelBandDerivative_eq_setIntegral hM u hu A).symm.trans (modelBandDerivative_eq_order hM u hu A))

/-- The order isomorphism to the finite presentation takes every original
Borel exponent event to the class of its represented preimage. -/
theorem modelOrderBandExponentValue_event (A : Set ℝ) (hA : MeasurableSet A) :
    (e) ((booleanScalarEvaluation joins isLUB_joins (modelOrderBandExponent hM u hu)).value A hA) =
      MeasureAlgebra.ofSet ν (p ⁻¹' A) ((p).measurable_toFun hA) := by
  rw [modelOrderBandExponent_eq_coordinateScalar, booleanScalarEvaluation,
    intrinsicJointBorel_of_coordinate joins isLUB_joins β
      (fun _ : Fin 1 => p) (fun _ => (p).measurable_toFun)]
  exact (e).apply_symm_apply _

/-- The represented strict cut is the image of the cut computed in the original band. -/
theorem modelOrderBand_cutScalar_event (x : U) (q : ℚ) :
    (e) ((modelOrderBandCoordinates hM u hu x).cut q) =
      MeasureAlgebra.ofSet ν (((R).map x).1 ⁻¹' Ioi (q : ℝ))
        (((R).map x).1.measurable measurableSet_Ioi) := by
  letI := (R).bandBooleanAlgebra
  rw [← modelBandCoordinates_cut_eq_order hM u hu x q]
  have h := intrinsicScalarRepresentation_cut ν e
    (by rw [(e).map_bot, MeasureAlgebra.ofSet_empty])
    (by rw [(e).map_top, MeasureAlgebra.ofSet_univ]) ((R).bandCoordinates x) q
  change (e) (((R).bandCoordinates x).cut q) = MeasureAlgebra.ofSet ν
    (((R).bandScalarRepresentation ((R).bandCoordinates x)) ⁻¹' Ioi (q : ℝ)) _ at h
  simpa only [BandNakanoRepresentation.bandCoordinates, OrderIso.apply_symm_apply] using h

end
end NakanoLattices
