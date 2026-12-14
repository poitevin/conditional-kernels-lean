import NakanoLattices.MeasureAlgebras.BooleanFiniteCoordinate
import NakanoLattices.Reconstruction.ModelOrderBandSimpleModular

/-! Finite Borel coordinates as weighted sums of original model components. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance finiteCoordinateAmbientLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance finiteCoordinateAmbientOrder : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

local notation "U" => (principalBandSublattice u hu).Space
local notation "unit" => principalBandUnit u hu
local notation "coord" => modelOrderBand_cutScalar hM u hu
local notation "χ" => modelOrderBandIndicator hM u hu
local notation "join" => fun a : ℕ → BandEvents U => ⨆ i, a i
local notation "joins" => fun (_ : ℕ → BandEvents U) => isLUB_iSup

local instance finiteCoordinateBandLattice : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice

local instance finiteCoordinateBandOrder : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)

/-- A finite-valued Borel function of a ratio on the original principal band
is the corresponding sum of the anchor components on its Boolean fibers. -/
theorem modelOrderBand_finiteCoordinate (x : U) (Q : ℝ → ℝ) (hQ : Measurable Q)
    (hfinite : (range Q).Finite) :
    letI := modelOrderBandAlgebra hM u hu
    let β := booleanScalarEvaluation join joins (coord x)
    ∃ (m : ℕ) (c : Fin m → ℝ) (a : Fin m → BandEvents U),
      Function.Injective c ∧ range c = range Q ∧
      (∀ i, a i = β.value (Q ⁻¹' {c i}) (hQ (measurableSet_singleton _))) ∧
      (Pairwise fun i j => a i ⊓ a j = ⊥) ∧ (⨆ i, a i) = ⊤ ∧
      (∑ i, χ (a i)) = unit ∧
      coord (∑ i, c i • χ (a i)) = (coordinateScalar β joins Q hQ).toRational := by
  letI := modelOrderBandAlgebra hM u hu
  classical
  letI : Fintype (range Q) := hfinite.fintype
  let m := Fintype.card (range Q)
  let e := (Fintype.equivFin (range Q)).symm
  let c (i : Fin m) : ℝ := e i
  have hc : Function.Injective c := fun _ _ h => e.injective (Subtype.ext h)
  have hvalues (z : ℝ) : Q z ∈ range c := by
    let q : range Q := ⟨Q z, mem_range_self z⟩
    exact ⟨e.symm q, congrArg Subtype.val (e.apply_symm_apply q)⟩
  have hcrange : range c = range Q := le_antisymm
    (by rintro _ ⟨i, rfl⟩; exact (e i).2) (by rintro _ ⟨z, rfl⟩; exact hvalues z)
  letI : Nonempty (Fin m) := ⟨e.symm ⟨Q 0, mem_range_self 0⟩⟩
  let β := booleanScalarEvaluation join joins (coord x)
  let a (i : Fin m) := β.value (Q ⁻¹' {c i}) (hQ (measurableSet_singleton _))
  obtain ⟨hdis, htop, hcuts⟩ := finiteCoordinate_fibers joins β Q hQ c hc hvalues
  have hd : Pairwise (fun (i j : Fin m) => Disjoint (α := BandEvents U) (a i) (a j)) := hdis
  have hcover : (⨆ i, a i) = ⊤ := isLUB_iSup.unique (show IsLUB (range a) ⊤ from htop)
  have hu0 : 0 ≤ unit := hu
  have hsum : (∑ i, χ (a i)) = unit := by
    have h := BandEvents.sum_projection_eq_of_iSup_eq_top a hd hcover unit
    simpa only [BandEvents.projection_apply_of_nonneg _ hu0, modelOrderBandIndicator] using h
  have heq : coord (∑ i, c i • χ (a i)) = (coordinateScalar β joins Q hQ).toRational := by
    apply IntrinsicRationalScalar.ext
    intro q
    have hleft := BandEvents.upperCut_sum_indicator_of_cover (u := unit) hu0
      (modelBandUnit_weak hM u hu) a hd hcover c q
    have hright := isLUB_iSup.unique (hcuts q)
    exact hleft.trans hright
  exact ⟨m, c, a, hc, hcrange, fun _ => rfl, fun _ _ hij => disjoint_iff.mp (hd hij),
    hcover, hsum, heq⟩

end
end NakanoLattices
