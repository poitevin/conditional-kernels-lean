import NakanoLattices.Conditioning.BooleanL1EventTests
import NakanoLattices.Conditioning.ConditionalEventProbability

/-! Borel test functions and indicator distances on the original Boolean L¹. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

noncomputable section

set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "law[" β "," m "]" => coordinateDistribution β joinLUB m

section Coordinate

variable {Z : Type*} [MeasurableSpace Z]

/-- Interpret an integrable Borel test as a vector in the original Boolean L¹. -/
def booleanL1Coordinate (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (f : Z → ℝ) (hf : Measurable f)
    (hi : Integrable f (law[β,m])) : BooleanL1 m := by
  refine ⟨(coordinateScalar β joinLUB f hf).toRational, ?_⟩
  rw [booleanL1_modular_eq, booleanScalarAbs_coordinate, booleanPositiveIntegral_coordinate]
  simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm f).mp hi.2

@[simp] theorem booleanL1Coordinate_scalar (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (f : Z → ℝ) (hf : Measurable f)
    (hi : Integrable f (law[β,m])) :
    (booleanL1Coordinate m β f hf hi).scalar = (coordinateScalar β joinLUB f hf).toRational := rfl

theorem booleanL1Coordinate_norm (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (f : Z → ℝ) (hf : Measurable f)
    (hi : Integrable f (law[β,m])) :
    ‖booleanL1Coordinate m β f hf hi‖ = ∫ z, |f z| ∂law[β,m] := by
  rw [booleanL1_norm_eq, booleanL1Coordinate_scalar, booleanScalarAbs_coordinate,
    booleanPositiveIntegral_coordinate]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    hf.abs.aestronglyMeasurable).symm

theorem booleanL1Coordinate_norm_sub (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable f (law[β,m])) (hj : Integrable g (law[β,m])) :
    ‖booleanL1Coordinate m β f hf hi - booleanL1Coordinate m β g hg hj‖ =
      ∫ z, |f z - g z| ∂law[β,m] := by
  have he : booleanL1Coordinate m β f hf hi - booleanL1Coordinate m β g hg hj =
      booleanL1Coordinate m β (fun z => f z - g z) (hf.sub hg) (hi.sub hj) := by
    apply BooleanNakanoSpace.ext
    simp only [BooleanNakanoSpace.scalar_sub, booleanL1Coordinate_scalar, booleanScalarSub_coordinate]
  rw [he, booleanL1Coordinate_norm]

theorem coordinateEventDistribution_top (m : BooleanSigmaMeasureData C joinSeq) (β : SigmaBooleanEvaluation Z C joinSeq) :
    coordinateEventDistribution β m ⊤ = law[β,m] := by
  ext s hs
  rw [coordinateEventDistribution_apply β m ⊤ hs, coordinateDistribution_apply β joinLUB m hs, top_inf_eq]

end Coordinate

/-- Every bounded original scalar belongs to L¹ for finite total mass. -/
def booleanL1OfBounded (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) : BooleanL1 m :=
  let β := booleanScalarEvaluation joinSeq joinLUB f
  booleanL1Coordinate m β id measurable_id (by
    rw [← coordinateEventDistribution_top m β]
    apply eventCoordinate_integrable m hm β ⊤ measurable_id
    rwa [show (coordinateScalar β joinLUB id measurable_id).toRational = f from
      IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f)])

@[simp] theorem booleanL1OfBounded_scalar (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) : (booleanL1OfBounded m hm f M hf).scalar = f :=
  IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f)

/-- The indicator of an original event as an L¹ vector. -/
def booleanL1Indicator (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (a : C) : BooleanL1 m :=
  booleanL1OfBounded m hm (χ a) 1 (booleanScalarIndicator_bounded a)

@[simp] theorem booleanL1Indicator_scalar (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (a : C) :
    (booleanL1Indicator m hm a).scalar = χ a :=
  booleanL1OfBounded_scalar m hm _ _ _

theorem booleanL1Indicator_coordinate {Z : Type*} [MeasurableSpace Z]
    (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (hm : m.mass ⊤ ≠ ∞)
    (A : Set Z) (hA : MeasurableSet A)
    (hi : Integrable (A.indicator (fun _ => (1 : ℝ))) (law[β,m])) :
    booleanL1Indicator m hm (β.value A hA) =
      booleanL1Coordinate m β (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA) hi := by
  apply BooleanNakanoSpace.ext
  exact (booleanL1Indicator_scalar m hm _).trans (booleanScalarIndicator_coordinate β A hA)

theorem booleanL1Indicator_dist (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (a b : C) :
    dist (booleanL1Indicator m hm a) (booleanL1Indicator m hm b) = (m.mass (a ∆ b)).toReal := by
  let z : Fin 2 → Scalar := ![χ a, χ b]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let A : Set (Fin 2 → ℝ) := Function.eval 0 ⁻¹' Ioi (((1 / 2 : ℚ) : ℝ))
  let B : Set (Fin 2 → ℝ) := Function.eval 1 ⁻¹' Ioi (((1 / 2 : ℚ) : ℝ))
  have hA : MeasurableSet A := measurable_pi_apply 0 measurableSet_Ioi
  have hB : MeasurableSet B := measurable_pi_apply 1 measurableSet_Ioi
  have ha : β.value A hA = a := by
    have h := intrinsicJointBorel_coordinateCut joinSeq joinLUB z 0 (1 / 2)
    change β.value A hA = (z 0).cut (1 / 2) at h
    change _ = (χ a).cut (1 / 2) at h
    simpa only [booleanScalarIndicator_cut, if_neg (by norm_num : ¬ (1 / 2 : ℚ) < 0),
      if_pos (by norm_num : (1 / 2 : ℚ) < 1)] using h
  have hb : β.value B hB = b := by
    have h := intrinsicJointBorel_coordinateCut joinSeq joinLUB z 1 (1 / 2)
    change β.value B hB = (z 1).cut (1 / 2) at h
    change _ = (χ b).cut (1 / 2) at h
    simpa only [booleanScalarIndicator_cut, if_neg (by norm_num : ¬ (1 / 2 : ℚ) < 0),
      if_pos (by norm_num : (1 / 2 : ℚ) < 1)] using h
  letI : IsFiniteMeasure (law[β,m]) :=
    ⟨by rw [coordinateDistribution_univ]; exact hm.lt_top⟩
  have hiA := (integrable_const (1 : ℝ)).indicator (μ := law[β,m]) hA
  have hiB := (integrable_const (1 : ℝ)).indicator (μ := law[β,m]) hB
  have heA := ha ▸ booleanL1Indicator_coordinate m β hm A hA hiA
  have heB := hb ▸ booleanL1Indicator_coordinate m β hm B hB hiB
  rw [dist_eq_norm, heA, heB, booleanL1Coordinate_norm_sub]
  have he : (fun x => |A.indicator (fun _ => (1 : ℝ)) x - B.indicator (fun _ => (1 : ℝ)) x|) =
      (A ∆ B).indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy, mem_symmDiff]
  have hAB : MeasurableSet (A ∆ B) := (hA.diff hB).union (hB.diff hA)
  rw [he, integral_indicator_one hAB, Measure.real_def, coordinateDistribution_apply _ _ _ hAB]
  congr 1
  apply congrArg m.mass
  change β.value ((A ∩ Bᶜ) ∪ (B ∩ Aᶜ)) ((hA.inter hB.compl).union (hB.inter hA.compl)) = a ∆ b
  rw [β.map_union joinLUB _ _ (hA.inter hB.compl) (hB.inter hA.compl),
    β.map_inter joinLUB _ _ hA hB.compl, β.map_inter joinLUB _ _ hB hA.compl,
    β.map_compl B hB, β.map_compl A hA, ha, hb]
  simp only [symmDiff, sdiff_eq]

end
end NakanoLattices
