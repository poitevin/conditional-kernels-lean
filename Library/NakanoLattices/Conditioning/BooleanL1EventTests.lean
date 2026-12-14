import NakanoLattices.Conditioning.BooleanL1
import NakanoLattices.Conditioning.ConditionalExpectationRules

/-! Event tests as continuous linear functionals on the original Boolean L¹. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "eventI" => booleanSignedEventIntegral

private theorem coordinateEventDistribution_le_full {Z : Type*} [MeasurableSpace Z]
    (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (a : C) :
    coordinateEventDistribution β m a ≤ coordinateDistribution β joinLUB m := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [coordinateEventDistribution_apply β m a hs, coordinateDistribution_apply β joinLUB m hs]
  exact booleanMeasureMass_mono joinSeq joinLUB m inf_le_right

/-- An integrable original scalar remains integrable on each original event
when evaluated through any of its Borel coordinates. -/
theorem booleanL1_coordinate_integrable {Z : Type*} [MeasurableSpace Z]
    (m : BooleanSigmaMeasureData C joinSeq)
    (β : SigmaBooleanEvaluation Z C joinSeq) (f : BooleanL1 m)
    (F : Z → ℝ) (hF : Measurable F)
    (he : (coordinateScalar β joinLUB F hF).toRational = f.scalar) (a : C) :
    Integrable F (coordinateEventDistribution β m a) := by
  have h := f.finite_modular
  rw [booleanL1_modular_eq, ← he, booleanScalarAbs_coordinate, booleanPositiveIntegral_coordinate] at h
  have hi : Integrable F (coordinateDistribution β joinLUB m) :=
    ⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_norm F).mpr
      (by simpa only [Real.norm_eq_abs] using h)⟩
  exact hi.mono_measure (coordinateEventDistribution_le_full m β a)

/-- An original event test has norm at most one on the original L¹. -/
theorem booleanL1_eventIntegral_abs_le (m : BooleanSigmaMeasureData C joinSeq) (f : BooleanL1 m) (a : C) :
    |eventI m f.scalar a| ≤ ‖f‖ := by
  let β := booleanScalarEvaluation joinSeq joinLUB f.scalar
  have he : (coordinateScalar β joinLUB id measurable_id).toRational = f.scalar :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f.scalar)
  have hi := booleanL1_coordinate_integrable m β f id measurable_id he a
  rw [booleanL1_norm_eq, ← he, booleanSignedEventIntegral_coordinate β m a id measurable_id hi,
    booleanScalarAbs_coordinate, booleanPositiveIntegral_coordinate]
  calc
    _ ≤ ∫ y, |id y| ∂coordinateEventDistribution β m a := abs_integral_le_integral_abs
    _ = (∫⁻ y, ENNReal.ofReal |id y| ∂coordinateEventDistribution β m a).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (measurable_id.abs).aestronglyMeasurable
    _ ≤ _ := by
      have h := f.finite_modular
      rw [booleanL1_modular_eq, ← he, booleanScalarAbs_coordinate, booleanPositiveIntegral_coordinate] at h
      exact ENNReal.toReal_mono h.ne (lintegral_mono' (coordinateEventDistribution_le_full m β a) le_rfl)

private def booleanL1_eventTestLinear (m : BooleanSigmaMeasureData C joinSeq) (a : C) : BooleanL1 m →ₗ[ℝ] ℝ where
  toFun f := eventI m f.scalar a
  map_add' f g := by
    let z : Fin 2 → Scalar := ![f.scalar, g.scalar]
    let β := intrinsicJointBorel joinSeq joinLUB z
    let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
    let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
    have hF : Measurable F := measurable_pi_apply 0
    have hG : Measurable G := measurable_pi_apply 1
    have heF : (coordinateScalar β joinLUB F hF).toRational = f.scalar := jointCoordinate_eq z 0
    have heG : (coordinateScalar β joinLUB G hG).toRational = g.scalar := jointCoordinate_eq z 1
    have hiF := booleanL1_coordinate_integrable m β f F hF heF a
    have hiG := booleanL1_coordinate_integrable m β g G hG heG a
    change eventI m (f + g).scalar a = _
    rw [BooleanNakanoSpace.scalar_add, ← heF, ← heG, booleanScalarAdd_coordinate,
      booleanSignedEventIntegral_coordinate β m a _ (hF.add hG) (hiF.add hiG),
      booleanSignedEventIntegral_coordinate β m a F hF hiF,
      booleanSignedEventIntegral_coordinate β m a G hG hiG]
    exact integral_add hiF hiG
  map_smul' t f := by
    let β := booleanScalarEvaluation joinSeq joinLUB f.scalar
    have he : (coordinateScalar β joinLUB id measurable_id).toRational = f.scalar :=
      IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f.scalar)
    have hi := booleanL1_coordinate_integrable m β f id measurable_id he a
    change eventI m (t • f).scalar a = t * eventI m f.scalar a
    rw [BooleanNakanoSpace.scalar_smul, ← he, booleanScalarSmul_coordinate,
      booleanSignedEventIntegral_coordinate β m a _ (measurable_const.mul measurable_id) (hi.const_mul t),
      booleanSignedEventIntegral_coordinate β m a _ measurable_id hi, integral_const_mul]

/-- Integration over any original event is a continuous linear functional. -/
def booleanL1_eventTest (m : BooleanSigmaMeasureData C joinSeq) (a : C) : BooleanL1 m →L[ℝ] ℝ :=
  (booleanL1_eventTestLinear m a).mkContinuous 1 (fun f => by
    simpa only [Real.norm_eq_abs, one_mul] using booleanL1_eventIntegral_abs_le m f a)

@[simp] theorem booleanL1_eventTest_apply (m : BooleanSigmaMeasureData C joinSeq) (a : C) (f : BooleanL1 m) :
    booleanL1_eventTest m a f = eventI m f.scalar a := rfl

end
end NakanoLattices
