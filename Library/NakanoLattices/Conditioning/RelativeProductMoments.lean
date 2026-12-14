import NakanoLattices.Conditioning.RelativeProductEmbeddings
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport

/-! Bounded mixed moments in the original relative Boolean product. -/

namespace NakanoLattices.RelativeGridCompletion

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" A => IntrinsicRationalScalar A ⊥ ⊤
local notation "Mass" A => BooleanSigmaMeasureData A (fun a : ℕ → A => ⨆ n, a n)
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "neg" => booleanScalarNeg joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral
local notation "integralS" => booleanSignedIntegral joinSeq joinLUB

section ScalarTransport

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)

local notation "J" => intrinsicScalarMap j hj

private theorem scalarMap_const (r : ℝ) : J (constS r) = constS r := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicScalarMap_cut, booleanScalarConst_cut, booleanScalarConst_cut]
  split <;> simp

theorem scalarMap_bounded {f : Scalar C} {M : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) : BooleanScalarBoundedBy M (J f) := by
  constructor
  · rw [← scalarMap_const j hj]
    exact intrinsicScalarMap_monotone j hj hf.1
  · rw [← scalarMap_const j hj]
    exact intrinsicScalarMap_monotone j hj hf.2

theorem scalarMap_mul (f g : Scalar C) : J (mul f g) = mul (J f) (J g) := by
  unfold booleanScalarMul
  exact intrinsicScalarMap_jointBorelApply_pair joinSeq joinSeq joinLUB joinLUB j hj f g _ _

private theorem scalarMap_neg (f : Scalar C) : J (neg f) = neg (J f) := by
  unfold booleanScalarNeg
  exact intrinsicScalarMap_jointBorelApply joinSeq joinSeq joinLUB joinLUB j hj
    (fun _ : Fin 1 => f) (fun z => -z 0) (measurable_pi_apply (0 : Fin 1)).neg

private theorem scalarMap_eventIntegral (μ : Mass C) (ν : Mass D)
    (h : ∀ a, ν.mass (j a) = μ.mass a) (f : Scalar C) (a : C) :
    eventI ν (J f) (j a) = eventI μ f a := by
  have hw (g : Scalar C) :
      booleanWeightedEventMass joinSeq joinLUB ν (J g) (j a) =
        booleanWeightedEventMass joinSeq joinLUB μ g a := by
    rw [booleanWeightedEventMass_eq_lintegral, booleanWeightedEventMass_eq_lintegral]
    apply lintegral_congr
    intro t
    rw [intrinsicScalarMap_booleanRealCut joinSeq joinSeq joinLUB joinLUB j hj,
      ← map_inf j, h]
  rw [booleanSignedEventIntegral, booleanSignedEventIntegral, ← scalarMap_neg j hj f, hw, hw]

private theorem eventIntegral_indicator (ν : Mass D) (hν : ν.mass ⊤ ≠ ∞) (a b : D) :
    eventI ν (χ a) b = (ν.mass (b ⊓ a)).toReal := by
  let T : BooleanSubalgebra D := ⊤
  have hT : IsCountableSupClosed joinSeq T := fun _ _ => BooleanSubalgebra.mem_top
  have ht := booleanEventProbability_eventIntegral ν hν T hT a b BooleanSubalgebra.mem_top
  rwa [booleanEventProbability_fix ν hν T hT a BooleanSubalgebra.mem_top] at ht

end ScalarTransport

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : Mass C) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "ν" => sigmaMeasure μ hμ H hH
local notation "L" => left μ hμ H hH
local notation "R" => right μ hμ H hH
local notation "hL" => left_leftOrdContinuous μ hμ H hH
local notation "hR" => right_leftOrdContinuous μ hμ H hH
local notation "CE" => booleanConditionalExpectation μ hμ H hH
local notation "PrH" => booleanEventProbability μ hμ H hH

/-- Lift a scalar by transporting its rational cuts into the first copy. -/
def leftScalar : (Scalar C) → (Scalar P) := intrinsicScalarMap L hL

/-- Lift a scalar by transporting its rational cuts into the second copy. -/
def rightScalar : (Scalar C) → (Scalar P) := intrinsicScalarMap R hR

local notation "liftL" => leftScalar μ hμ H hH
local notation "liftR" => rightScalar μ hμ H hH

theorem target_finite : (ν).mass ⊤ ≠ ∞ := by
  rwa [sigmaMeasure_mass_top]

theorem left_eventIntegral (F : Scalar C) (a : C) :
    eventI ν (liftL F) (L a) = eventI μ F a :=
  scalarMap_eventIntegral L hL μ ν (left_mass μ hμ H hH) F a

theorem right_eventIntegral (F : Scalar C) (a : C) :
    eventI ν (liftR F) (R a) = eventI μ F a :=
  scalarMap_eventIntegral R hR μ ν (right_mass μ hμ H hH) F a

/-- Indicator tests on the first copy are exactly the prescribed rectangle masses. -/
private theorem rectangle_test (a b : C) :
    eventI ν (liftL (PrH b)) (L a) = eventI ν (χ (R b)) (L a) := by
  rw [left_eventIntegral, eventIntegral_indicator ν (target_finite μ hμ H hH)]
  rw [← booleanRelativeRectangleMass_eq_eventIntegral μ hμ H hH b a,
    booleanRelativeRectangleMass_comm μ hμ H hH b a]
  change booleanRelativeRectangleMass μ hμ H hH a b =
    (ENNReal.ofReal (mass μ hμ H hH (L a ⊓ R b))).toReal
  rw [ENNReal.toReal_ofReal (mass_nonneg μ hμ H hH _), left_apply, right_apply,
    mass_leftEvent_inf_rightEvent]

/-- The rectangle identity extends to one bounded factor by applying the
simple-function approximation theorem to its original Borel events. -/
theorem leftScalar_right_eventIntegral (F : Scalar C) (M : ℝ≥0)
    (hF : BooleanScalarBoundedBy M F) (b : C) :
    eventI ν (liftL F) (R b) = eventI μ (CE F M hF) b := by
  have hp := booleanEventProbability_spec μ hμ H hH b
  have hu := booleanConditionalExpectation_spec μ hμ H hH F M hF
  have hb := target_finite μ hμ H hH
  have hLF : BooleanScalarBoundedBy M (liftL F) := scalarMap_bounded L hL hF
  have htest := booleanSignedEventIntegral_mul_of_scalarTests ν hb
    (liftL F) (χ (R b)) (liftL (PrH b)) M 1 hLF
    (booleanScalarIndicator_bounded (R b)) (scalarMap_bounded L hL hp.1) ⊤ (by
      intro A hA
      rw [top_inf_eq]
      change eventI ν (liftL (PrH b)) ((unary (intrinsicScalarMap L hL F)).value A hA) =
        eventI ν (χ (R b)) ((unary (intrinsicScalarMap L hL F)).value A hA)
      rw [intrinsicScalarMap_booleanValue joinSeq joinSeq joinLUB joinLUB L hL F hA]
      exact rectangle_test μ hμ H hH _ b)
  rw [booleanScalarMul_comm (liftL F) (χ (R b)),
    booleanSignedEventIntegral_indicator_mul ν hb _ _ _ M hLF,
    top_inf_eq] at htest
  have hmul : mul (liftL F) (liftL (PrH b)) = liftL (mul F (PrH b)) :=
    (scalarMap_mul L hL F (PrH b)).symm
  rw [hmul, ← map_top L, left_eventIntegral] at htest
  rw [← htest, booleanScalarMul_comm F (PrH b),
    ← booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH b) F _ 1 M
      hp.1 hF hu.1 hp.2.1 hu.2 ⊤ H.top_mem,
    booleanScalarMul_comm (PrH b),
    booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (CE F M hF) (χ b) _
      M 1 hu.1 (booleanScalarIndicator_bounded b) hp.1 hu.2.1 hp.2 ⊤ H.top_mem,
    booleanScalarMul_comm (CE F M hF) (χ b),
    booleanSignedEventIntegral_indicator_mul μ hμ b ⊤ _ M hu.1, top_inf_eq]

/-- Proposition 6.16's bounded mixed-moment formula on the complete Boolean
measure algebra built from the original relative grids. -/
theorem mixed_moment (F G : Scalar C) (M N : ℝ≥0)
    (hF : BooleanScalarBoundedBy M F) (hG : BooleanScalarBoundedBy N G) :
    integralS ν (mul (liftL F) (liftR G)) =
      integralS μ (mul (CE F M hF) (CE G N hG)) := by
  have hu := booleanConditionalExpectation_spec μ hμ H hH F M hF
  have hv := booleanConditionalExpectation_spec μ hμ H hH G N hG
  let U := CE F M hF
  have htest := booleanSignedEventIntegral_mul_of_scalarTests ν (target_finite μ hμ H hH)
    (liftR G) (liftL F) (liftR U) N M (scalarMap_bounded R hR hG)
    (scalarMap_bounded L hL hF) (scalarMap_bounded R hR hu.1) ⊤ (by
      intro A hA
      rw [top_inf_eq]
      change eventI ν (liftR U) ((unary (intrinsicScalarMap R hR G)).value A hA) =
        eventI ν (liftL F) ((unary (intrinsicScalarMap R hR G)).value A hA)
      rw [intrinsicScalarMap_booleanValue joinSeq joinSeq joinLUB joinLUB R hR G hA,
        right_eventIntegral, leftScalar_right_eventIntegral μ hμ H hH F M hF])
  rw [← booleanSignedEventIntegral_top, ← booleanSignedEventIntegral_top,
    booleanScalarMul_comm (liftL F), ← htest]
  have hm : mul (liftR G) (liftR U) = liftR (mul G U) := (scalarMap_mul R hR G U).symm
  rw [hm, ← map_top R, right_eventIntegral, booleanScalarMul_comm G U,
    booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH U G _ M N
      hu.1 hG hv.1 hu.2.1 hv.2 ⊤ H.top_mem]

end

end NakanoLattices.RelativeGridCompletion
