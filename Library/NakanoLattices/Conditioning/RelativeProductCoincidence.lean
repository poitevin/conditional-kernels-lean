import NakanoLattices.Conditioning.BooleanSquaredDifference
import NakanoLattices.Conditioning.RelativeFreeProduct

/-! Variance and agreement of the two relative-product copies. -/

namespace NakanoLattices.RelativeGridCompletion

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" A => IntrinsicRationalScalar A ⊥ ⊤
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "sub" => booleanScalarSub joinSeq joinLUB
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral
local notation "integralS" => booleanSignedIntegral joinSeq joinLUB

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "ν" => sigmaMeasure μ hμ H hH
local notation "L" => left μ hμ H hH
local notation "R" => right μ hμ H hH
local notation "hL" => left_leftOrdContinuous μ hμ H hH
local notation "hR" => right_leftOrdContinuous μ hμ H hH
local notation "liftL" => leftScalar μ hμ H hH
local notation "liftR" => rightScalar μ hμ H hH
local notation "CE" => booleanConditionalExpectation μ hμ H hH

set_option maxHeartbeats 800000 in
/-- The squared difference of the two bounded copies is twice the
source squared difference from its conditional expectation. -/
theorem integral_squaredDifference (F : Scalar C) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M F) :
    integralS ν (mul (sub (liftL F) (liftR F)) (sub (liftL F) (liftR F))) =
      2 * integralS μ (mul (sub F (CE F M hf)) (sub F (CE F M hf))) := by
  let U := CE F M hf
  have hl : BooleanScalarBoundedBy M (liftL F) := scalarMap_bounded L hL hf
  have hr : BooleanScalarBoundedBy M (liftR F) := scalarMap_bounded R hR hf
  have hsL : mul (liftL F) (liftL F) = liftL (mul F F) := (scalarMap_mul L hL F F).symm
  have hsR : mul (liftR F) (liftR F) = liftR (mul F F) := (scalarMap_mul R hR F F).symm
  have hiL := left_eventIntegral μ hμ H hH (mul F F) ⊤
  rw [map_top L, booleanSignedEventIntegral_top, booleanSignedEventIntegral_top, ← hsL] at hiL
  have hiR := right_eventIntegral μ hμ H hH (mul F F) ⊤
  rw [map_top R, booleanSignedEventIntegral_top, booleanSignedEventIntegral_top, ← hsR] at hiR
  have hmoment : integralS ν (mul (liftL F) (liftR F)) = integralS μ (mul U U) :=
    mixed_moment μ hμ H hH F F M M hf hf
  calc
    _ = integralS ν (mul (liftL F) (liftL F)) -
        2 * integralS ν (mul (liftL F) (liftR F)) +
        integralS ν (mul (liftR F) (liftR F)) :=
      booleanSignedIntegral_sq_sub ν (target_finite μ hμ H hH) _ _ M M hl hr
    _ = 2 * integralS μ (mul (sub F U) (sub F U)) := by
      rw [hiL, hiR, hmoment, booleanSignedIntegral_sq_sub_conditionalExpectation μ hμ H hH F M hf]
      generalize integralS μ (mul F F) = a
      generalize integralS μ (mul U U) = b
      ring

private theorem cuts_mem_of_bounded_copies_eq (F : Scalar C) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M F) (he : liftL F = liftR F) :
    ∀ q, F.cut q ∈ H := by
  let U := CE F M hf
  have hu := booleanConditionalExpectation_spec μ hμ H hH F M hf
  have htests (b : C) : eventI μ U b = eventI μ F b := by
    rw [← leftScalar_right_eventIntegral μ hμ H hH F M hf, he, right_eventIntegral]
  have heq : U = F := booleanConditionalExpectation_unique (H := ⊤) μ hμ hu.1 hf
    ⟨fun _ => BooleanSubalgebra.mem_top, fun b _ => htests b⟩
    ⟨fun _ => BooleanSubalgebra.mem_top, fun _ _ => rfl⟩
  rw [← heq]
  exact hu.2.1

private theorem scalarMap_indicator {D : Type*} [CompleteBooleanAlgebra D]
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j) (a : C) :
    intrinsicScalarMap j hj (χ a) = χ (j a) := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicScalarMap_cut, booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  split_ifs <;> simp

/-- The copies of any scalar coincide exactly when its rational cuts lie in
the conditioning algebra. Each cut can be tested using its bounded indicator. -/
theorem copies_eq_iff (F : Scalar C) : liftL F = liftR F ↔ ∀ q, F.cut q ∈ H := by
  constructor
  · intro he q
    have ha : L (F.cut q) = R (F.cut q) := congrArg (fun f : Scalar P => f.cut q) he
    have hχ : liftL (χ (F.cut q)) = liftR (χ (F.cut q)) := by
      change intrinsicScalarMap L hL (χ (F.cut q)) = intrinsicScalarMap R hR (χ (F.cut q))
      rw [scalarMap_indicator, scalarMap_indicator, ha]
    have h := cuts_mem_of_bounded_copies_eq μ hμ H hH _ 1
      (booleanScalarIndicator_bounded (F.cut q)) hχ (1 / 2)
    simpa only [booleanScalarIndicator_cut, if_neg (by norm_num : ¬ (1 / 2 : ℚ) < 0),
      if_pos (by norm_num : (1 / 2 : ℚ) < 1)] using h
  · intro h
    apply IntrinsicRationalScalar.ext
    intro q
    exact left_eq_right_of_mem μ hμ H hH (h q)

end
end NakanoLattices.RelativeGridCompletion
