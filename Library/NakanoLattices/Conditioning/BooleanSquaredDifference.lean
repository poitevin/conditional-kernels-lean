import NakanoLattices.Conditioning.ConditionalIndependence

/-! The square expansion common to the relative product and the Haar variance identities. -/

namespace NakanoLattices

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" A => IntrinsicRationalScalar A ⊥ ⊤
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "sub" => booleanScalarSub joinSeq joinLUB
local notation "integralS" => booleanSignedIntegral joinSeq joinLUB

/-- Expand the square of a difference on the original finite Boolean algebra. -/
theorem booleanSignedIntegral_sq_sub {D : Type*} [CompleteBooleanAlgebra D]
    (ν : BooleanSigmaMeasureData D (fun a : ℕ → D => ⨆ n, a n)) (hν : ν.mass ⊤ ≠ ∞)
    (f g : Scalar D) (M N : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g) :
    integralS ν (mul (sub f g) (sub f g)) =
      integralS ν (mul f f) - 2 * integralS ν (mul f g) + integralS ν (mul g g) := by
  let u : Fin 2 → Scalar D := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have heF : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq u 0
  have heG : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq u 1
  have hbF : BooleanScalarBoundedBy M (coordinateScalar β joinLUB F hF).toRational := heF ▸ hf
  have hbG : BooleanScalarBoundedBy N (coordinateScalar β joinLUB G hG).toRational := heG ▸ hg
  let ρ := coordinateEventDistribution β ν ⊤
  have hiF := eventCoordinate_integrable ν hν β ⊤ hF hbF
  have hiG := eventCoordinate_integrable ν hν β ⊤ hG hbG
  have hnF := eventCoordinate_ae_abs_le ν β ⊤ hF hbF
  have hnG := eventCoordinate_ae_abs_le ν β ⊤ hG hbG
  have hiFF := hiF.mul_bdd hF.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hnF)
  have hiFG := hiF.mul_bdd hG.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hnG)
  have hiGG := hiG.mul_bdd hG.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hnG)
  have hb : ∀ᵐ z ∂ρ, ‖F z - G z‖ ≤ (M : ℝ) + N := by
    filter_upwards [hnF, hnG] with z h₁ h₂
    exact (norm_sub_le _ _).trans (by simpa only [Real.norm_eq_abs] using add_le_add h₁ h₂)
  have hi := (hiF.sub hiG).mul_bdd (hF.sub hG).aestronglyMeasurable hb
  simp only [← booleanSignedEventIntegral_top, ← heF, ← heG, booleanScalarSub_coordinate,
    booleanScalarMul_coordinate]
  rw [booleanSignedEventIntegral_coordinate β ν ⊤ _ ((hF.sub hG).mul (hF.sub hG)) hi,
    booleanSignedEventIntegral_coordinate β ν ⊤ _ (hF.mul hF) hiFF,
    booleanSignedEventIntegral_coordinate β ν ⊤ _ (hF.mul hG) hiFG,
    booleanSignedEventIntegral_coordinate β ν ⊤ _ (hG.mul hG) hiGG]
  change (∫ z, (F z - G z) * (F z - G z) ∂ρ) = _
  have he : (fun z => (F z - G z) * (F z - G z)) =
      fun z => F z * F z - 2 * (F z * G z) + G z * G z := by
    funext z
    ring
  rw [he]
  refine (integral_add (hiFF.sub (hiFG.const_mul 2)) hiGG).trans ?_
  simp only [Pi.sub_apply, integral_sub hiFF (hiFG.const_mul 2), integral_const_mul]

/-- Testing the conditional expectation against itself gives the cross term in the variance. -/
theorem booleanSignedIntegral_sq_sub_conditionalExpectation {C : Type*} [CompleteBooleanAlgebra C]
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (F : Scalar C) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M F) :
    let U := booleanConditionalExpectation μ hμ H hH F M hf
    integralS μ (mul (sub F U) (sub F U)) = integralS μ (mul F F) - integralS μ (mul U U) := by
  let U := booleanConditionalExpectation μ hμ H hH F M hf
  have hu := booleanConditionalExpectation_spec μ hμ H hH F M hf
  have hcross : integralS μ (mul F U) = integralS μ (mul U U) := by
    rw [booleanScalarMul_comm F U]
    exact booleanSignedIntegral_mul_conditioning μ hμ H hH U F M M hu.1 hf hu.2.1
  dsimp only
  rw [booleanSignedIntegral_sq_sub μ hμ F U M M hf hu.1, hcross]
  ring

end
end NakanoLattices
