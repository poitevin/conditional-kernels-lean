import NakanoLattices.Conditioning.ConditionalEventAgreement
import NakanoLattices.Conditioning.RelativeRectangleAtom

/-! The rectangle masses for the relative free product. -/

namespace NakanoLattices

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH

include μ hμ H hH in
/-- The mass prescribed for a rectangle by Proposition 6.16. -/
def booleanRelativeRectangleMass (a b : C) : ℝ :=
  eventI μ (mul (PrH a) (PrH b)) ⊤

local notation "massR" => booleanRelativeRectangleMass μ hμ H hH

theorem booleanRelativeRectangleMass_comm (a b : C) : massR a b = massR b a := by
  unfold booleanRelativeRectangleMass
  rw [booleanScalarMul_comm (PrH a) (PrH b)]

/-- The prescription can be evaluated by integrating the conditional
probability of the first event over the second original event. -/
theorem booleanRelativeRectangleMass_eq_eventIntegral (a b : C) :
    massR a b = eventI μ (PrH a) b := by
  have ha := booleanEventProbability_spec μ hμ H hH a
  have hb := booleanEventProbability_spec μ hμ H hH b
  unfold booleanRelativeRectangleMass
  rw [booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH a) (χ b) (PrH b) 1 1 ha.1
      (booleanScalarIndicator_bounded b) hb.1 ha.2.1 hb.2 ⊤ H.top_mem,
    booleanScalarMul_comm (PrH a) (χ b),
    booleanSignedEventIntegral_indicator_mul μ hμ b ⊤ _ 1 ha.1, top_inf_eq]

private theorem const_zero_bounded_one : BooleanScalarBoundedBy 1 (constS 0 : Scalar) := by
  constructor <;> intro q <;> rw [booleanScalarConst_cut, booleanScalarConst_cut]
  · by_cases hq : (q : ℝ) < -1
    · simp [hq, hq.trans (by norm_num : (-1 : ℝ) < 0)]
    · simp [hq]
  · by_cases hq : (q : ℝ) < 0
    · simp [hq, hq.trans zero_lt_one]
    · simp [hq]

theorem booleanRelativeRectangleMass_nonneg (a b : C) : 0 ≤ massR a b := by
  rw [booleanRelativeRectangleMass_eq_eventIntegral]
  have h := booleanSignedEventIntegral_mono μ hμ const_zero_bounded_one
    (booleanEventProbability_spec μ hμ H hH a).1 (booleanEventProbability_bounds μ hμ H hH a).1 b
  simpa only [booleanSignedEventIntegral_const μ hμ, zero_mul] using h

@[simp] theorem booleanRelativeRectangleMass_bot_left (b : C) : massR ⊥ b = 0 := by
  rw [booleanRelativeRectangleMass_eq_eventIntegral, booleanEventProbability_bot,
    booleanSignedEventIntegral_const μ hμ, zero_mul]

@[simp] theorem booleanRelativeRectangleMass_bot_right (a : C) : massR a ⊥ = 0 := by
  rw [booleanRelativeRectangleMass_comm, booleanRelativeRectangleMass_bot_left]

@[simp] theorem booleanRelativeRectangleMass_top_right (a : C) :
    massR a ⊤ = (μ.mass a).toReal := by
  rw [booleanRelativeRectangleMass_eq_eventIntegral,
    booleanEventProbability_eventIntegral μ hμ H hH a ⊤ H.top_mem, top_inf_eq]

@[simp] theorem booleanRelativeRectangleMass_top_left (b : C) :
    massR ⊤ b = (μ.mass b).toReal := by
  rw [booleanRelativeRectangleMass_comm, booleanRelativeRectangleMass_top_right]

theorem booleanRelativeRectangleMass_sup_left {a a' : C} (h : Disjoint a a') (b : C) :
    massR (a ⊔ a') b = massR a b + massR a' b := by
  rw [booleanRelativeRectangleMass_eq_eventIntegral, booleanRelativeRectangleMass_eq_eventIntegral,
    booleanRelativeRectangleMass_eq_eventIntegral, booleanEventProbability_sup_of_disjoint μ hμ H hH a a' h,
    booleanSignedEventIntegral_add μ hμ (booleanEventProbability_spec μ hμ H hH a).1
      (booleanEventProbability_spec μ hμ H hH a').1]

theorem booleanRelativeRectangleMass_sup_right (a : C) {b b' : C} (h : Disjoint b b') :
    massR a (b ⊔ b') = massR a b + massR a b' := by
  rw [booleanRelativeRectangleMass_comm μ hμ H hH a, booleanRelativeRectangleMass_sup_left μ hμ H hH h,
    booleanRelativeRectangleMass_comm μ hμ H hH b a, booleanRelativeRectangleMass_comm μ hμ H hH b' a]

/-- On rectangles with a side in the conditioning algebra, the
prescription is the mass of the original intersection. -/
theorem booleanRelativeRectangleMass_eq_inf_of_mem_right (a b : C) (hb : b ∈ H) :
    massR a b = (μ.mass (b ⊓ a)).toReal :=
  (booleanRelativeRectangleMass_eq_eventIntegral μ hμ H hH a b).trans
    (booleanEventProbability_eventIntegral μ hμ H hH a b hb)

theorem booleanRelativeRectangleMass_eq_inf_of_mem_left (a b : C) (ha : a ∈ H) :
    massR a b = (μ.mass (a ⊓ b)).toReal :=
  (booleanRelativeRectangleMass_comm μ hμ H hH a b).trans
    (booleanRelativeRectangleMass_eq_inf_of_mem_right μ hμ H hH b a ha)

end
end NakanoLattices
