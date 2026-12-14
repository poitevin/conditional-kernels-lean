import NakanoLattices.Conditioning.ConditionalDistributionAtoms
import NakanoLattices.Conditioning.ConditionalIndependence

/-! The contribution of a conditioning atom to a relative rectangle. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "onEvent" => booleanScalarOnEvent (cSup := joinSeq) (hcSup := joinLUB)
local notation "eventI" => booleanSignedEventIntegral

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH

private theorem constant_bounded (r : ℝ) : BooleanScalarBoundedBy ‖r‖₊ (constS r : Scalar) := by
  let β := intrinsicJointBorel joinSeq joinLUB (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Scalar)
  rw [booleanScalarConst_coordinate joinSeq joinLUB β r]
  exact coordinate_boundedBy_of_pointwise β (fun _ => r) measurable_const _ (fun _ => by
    rw [coe_nnnorm, Real.norm_eq_abs])

include hμ in
/-- The signed integral of a constant on an original event. -/
theorem booleanSignedEventIntegral_const (c : C) (r : ℝ) :
    eventI μ (constS r) c = r * (μ.mass c).toReal := by
  let β := intrinsicJointBorel joinSeq joinLUB (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Scalar)
  letI := isFiniteMeasure_coordinateEventDistribution β μ hμ c
  rw [booleanScalarConst_coordinate joinSeq joinLUB β r,
    booleanSignedEventIntegral_coordinate β μ c _ measurable_const (integrable_const r),
    integral_const, Measure.real_def, coordinateEventDistribution_univ, smul_eq_mul, mul_comm]

/-- The atomic contribution in the relative-product calculation is the
product of the two intersection masses divided by the atom mass. -/
theorem booleanRelativeRectangle_integral_on_atom (a b : C) (c : H) (hc : IsAtom c) :
    eventI μ (mul (PrH a) (PrH b)) c =
      (μ.mass ((c : C) ⊓ a)).toReal * (μ.mass ((c : C) ⊓ b)).toReal / (μ.mass c).toReal := by
  have ha := booleanEventProbability_spec μ hμ H hH a
  have hb := booleanEventProbability_spec μ hμ H hH b
  let r := (μ.mass ((c : C) ⊓ a)).toReal / (μ.mass c).toReal
  have hconst : onEvent (c : C) (PrH a) = onEvent (c : C) (constS r) := by
    apply IntrinsicRationalScalar.ext
    intro q
    rw [booleanScalarOnEvent_cut, booleanScalarOnEvent_cut]
    have h := booleanScalar_cut_on_conditioningAtom μ hμ H c hc (PrH a) 1 ha.1 ha.2.1 q
    rw [booleanEventProbability_eventIntegral μ hμ H hH a (c : C) c.2] at h
    exact congrArg (fun a => a ⊔ if q < 0 then (c : C)ᶜ else ⊥) h
  let d := (c : C) ⊓ b
  have hdc : d ⊓ (c : C) = d := inf_eq_left.mpr inf_le_left
  calc
    _ = eventI μ (mul (PrH a) (χ b)) c :=
      booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH a) (χ b) (PrH b)
        1 1 ha.1 (booleanScalarIndicator_bounded b) hb.1 ha.2.1 hb.2 c c.2
    _ = eventI μ (PrH a) d := by
      rw [booleanScalarMul_comm (PrH a) (χ b),
        booleanSignedEventIntegral_indicator_mul μ hμ b (c : C) _ 1 ha.1]
    _ = eventI μ (onEvent (c : C) (PrH a)) d := by
      rw [booleanSignedEventIntegral_onEvent μ hμ (c : C) d _ 1 ha.1, hdc]
    _ = eventI μ (onEvent (c : C) (constS r)) d := by rw [hconst]
    _ = eventI μ (constS r) d := by
      rw [booleanSignedEventIntegral_onEvent μ hμ (c : C) d _ _ (constant_bounded r), hdc]
    _ = _ := by
      rw [booleanSignedEventIntegral_const μ hμ]
      unfold r d
      ring

end
end NakanoLattices
