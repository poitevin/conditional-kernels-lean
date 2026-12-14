import NakanoLattices.Conditioning.ConditionalQuantileThresholds

/-! Conditional division of lower quantiles on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "scale" => booleanScalarSmul joinSeq joinLUB
local notation "divide" => booleanScalarDiv joinSeq joinLUB

private theorem leEvent_ratConst (f : Scalar) (r : ℚ) :
    booleanScalarLEEvent f (constS (r : ℝ)) = (f.cut r)ᶜ := by
  rw [booleanScalarLEEvent_realConst]
  simpa only [compl_Ioi, booleanScalarEvaluation_cut] using
    (unary f).map_compl (Ioi (r : ℝ)) measurableSet_Ioi

private theorem divide_comparison (Z h : Scalar) (hh : h.cut 0 = ⊤) (r : ℝ) :
    booleanScalarLEEvent (divide Z h) (constS r) = booleanScalarLEEvent Z (scale r h) := by
  let z : Fin 2 → Scalar := ![Z, h]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have eZ : (coordinateScalar β joinLUB F hF).toRational = Z := jointCoordinate_eq z 0
  have eh : (coordinateScalar β joinLUB G hG).toRational = h := jointCoordinate_eq z 1
  have hdiv := booleanScalarDiv_coordinate joinSeq joinLUB β F G hF hG
  have hmul := booleanScalarSmul_coordinate joinSeq joinLUB β r G hG
  change divide (coordinateScalar β joinLUB F hF).toRational (coordinateScalar β joinLUB G hG).toRational =
    (coordinateScalar β joinLUB (fun x => F x / G x) (hF.div hG)).toRational at hdiv
  change scale r (coordinateScalar β joinLUB G hG).toRational =
    (coordinateScalar β joinLUB (fun x => r * G x) (hG.const_mul r)).toRational at hmul
  rw [eZ, eh] at hdiv
  rw [eh] at hmul
  rw [hdiv, hmul, ← eZ, booleanScalarConst_coordinate joinSeq joinLUB β r,
    booleanScalarLEEvent_coordinate, booleanScalarLEEvent_coordinate]
  let A := G ⁻¹' Ioi 0
  have hA : MeasurableSet A := hG measurableSet_Ioi
  have hfull : β.value A hA = ⊤ := by
    have e := intrinsicJointBorel_coordinateCut joinSeq joinLUB z 1 0
    rw [show z 1 = h from rfl] at e
    exact (show β.value A hA = h.cut 0 from by simpa only [Rat.cast_zero] using e).trans hh
  let B := {x | F x / G x ≤ r}
  let D := {x | F x ≤ r * G x}
  have hB : MeasurableSet B := measurableSet_le (hF.div hG) measurable_const
  have hD : MeasurableSet D := measurableSet_le hF (hG.const_mul r)
  change β.value B hB = β.value D hD
  have hBD : B ∩ A = D ∩ A := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, B, D]
    exact and_congr_left fun ha => div_le_iff₀ (show 0 < G x from ha)
  have hv : β.value (B ∩ A) (hB.inter hA) = β.value (D ∩ A) (hD.inter hA) := by congr 1
  rw [β.map_inter joinLUB B A hB hA, β.map_inter joinLUB D A hD hA, hfull, inf_top_eq, inf_top_eq] at hv
  exact hv

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH

/-- Lemma 6.9(4). Division by a positive conditioning-measurable scalar
passes through the lower conditional quantile. -/
theorem booleanConditionalLowerQuantile_div (Z h : Scalar) (hHh : ∀ r, h.cut r ∈ H)
    (hh : h.cut 0 = ⊤) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Q (divide Z h) t ht₀ ht₁ = divide (Q Z t ht₀ ht₁) h := by
  apply IntrinsicRationalScalar.ext
  intro r
  apply compl_injective
  rw [← leEvent_ratConst, ← leEvent_ratConst]
  have hconst (q : ℚ) : (constS (r : ℝ) : Scalar).cut q ∈ H := by
    rw [booleanScalarConst_cut]
    split_ifs <;> simp
  have hscale (q : ℚ) : (scale (r : ℝ) h).cut q ∈ H := by
    rw [booleanScalarSmul, intrinsicJointBorelApply_cut]
    exact conditioning_jointBorelValue_mem μ hμ H hH (fun _ : Fin 1 => h) (fun _ => hHh)
      ((measurable_const.mul (measurable_pi_apply (0 : Fin 1))) measurableSet_Ioi)
  rw [booleanConditionalLowerQuantile_threshold μ hμ H hH _ _ hconst t ht₀ ht₁,
    divide_comparison Z h hh, divide_comparison (Q Z t ht₀ ht₁) h hh,
    booleanConditionalLowerQuantile_threshold μ hμ H hH _ _ hscale t ht₀ ht₁]

end
end NakanoLattices
