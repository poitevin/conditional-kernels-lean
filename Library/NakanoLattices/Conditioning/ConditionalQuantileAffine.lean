import NakanoLattices.Conditioning.ConditionalQuantileThresholds

/-! Positive conditioning-measurable affine changes of lower quantiles. -/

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
local notation "addS" => booleanScalarAdd joinSeq joinLUB
local notation "mulS" => booleanScalarMul joinSeq joinLUB

private def affineThreshold (h k : Scalar) (r : ℝ) : Scalar :=
  intrinsicJointBorelApply joinSeq joinLUB ![h, k] (fun x => (r - x 1) / x 0)
    ((measurable_const.sub (measurable_pi_apply (1 : Fin 2))).div (measurable_pi_apply (0 : Fin 2)))

private theorem affine_comparison (Z h k : Scalar) (hh : h.cut 0 = ⊤) (r : ℝ) :
    booleanScalarLEEvent (addS (mulS h Z) k) (constS r) =
      booleanScalarLEEvent Z (affineThreshold h k r) := by
  let u : Fin 3 → Scalar := ![Z, h, k]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let K : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have hK : Measurable K := measurable_pi_apply 2
  have eF : (coordinateScalar β joinLUB F hF).toRational = Z := jointCoordinate_eq u 0
  have eG : (coordinateScalar β joinLUB G hG).toRational = h := jointCoordinate_eq u 1
  have eK : (coordinateScalar β joinLUB K hK).toRational = k := jointCoordinate_eq u 2
  let W (x : Fin 3 → ℝ) := G x * F x + K x
  have hW : Measurable W := (hG.mul hF).add hK
  have eW : addS (mulS h Z) k = (coordinateScalar β joinLUB W hW).toRational := by
    rw [← eG, ← eF, ← eK, booleanScalarMul_coordinate, booleanScalarAdd_coordinate]
  let T (x : Fin 3 → ℝ) := (r - K x) / G x
  have hT : Measurable T := (measurable_const.sub hK).div hG
  have eT : affineThreshold h k r = (coordinateScalar β joinLUB T hT).toRational := by
    let p : Fin 2 → (Fin 3 → ℝ) → ℝ := ![G, K]
    have hp (i : Fin 2) : Measurable (p i) := by fin_cases i <;> assumption
    have hp' : (fun i => (coordinateScalar β joinLUB (p i) (hp i)).toRational) = ![h, k] := by
      funext i
      fin_cases i
      · exact eG
      · exact eK
    rw [affineThreshold, ← hp']
    exact intrinsicJointBorelApply_of_coordinate joinSeq joinLUB β p hp _ _
  rw [eW, booleanScalarConst_coordinate joinSeq joinLUB β r, eT, ← eF,
    booleanScalarLEEvent_coordinate, booleanScalarLEEvent_coordinate]
  let A := G ⁻¹' Ioi 0
  have hA : MeasurableSet A := hG measurableSet_Ioi
  have hfull : β.value A hA = ⊤ := by
    have e := intrinsicJointBorel_coordinateCut joinSeq joinLUB u 1 0
    rw [show u 1 = h from rfl, hh] at e
    simpa only [Rat.cast_zero] using e
  let B := {x | W x ≤ r}
  let D := {x | F x ≤ T x}
  have hB : MeasurableSet B := measurableSet_le hW measurable_const
  have hD : MeasurableSet D := measurableSet_le hF hT
  change β.value B hB = β.value D hD
  have hBD : B ∩ A = D ∩ A := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, B, D]
    refine and_congr_left fun ha => ?_
    change 0 < G x at ha
    change G x * F x + K x ≤ r ↔ F x ≤ (r - K x) / G x
    rw [le_div_iff₀ ha, mul_comm (F x), le_sub_iff_add_le]
  have hv : β.value (B ∩ A) (hB.inter hA) = β.value (D ∩ A) (hD.inter hA) := by congr 1
  rwa [β.map_inter joinLUB B A hB hA, β.map_inter joinLUB D A hD hA, hfull, inf_top_eq, inf_top_eq] at hv

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH

/-- The positive affine clause of Corollary 6.11 for conditioning-measurable
scale and shift. -/
theorem booleanConditionalLowerQuantile_affine (Z h k : Scalar)
    (hHh : ∀ r, h.cut r ∈ H) (hHk : ∀ r, k.cut r ∈ H) (hh : h.cut 0 = ⊤)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Q (addS (mulS h Z) k) t ht₀ ht₁ = addS (mulS h (Q Z t ht₀ ht₁)) k := by
  apply IntrinsicRationalScalar.ext
  intro r
  have hc (f : Scalar) : booleanScalarLEEvent f (constS (r : ℝ)) = (f.cut r)ᶜ := by
    rw [booleanScalarLEEvent_realConst]
    simpa only [compl_Ioi, booleanScalarEvaluation_cut] using
      (unary f).map_compl (Ioi (r : ℝ)) measurableSet_Ioi
  apply compl_injective
  rw [← hc, ← hc]
  have hconst (s : ℚ) : (constS (r : ℝ) : Scalar).cut s ∈ H := by
    rw [booleanScalarConst_cut]
    split_ifs <;> simp
  have hthreshold (s : ℚ) : (affineThreshold h k (r : ℝ)).cut s ∈ H := by
    rw [affineThreshold, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i v
    fin_cases i
    · exact hHh v
    · exact hHk v
  rw [booleanConditionalLowerQuantile_threshold μ hμ H hH _ _ hconst t ht₀ ht₁,
    affine_comparison Z h k hh, affine_comparison (Q Z t ht₀ ht₁) h k hh,
    booleanConditionalLowerQuantile_threshold μ hμ H hH _ _ hthreshold t ht₀ ht₁]

end
end NakanoLattices
