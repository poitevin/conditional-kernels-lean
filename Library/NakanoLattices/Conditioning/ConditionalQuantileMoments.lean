import NakanoLattices.Conditioning.ConditionalWeightedTail
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The conditional quantile moment estimate on the original algebra. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "weight" => booleanWeightedEventMass joinSeq joinLUB

/-- The scalar `|f| ^ q`, evaluated jointly with its real exponent. -/
def booleanScalarAbsPower (f q : Scalar) : Scalar :=
  intrinsicJointBorelApply joinSeq joinLUB ![f, q] (fun x => |x 0| ^ x 1)
    ((measurable_pi_apply (0 : Fin 2)).abs.pow (measurable_pi_apply (1 : Fin 2)))

theorem booleanScalarAbsPower_coordinate {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C (fun a : ℕ → C => ⨆ n, a n))
    (f q : X → ℝ) (hf : Measurable f) (hq : Measurable q) :
    booleanScalarAbsPower (coordinateScalar β joinLUB f hf).toRational
      (coordinateScalar β joinLUB q hq).toRational =
      (coordinateScalar β joinLUB (fun x => |f x| ^ q x) (hf.abs.pow hq)).toRational := by
  let u : Fin 2 → X → ℝ := ![f, q]
  have hu (i : Fin 2) : Measurable (u i) := by fin_cases i <;> assumption
  have e : (fun i => (coordinateScalar β joinLUB (u i) (hu i)).toRational) =
      ![(coordinateScalar β joinLUB f hf).toRational, (coordinateScalar β joinLUB q hq).toRational] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanScalarAbsPower, ← e]
  exact intrinsicJointBorelApply_of_coordinate joinSeq joinLUB β u hu _ _

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH

/-- Lemma 6.9(5). On each original conditioning event, the moment of the
lower quantile is at most the corresponding moment of the input divided
by the smaller tail level. The integrals take values in `ℝ≥0∞`. -/
theorem booleanConditionalLowerQuantile_moment (Z q : Scalar) (hq : ∀ r, q.cut r ∈ H)
    (hqpos : q.cut 0 = ⊤) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (c : C) (hc : c ∈ H) :
    weight μ (booleanScalarAbsPower (Q Z t ht₀ ht₁) q) c ≤
      ENNReal.ofReal ((min t (1 - t))⁻¹) * weight μ (booleanScalarAbsPower Z q) c := by
  let Y := Q Z t ht₀ ht₁
  let z : Fin 3 → Scalar := ![Z, Y, q]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let P : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have hP : Measurable P := measurable_pi_apply 2
  have eF : (coordinateScalar β joinLUB F hF).toRational = Z := jointCoordinate_eq z 0
  have eG : (coordinateScalar β joinLUB G hG).toRational = Y := jointCoordinate_eq z 1
  have eP : (coordinateScalar β joinLUB P hP).toRational = q := jointCoordinate_eq z 2
  have hY := booleanConditionalLowerQuantile_measurable μ hμ H hH Z t ht₀ ht₁
  have hPfull : β.value (P ⁻¹' Ioi 0) (hP measurableSet_Ioi) = ⊤ := by
    have h := congrArg (fun f : Scalar => f.cut 0) eP
    change (coordinateScalar β joinLUB P hP).toRational.cut 0 = q.cut 0 at h
    rw [hqpos] at h
    simpa only [IntrinsicRealScalar.toRational, coordinateScalar_cut, Rat.cast_zero] using h
  let ρ (d : C) := coordinateEventDistribution β μ d
  have hPpos (d : C) : ∀ᵐ x ∂ρ d, 0 < P x :=
    ae_mem_coordinateEventDistribution β μ (hP measurableSet_Ioi) (hPfull.symm ▸ le_top)
  let W (x : Fin 3 → ℝ) := |G x| ^ P x
  let V (x : Fin 3 → ℝ) := |F x| ^ P x
  have hW : Measurable W := hG.abs.pow hP
  have hV : Measurable V := hF.abs.pow hP
  let w := booleanScalarAbsPower Y q
  let v := booleanScalarAbsPower Z q
  have eW : w = (coordinateScalar β joinLUB W hW).toRational := by
    have h := booleanScalarAbsPower_coordinate β G P hG hP
    rw [eG, eP] at h
    exact h
  have eV : v = (coordinateScalar β joinLUB V hV).toRational := by
    have h := booleanScalarAbsPower_coordinate β F P hF hP
    rw [eF, eP] at h
    exact h
  have hWcond (r : ℚ) : w.cut r ∈ H := by
    rw [show w = booleanScalarAbsPower Y q from rfl, booleanScalarAbsPower, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i s
    fin_cases i
    · exact hY s
    · exact hq s
  have iW (d : C) : weight μ w d = ∫⁻ x, ENNReal.ofReal (W x) ∂ρ d := by
    rw [eW, booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate]
  have iV (d : C) : weight μ v d = ∫⁻ x, ENNReal.ofReal (V x) ∂ρ d := by
    rw [eV, booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate]
  let m := min t (1 - t)
  have hm : 0 < m := lt_min ht₀ (sub_pos.mpr ht₁)
  have hsingle {S T : Set (Fin 3 → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
      (hcond : β.value S hS ∈ H) (k : ℝ) (hmk : m ≤ k)
      (hprob : constS k ≤ PrH (β.value T hT))
      (hcompare : ∀ x ∈ S, x ∈ T → |G x| ≤ |F x|) :
      ENNReal.ofReal m * weight μ w (c ⊓ β.value S hS) ≤ weight μ v (c ⊓ β.value S hS) := by
    let d := c ⊓ β.value S hS
    have hs : ∀ᵐ x ∂ρ d, x ∈ S :=
      ae_mem_coordinateEventDistribution β μ hS inf_le_right
    calc
      _ ≤ ENNReal.ofReal k * weight μ w d := by gcongr
      _ ≤ weight μ w (d ⊓ β.value T hT) :=
        booleanWeightedEventMass_of_conditionalProbability_ge μ hμ H hH w hWcond _ d
          (H.inf_mem hc hcond) k (hm.le.trans hmk) hprob
      _ ≤ _ := by
        rw [iW, iV]
        have hr : (ρ d).restrict T = ρ (d ⊓ β.value T hT) :=
          coordinateEventDistribution_restrict μ β d hT
        rw [← hr, ← lintegral_indicator hT]
        apply lintegral_mono_ae
        filter_upwards [hs, hPpos d] with x hxS hxP
        by_cases hxT : x ∈ T
        · rw [indicator_of_mem hxT]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (abs_nonneg _) (hcompare x hxS hxT) hxP.le)
        · rw [indicator_of_notMem hxT]
          exact bot_le
  let SPos := G ⁻¹' Ioi 0
  let SNeg := G ⁻¹' Iio 0
  have hSPos : MeasurableSet SPos := hG measurableSet_Ioi
  have hSNeg : MeasurableSet SNeg := hG measurableSet_Iio
  have hcondPos : β.value SPos hSPos ∈ H :=
    conditioning_coordinateValue_mem μ hμ H hH β G hG (eG.symm ▸ hY) measurableSet_Ioi
  have hcondNeg : β.value SNeg hSNeg ∈ H :=
    conditioning_coordinateValue_mem μ hμ H hH β G hG (eG.symm ▸ hY) measurableSet_Iio
  let TPos := {x | G x ≤ F x}
  let TNeg := {x | F x ≤ G x}
  have hTPos : MeasurableSet TPos := measurableSet_le hG hF
  have hTNeg : MeasurableSet TNeg := measurableSet_le hF hG
  have eTPos : β.value TPos hTPos = booleanScalarLEEvent Y Z := by
    rw [← eG, ← eF]
    exact (booleanScalarLEEvent_coordinate β G F hG hF).symm
  have eTNeg : β.value TNeg hTNeg = booleanScalarLEEvent Z Y := by
    rw [← eG, ← eF]
    exact (booleanScalarLEEvent_coordinate β F G hF hG).symm
  have hprobPos : constS (1 - t) ≤ PrH (β.value TPos hTPos) := by
    rw [eTPos]
    exact booleanConditionalLowerQuantile_upperTail_ge μ hμ H hH Z t ht₀ ht₁
  have hprobNeg : constS t ≤ PrH (β.value TNeg hTNeg) := by
    rw [eTNeg]
    exact (booleanConditionalLowerQuantile_tails μ hμ H hH Z t ht₀ ht₁).1
  let cPos := c ⊓ β.value SPos hSPos
  let cNeg := c ⊓ β.value SNeg hSNeg
  have hPos : ENNReal.ofReal m * weight μ w cPos ≤ weight μ v cPos :=
    hsingle hSPos hTPos hcondPos (1 - t) (min_le_right _ _) hprobPos (by
      intro x hx hy
      change 0 < G x at hx
      change G x ≤ F x at hy
      simpa only [abs_of_pos hx, abs_of_pos (hx.trans_le hy)] using hy)
  have hNeg : ENNReal.ofReal m * weight μ w cNeg ≤ weight μ v cNeg :=
    hsingle hSNeg hTNeg hcondNeg t (min_le_left _ _) hprobNeg (by
      intro x hx hy
      change G x < 0 at hx
      change F x ≤ G x at hy
      simpa only [abs_of_neg hx, abs_of_neg (hy.trans_lt hx)] using neg_le_neg hy)
  have hρPos : (ρ c).restrict SPos = ρ cPos := coordinateEventDistribution_restrict μ β c hSPos
  have hρNeg : (ρ c).restrict SNeg = ρ cNeg := coordinateEventDistribution_restrict μ β c hSNeg
  have hdis : Disjoint SPos SNeg :=
    Set.disjoint_left.mpr fun _ hx hy => (show 0 < G _ from hx).not_gt hy
  have hsplit : weight μ w c = weight μ w cPos + weight μ w cNeg := by
    rw [iW, iW, iW, ← hρPos, ← hρNeg, ← lintegral_union hSNeg hdis, ← lintegral_indicator (hSPos.union hSNeg)]
    apply lintegral_congr_ae
    filter_upwards [hPpos c] with x hx
    by_cases hs : x ∈ SPos ∪ SNeg
    · rw [indicator_of_mem hs]
    · have hzero : G x = 0 := by
        have hnPos : ¬ 0 < G x := fun hh => hs (Or.inl hh)
        have hnNeg : ¬ G x < 0 := fun hh => hs (Or.inr hh)
        exact le_antisymm (le_of_not_gt hnPos) (le_of_not_gt hnNeg)
      rw [indicator_of_notMem hs]
      simp [W, hzero, Real.zero_rpow hx.ne']
  have hsum : weight μ v cPos + weight μ v cNeg ≤ weight μ v c := by
    rw [iV, iV, iV, ← hρPos, ← hρNeg, ← lintegral_union hSNeg hdis]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hmain : ENNReal.ofReal m * weight μ w c ≤ weight μ v c := by
    rw [hsplit, mul_add]
    exact (add_le_add hPos hNeg).trans hsum
  change weight μ w c ≤ ENNReal.ofReal (m⁻¹) * weight μ v c
  rw [ENNReal.ofReal_inv_of_pos hm]
  have hinv : (ENNReal.ofReal m)⁻¹ * (ENNReal.ofReal m * weight μ w c) ≤
      (ENNReal.ofReal m)⁻¹ * weight μ v c := by gcongr
  rwa [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hm) ENNReal.ofReal_ne_top] at hinv

end
end NakanoLattices
