import NakanoLattices.Conditioning.ConditionalQuantileEquivariance
import NakanoLattices.ConditionalLaws.SupportLawRestriction

/-! Restricting a conditional quantile to a conditioning event. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" D => IntrinsicRationalScalar D ⊥ ⊤
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso

local instance quantileRestrictionIdeal {D : Type*} [CompleteBooleanAlgebra D] (d : D) :
    CompleteBooleanAlgebra (Iic d) := principalIdealCompleteBooleanAlgebra d

variable (μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H) (d : C) (hd : d ∈ H)

local notation "ν" => booleanRestrictMeasure d μ
local notation "hν" => booleanRestrictMeasure_finite d μ hμ
local notation "H₀" => conditioningOnEvent d H hd
local notation "hH₀" => conditioningOnEvent_countablyClosed d H hH hd
private def restrictedEvent (d b : C) : Iic d := ⟨d ⊓ b, inf_le_left⟩

/-- Restricting a conditional probability keeps the defining tests on
the original events below the conditioning event. -/
theorem booleanEventProbability_restrict (b : C) :
    booleanScalarRestrict d (booleanEventProbability μ hμ H hH b) =
      booleanEventProbability ν hν H₀ hH₀ (restrictedEvent d b) := by
  have hi : booleanScalarRestrict d (booleanScalarIndicator joins joinLUB b) =
      booleanScalarIndicator joins joinLUB (restrictedEvent d b) := by
    apply IntrinsicRationalScalar.ext
    intro q
    apply Subtype.ext
    rw [booleanScalarRestrict_cut, booleanScalarIndicator_cut, booleanScalarIndicator_cut]
    split_ifs <;> simp [restrictedEvent]
  unfold booleanEventProbability
  rw [booleanConditionalExpectation_restrict d μ hμ H hH hd]
  exact conditionalExpectation_eq_of_input_eq ν hν H₀ hH₀ hi _ _

/-- The lower quantile restricts to the quantile for the restricted measure
and the original conditioning events below `d`. -/
theorem booleanConditionalLowerQuantile_restrict (z : Scalar C)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanScalarRestrict d (booleanConditionalLowerQuantile μ hμ H hH z t ht₀ ht₁) =
      booleanConditionalLowerQuantile ν hν H₀ hH₀ (booleanScalarRestrict d z) t ht₀ ht₁ := by
  apply IntrinsicRationalScalar.ext
  intro q
  have he : restrictedEvent d (z.cut q) = (booleanScalarRestrict d z).cut q := rfl
  have hcompl : restrictedEvent d (z.cut q)ᶜ = (restrictedEvent d (z.cut q))ᶜ := by
    apply Subtype.ext
    change d ⊓ (z.cut q)ᶜ = d ⊓ (d ⊓ z.cut q)ᶜ
    rw [compl_inf, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
  have hPr := booleanEventProbability_restrict μ hμ H hH d hd (z.cut q)ᶜ
  rw [hcompl, he] at hPr
  apply Subtype.ext
  rw [booleanScalarRestrict_cut, booleanConditionalLowerQuantile_cut, booleanConditionalLowerQuantile_cut,
    booleanConditionalCDF_eq_closedCut, booleanConditionalCDF_eq_closedCut, ← hPr,
    booleanStrictLowerCut_value, booleanStrictLowerCut_value,
    booleanScalarEvaluation_restrict_value]

namespace BooleanNakanoSpace

variable {μ₀ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ₀ p) {d₀ : C}

local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "νₐ" => conditionalScaleSupportMeasure a
local notation "hνₐ" => conditionalScaleSupportMeasure_finite a

/-- Restrict a quantile computed on an anchor support directly to the
original relative algebra of the smaller event. -/
theorem anchorConditionalLowerQuantile_restrict (hde : d₀ ≤ e) (J : BooleanSubalgebra (Iic e))
    (hJ : IsCountableSupClosed joins J) (hc : (⟨d₀, hde⟩ : Iic e) ∈ J)
    (z : Scalar (Iic e)) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    liftScalar (nestedRelativeOrderIso hde) (booleanScalarRestrict (⟨d₀, hde⟩ : Iic e)
      (booleanConditionalLowerQuantile νₐ hνₐ J hJ z t ht₀ ht₁)) =
    booleanConditionalLowerQuantile (anchorWeightOn a hde) (anchorWeightOn_finite a hde)
      (restrictBooleanSubalgebra hde J) (restrictBooleanSubalgebra_countablyClosed hde J hJ)
      (liftScalar (nestedRelativeOrderIso hde) (booleanScalarRestrict (⟨d₀, hde⟩ : Iic e) z))
      t ht₀ ht₁ := by
  let c : Iic e := ⟨d₀, hde⟩
  let j := nestedRelativeOrderIso hde
  have hj (x : Iic c) : (anchorWeightOn a hde).mass (j x) = (booleanRestrictMeasure c νₐ).mass x := rfl
  have h := booleanConditionalLowerQuantile_transport (booleanRestrictMeasure c νₐ)
    (booleanRestrictMeasure_finite c νₐ hνₐ) (conditioningOnEvent c J hc)
    (conditioningOnEvent_countablyClosed c J hJ hc) (anchorWeightOn a hde)
    (anchorWeightOn_finite a hde) j hj (booleanScalarRestrict c z) t ht₀ ht₁
  rw [booleanConditionalLowerQuantile_restrict νₐ hνₐ J hJ c hc]
  simpa only [j, c, nestedRelativeOrderIso_conditioningOnEvent hde J hc] using h

end BooleanNakanoSpace
end
end NakanoLattices
