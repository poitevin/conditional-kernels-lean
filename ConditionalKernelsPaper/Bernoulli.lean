import NakanoLattices.Conditioning.ConditionalIndicatorLaw
import NakanoLattices.Conditioning.ConditionalDistribution
import NakanoLattices.Conditioning.ConditionalEventProbability

namespace NakanoLattices

open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
variable {C : Type*} [CompleteBooleanAlgebra C]
local notation "joins" => fun a : ℕ → C => ⨆ n, a n
local notation "lub" => fun _ => isLUB_iSup
local notation "χ" => booleanScalarIndicator joins lub
local notation "sm" => booleanScalarSmul joins lub
local notation "addS" => booleanScalarAdd joins lub

private theorem indicator_test (a : C) (F : (Fin 1 → ℝ) → ℝ) (hF : Measurable F) :
    (coordinateScalar (intrinsicJointBorel joins lub (fun _ : Fin 1 => χ a)) lub F hF).toRational =
      addS (sm (F 0) (χ aᶜ)) (sm (F 1) (χ a)) := by
  let β := booleanScalarEvaluation joins lub (χ a)
  let E := Ioi (0 : ℝ)
  have he : β.value E measurableSet_Ioi = a := by
    simpa [booleanScalarIndicator_cut, β, E] using booleanScalarEvaluation_cut joins lub (χ a) 0
  have hc : β.value Eᶜ measurableSet_Ioi.compl = aᶜ :=
    (β.map_compl _ _).trans (congrArg (fun b : C => bᶜ) he)
  let f := E.indicator (fun _ => (1 : ℝ))
  let g := Eᶜ.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi.compl
  have h₁ : χ a = (coordinateScalar β lub f hf).toRational :=
    he ▸ booleanScalarIndicator_coordinate β E measurableSet_Ioi
  have h₀ : χ aᶜ = (coordinateScalar β lub g hg).toRational :=
    hc ▸ booleanScalarIndicator_coordinate β Eᶜ measurableSet_Ioi.compl
  rw [h₀, h₁, intrinsicJointBorel_of_coordinate, booleanScalarSmul_coordinate,
    booleanScalarSmul_coordinate, booleanScalarAdd_coordinate]
  have hfun : (fun x => F (fun _ => f x)) = (fun z => F 0 * g z + F 1 * f z) := by
    funext z
    by_cases hz : z ∈ E
    · simp [f, g, hz, Pi.one_def]
    · simp [f, g, hz, Pi.zero_def]
  apply IntrinsicRationalScalar.ext
  intro r
  change β.value ((fun x => F (fun _ => f x)) ⁻¹' Ioi (r : ℝ)) ((hF.comp (measurable_pi_iff.mpr (fun _ => hf))) measurableSet_Ioi) =
    β.value ((fun z => F 0 * g z + F 1 * f z) ⁻¹' Ioi (r : ℝ)) (((hg.const_mul _).add (hf.const_mul _)) measurableSet_Ioi)
  congr 1; rw [hfun]

/-- Examples 1.2 and 9.10. The two indicator probabilities determine
the conditional expectation of every bounded Borel test. -/
theorem paper_indicator_law (μ : BooleanSigmaMeasureData C joins) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H) (a : C)
    (F : (Fin 1 → ℝ) → ℝ) (hF : Measurable F) (M : ℝ≥0) (hM : ∀ x, |F x| ≤ (M : ℝ)) :
    booleanConditionalLaw (fun _ : Fin 1 => χ a) μ hμ H hH F hF M hM =
      addS (sm (F 0) (booleanEventProbability μ hμ H hH aᶜ))
        (sm (F 1) (booleanEventProbability μ hμ H hH a)) := by
  let h₀ := booleanScalarBoundedBy_smul μ (F 0) (booleanScalarIndicator_bounded aᶜ)
  let h₁ := booleanScalarBoundedBy_smul μ (F 1) (booleanScalarIndicator_bounded a)
  have he := booleanConditionalExpectation_add μ hμ H hH _ _ _ _ h₀ h₁
  rw [booleanConditionalExpectation_smul, booleanConditionalExpectation_smul] at he <;> try exact booleanScalarIndicator_bounded _
  refine Eq.trans ?_ he
  have htest := indicator_test a F hF
  have hleft := booleanConditionalExpectation_spec μ hμ H hH _ M
    (coordinate_boundedBy_of_pointwise (intrinsicJointBorel joins lub (fun _ : Fin 1 => χ a)) F hF M hM)
  have hright := booleanConditionalExpectation_spec μ hμ H hH _ _ (booleanScalarBoundedBy_add μ h₀ h₁)
  exact booleanConditionalExpectation_unique μ hμ hleft.1 hright.1 hleft.2
    (show IsBooleanConditionalExpectation μ H _ _ from htest.symm ▸ hright.2)

end
end NakanoLattices
