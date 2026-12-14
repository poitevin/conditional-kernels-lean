import NakanoLattices.Conditioning.RelativeProductMoments

/-! Conditional laws of the left copy given the right copy of a larger algebra. -/

namespace NakanoLattices.RelativeGridCompletion

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]
  (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "P" => RelativeGridCompletion μ hμ H hH
local notation "ν" => sigmaMeasure μ hμ H hH
local notation "hν" => target_finite μ hμ H hH
local notation "R" => right μ hμ H hH
local notation "L" => left μ hμ H hH
local notation "liftL" => leftScalar μ hμ H hH
local notation "liftR" => rightScalar μ hμ H hH
local notation "hL" => left_leftOrdContinuous μ hμ H hH
local notation "hR" => right_leftOrdContinuous μ hμ H hH
local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

/-- The right copy of a countably join-closed subalgebra is closed under the
countable joins of the product algebra. -/
theorem right_image_countableSupClosed (K : BooleanSubalgebra C)
    (hK : IsCountableSupClosed joinSeq K) : IsCountableSupClosed joinSeq (K.map R) := by
  intro f hf
  have h (n : ℕ) : ∃ a ∈ K, R a = f n := hf n
  choose a ha he using h
  refine ⟨⨆ n, a n, hK a ha, ?_⟩
  change R (⨆ n, a n) = ⨆ n, f n
  rw [right_iSup]
  exact iSup_congr he

/-- The integral tests on the right copy of any larger conditioning
algebra determine the conditional expectation of the left copy. -/
theorem conditionalExpectation_right_image (K : BooleanSubalgebra C)
    (hK : IsCountableSupClosed joinSeq K) (hHK : H ≤ K) (F : Scalar)
    (M : ℝ≥0) (hf : BooleanScalarBoundedBy M F) :
    booleanConditionalExpectation ν hν (K.map R) (right_image_countableSupClosed μ hμ H hH K hK)
      (liftL F) M (scalarMap_bounded L hL hf) =
      liftR (booleanConditionalExpectation μ hμ H hH F M hf) := by
  let U := booleanConditionalExpectation μ hμ H hH F M hf
  have hu := booleanConditionalExpectation_spec μ hμ H hH F M hf
  have h := booleanConditionalExpectation_spec ν hν (K.map R)
    (right_image_countableSupClosed μ hμ H hH K hK) (liftL F) M (scalarMap_bounded L hL hf)
  refine booleanConditionalExpectation_unique ν hν h.1
    (scalarMap_bounded R hR hu.1) h.2 ⟨?_, ?_⟩
  · intro q
    exact ⟨U.cut q, hHK (hu.2.1 q), rfl⟩
  · rintro _ ⟨c, _, rfl⟩
    change booleanSignedEventIntegral ν (liftR U) (R c) =
      booleanSignedEventIntegral ν (liftL F) (R c)
    rw [right_eventIntegral, leftScalar_right_eventIntegral μ hμ H hH F M hf]

/-- Proposition 6.18 for every bounded Borel test of a countable tuple. -/
theorem conditionalLaw_right_image (K : BooleanSubalgebra C)
    (hK : IsCountableSupClosed joinSeq K) (hHK : H ≤ K)
    {ι : Type*} [Countable ι] (z : ι → Scalar) (B : (ι → ℝ) → ℝ) (hB : Measurable B)
    (M : ℝ≥0) (hM : ∀ x, |B x| ≤ (M : ℝ)) :
    booleanConditionalLaw (fun i => liftL (z i)) ν hν (K.map R)
      (right_image_countableSupClosed μ hμ H hH K hK) B hB M hM =
      liftR (booleanConditionalLaw z μ hμ H hH B hB M hM) := by
  let F := (coordinateScalar (intrinsicJointBorel joinSeq joinLUB z) joinLUB B hB).toRational
  have hF : BooleanScalarBoundedBy M F :=
    coordinate_boundedBy_of_pointwise (intrinsicJointBorel joinSeq joinLUB z) B hB M hM
  have he : (coordinateScalar (intrinsicJointBorel joinSeq joinLUB (fun i => liftL (z i)))
      joinLUB B hB).toRational = liftL F :=
    (intrinsicScalarMap_jointBorelApply joinSeq joinSeq joinLUB joinLUB L hL z B hB).symm
  unfold booleanConditionalLaw
  refine (conditionalExpectation_eq_of_input_eq ν hν (K.map R)
    (right_image_countableSupClosed μ hμ H hH K hK) he _ (scalarMap_bounded L hL hF)).trans ?_
  exact conditionalExpectation_right_image μ hμ H hH K hK hHK F M hF

end
end NakanoLattices.RelativeGridCompletion
