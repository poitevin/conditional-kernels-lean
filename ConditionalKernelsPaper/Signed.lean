import NakanoLattices.Conditioning.ConditionalDistributionArguments

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

variable {ι κ : Type*} [Countable ι] [Countable κ]

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)
  (w : ι → IntrinsicRationalScalar C ⊥ ⊤) (z z' : κ → IntrinsicRationalScalar C ⊥ ⊤)

local notation "evalPair[" z₀ "," L "," hL "]" =>
  IntrinsicRealScalar.toRational (coordinateScalar (intrinsicPairedBorel w z₀) joinLUB L hL)
local notation "Val" => (ι → ℝ) × (κ → ℝ)

/-- Lemma 3.5, integrable signed tests. Integrability on just one of
the two joint laws suffices, since they agree on the event. -/
theorem paper_signedEventIntegral
    (hw : ∀ i q, (w i).cut q ∈ H) (hz : SameBooleanConditionalLaw z μ hμ H hH z')
    (L : Val → ℝ) (hL : Measurable L) (a : C) (ha : a ∈ H)
    (hi : Integrable L (coordinateEventDistribution (intrinsicPairedBorel w z) μ a)) :
    booleanSignedEventIntegral μ evalPair[z, L, hL] a =
      booleanSignedEventIntegral μ evalPair[z', L, hL] a := by
  have he := pairedEventDistribution_eq_of_sameConditionalLaw μ hμ H hH w z z' hw hz a ha
  have hi' : Integrable L (coordinateEventDistribution (intrinsicPairedBorel w z') μ a) := he ▸ hi
  rw [booleanSignedEventIntegral_coordinate _ μ a L hL hi,
    booleanSignedEventIntegral_coordinate _ μ a L hL hi', he]

end
end NakanoLattices
