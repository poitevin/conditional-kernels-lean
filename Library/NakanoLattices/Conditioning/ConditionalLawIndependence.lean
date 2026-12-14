import NakanoLattices.Conditioning.ConditionalAdjoinTuple

/-! Conditional-law preservation and independence of the original
adjoined algebra from the larger conditioning algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H K : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)
  (hK : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) K)

local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "PrK" => booleanEventProbability μ hμ K hK
local notation "CEH" => booleanConditionalExpectation μ hμ H hH
local notation "CEK" => booleanConditionalExpectation μ hμ K hK
local notation "boundMul" => booleanScalarBoundedBy_mul μ

private theorem expectation_congr_bounded {A : BooleanSubalgebra C}
    (hA : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) A)
    {f g : Scalar} (e : f = g) {M N : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy N g) :
    booleanConditionalExpectation μ hμ A hA f M hf = booleanConditionalExpectation μ hμ A hA g N hg := by
  subst g
  have hf' := booleanConditionalExpectation_spec μ hμ A hA f M hf
  have hg' := booleanConditionalExpectation_spec μ hμ A hA f N hg
  exact booleanConditionalExpectation_unique μ hμ hf'.1 hg'.1 hf'.2 hg'.2

/-- When the right-hand algebra contains the base, independence is
equivalent to agreement of the two conditional probabilities on the left
events. The bounded-scalar formulation follows by the tower and pullout. -/
theorem booleanConditionalIndependence_iff_eventAgreement (hHK : H ≤ K)
    (S : BooleanSubalgebra C) (hS : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) S) :
    BooleanConditionalIndependence μ hμ H hH S K ↔ ∀ a ∈ S, PrK a = PrH a := by
  refine ⟨?_, ?_⟩
  · intro h
    have hEvents := (booleanConditionalIndependence_iff_events μ hμ H hH S K hS hK).mp h
    intro a ha
    have haK := booleanEventProbability_spec μ hμ K hK a
    have haH := booleanEventProbability_spec μ hμ H hH a
    refine booleanConditionalExpectation_unique μ hμ haK.1 haH.1 haK.2
      ⟨fun r => hHK (haH.2.1 r), ?_⟩
    intro c hc
    have hcH := booleanEventProbability_spec μ hμ H hH c
    calc
      eventI μ (PrH a) c = eventI μ (mul (PrH a) (χ c)) ⊤ := by
        rw [booleanScalarMul_comm (PrH a) (χ c),
          booleanSignedEventIntegral_indicator_mul μ hμ c ⊤ _ 1 haH.1, top_inf_eq]
      _ = eventI μ (mul (PrH a) (PrH c)) ⊤ :=
        (booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH a) (χ c) (PrH c)
          1 1 haH.1 (booleanScalarIndicator_bounded c) hcH.1 haH.2.1 hcH.2 ⊤ H.top_mem).symm
      _ = eventI μ (PrH (a ⊓ c)) ⊤ := congrArg (fun f => eventI μ f ⊤) (hEvents a ha c hc).symm
      _ = (μ.mass (c ⊓ a)).toReal := by
        rw [booleanEventProbability_eventIntegral μ hμ H hH _ ⊤ H.top_mem, top_inf_eq, inf_comm a c]
      _ = eventI μ (χ a) c := by
        rw [← haK.2.2 c hc, booleanEventProbability_eventIntegral μ hμ K hK a c hc]
  · intro h F G M N hF hG hFS hGK
    let U := CEH F M hF
    let V := CEH G N hG
    have hu := booleanConditionalExpectation_spec μ hμ H hH F M hF
    have hp := booleanConditionalExpectation_spec μ hμ K hK (mul F G) (M * N) (boundMul hF hG)
    have hprod : CEK (mul F G) (M * N) (boundMul hF hG) = mul U G := by
      calc
        _ = CEK (mul G F) (N * M) (boundMul hG hF) :=
          expectation_congr_bounded μ hμ hK (booleanScalarMul_comm F G) _ _
        _ = mul G (CEK F M hF) :=
          booleanConditionalExpectation_pullout μ hμ K hK G F N M hG hF hGK
        _ = mul G U := congrArg (mul G)
          (booleanConditionalExpectation_eq_of_eventAgreement μ hμ H hH K hK hHK S hS h F M hF hFS)
        _ = _ := booleanScalarMul_comm G U
    calc
      CEH (mul F G) (M * N) (boundMul hF hG) =
          CEH (CEK (mul F G) (M * N) (boundMul hF hG)) (M * N) hp.1 :=
        (booleanConditionalExpectation_tower μ hμ K hK H hH hHK _ _ _).symm
      _ = CEH (mul U G) (M * N) (boundMul hu.1 hG) :=
        expectation_congr_bounded μ hμ hH hprod _ _
      _ = mul U V := booleanConditionalExpectation_pullout μ hμ H hH U G M N hu.1 hG hu.2.1

/-- Proposition 6.15 on the original Boolean algebra. -/
theorem booleanConditionalLawAgreement_iff_independence {ι : Type*} [Countable ι]
    (Z : ι → Scalar) (hHK : H ≤ K) :
    BooleanConditionalLawAgreement Z μ hμ H K hH hK ↔
      BooleanConditionalIndependence μ hμ H hH (booleanAdjoinTuple Z H) K := by
  let S := booleanAdjoinTuple Z H
  have hS := booleanAdjoinTuple_countableSupClosed Z H
  have hAdjoin := booleanConditionalLawAgreement_iff_adjoinTuple Z μ hμ H K hH hK hHK
  rw [booleanConditionalIndependence_iff_eventAgreement μ hμ H K hH hK hHK S hS]
  exact ⟨fun h a ha => hAdjoin.mp h (χ a) 1 (booleanScalarIndicator_bounded a)
      (booleanScalarIndicator_measurable ha),
    fun he => hAdjoin.mpr (booleanConditionalExpectation_eq_of_eventAgreement μ hμ H hH K hK hHK S hS he)⟩

include hK in
/-- Independence extends from a directed union of closed subalgebras to
the Boolean sigma algebra generated by that union. -/
theorem booleanConditionalIndependence_sigmaClosure_of_directed {I : Type*}
    (hHK : H ≤ K) (S : I → BooleanSubalgebra C) (hdir : Directed (· ≤ ·) S)
    (hS : ∀ i, IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) (S i))
    (h : ∀ i, BooleanConditionalIndependence μ hμ H hH (S i) K) :
    BooleanConditionalIndependence μ hμ H hH
      (booleanSigmaClosure {c | ∃ i, c ∈ S i}) K := by
  apply (booleanConditionalIndependence_iff_eventAgreement μ hμ H K hH hK hHK _
    (booleanSigmaClosure_countableSupClosed _)).mpr
  apply booleanSigmaClosure_subset_of_monotoneClass
  · rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, (S k).inf_mem (hik hi) (hjk hj)⟩
  · exact booleanEventProbability_agreement_monotoneClass μ hμ H hH K hK
  · rintro a ⟨i, hi⟩
    exact (booleanConditionalIndependence_iff_eventAgreement μ hμ H K hH hK hHK (S i) (hS i)).mp (h i) a hi

end
end NakanoLattices
