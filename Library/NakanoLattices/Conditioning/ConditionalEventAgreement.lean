import NakanoLattices.Conditioning.ConditionalIndependence
import NakanoLattices.MeasureAlgebras.BooleanMonotoneClass

/-! Agreement of two expectations on events and on bounded scalars. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "addS" => booleanScalarAdd joinSeq joinLUB
local notation "subS" => booleanScalarSub joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "eventI" => booleanSignedEventIntegral

private theorem scalarAdd_left_cancel {a b c : Scalar} (h : addS a b = addS a c) : b = c := by
  have he (a b : Scalar) : subS (addS a b) a = b := by
    let z : Fin 2 → Scalar := ![a, b]
    let β := intrinsicJointBorel joinSeq joinLUB z
    let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
    let B : (Fin 2 → ℝ) → ℝ := Function.eval 1
    have hA : Measurable A := measurable_pi_apply 0
    have hB : Measurable B := measurable_pi_apply 1
    have ea : (coordinateScalar β joinLUB A hA).toRational = a := jointCoordinate_eq z 0
    have eb : (coordinateScalar β joinLUB B hB).toRational = b := jointCoordinate_eq z 1
    rw [← ea, ← eb, booleanScalarAdd_coordinate, booleanScalarSub_coordinate]
    simp only [add_sub_cancel_left]
  simpa only [he] using congrArg (fun x => subS x a) h

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "CEH" => booleanConditionalExpectation μ hμ H hH

/-- A conditioning event can be taken outside the probability of an
intersection. -/
theorem booleanEventProbability_inf_of_mem (a b : C) (ha : a ∈ H) :
    PrH (a ⊓ b) = mul (χ a) (PrH b) := by
  have hprod := booleanEventProbability_spec μ hμ H hH (a ⊓ b)
  have hb := booleanEventProbability_spec μ hμ H hH b
  refine booleanConditionalExpectation_unique μ hμ hprod.1
    (booleanScalarBoundedBy_mul μ (booleanScalarIndicator_bounded a) hb.1) hprod.2 ⟨?_, ?_⟩
  · intro r
    rw [booleanScalarMul, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i s
    fin_cases i
    · exact booleanScalarIndicator_measurable ha s
    · exact hb.2.1 s
  · intro c hc
    rw [booleanSignedEventIntegral_indicator_mul μ hμ a c _ 1 hb.1,
      booleanEventProbability_eventIntegral μ hμ H hH b _ (H.inf_mem hc ha)]
    rw [← hprod.2.2 c hc, booleanEventProbability_eventIntegral μ hμ H hH (a ⊓ b) c hc,
      inf_assoc]

theorem booleanEventProbability_sup_of_disjoint (a b : C) (hab : Disjoint a b) :
    PrH (a ⊔ b) = addS (PrH a) (PrH b) := by
  have hsup := booleanEventProbability_spec μ hμ H hH (a ⊔ b)
  have ha := booleanEventProbability_spec μ hμ H hH a
  have hb := booleanEventProbability_spec μ hμ H hH b
  refine booleanConditionalExpectation_unique μ hμ hsup.1
    (booleanScalarBoundedBy_add μ ha.1 hb.1) hsup.2 ⟨?_, ?_⟩
  · intro r
    rw [booleanScalarAdd, intrinsicJointBorelApply_cut]
    apply conditioning_jointBorelValue_mem μ hμ H hH
    intro i s
    fin_cases i
    · exact ha.2.1 s
    · exact hb.2.1 s
  · intro c hc
    rw [booleanSignedEventIntegral_add μ hμ ha.1 hb.1,
      booleanEventProbability_eventIntegral μ hμ H hH a c hc,
      booleanEventProbability_eventIntegral μ hμ H hH b c hc, ← hsup.2.2 c hc,
      booleanEventProbability_eventIntegral μ hμ H hH (a ⊔ b) c hc, inf_sup_left,
      booleanMeasureMass_sup_of_disjoint joinSeq joinLUB μ (hab.mono inf_le_right inf_le_right),
      ENNReal.toReal_add (booleanMass_ne_top μ hμ _) (booleanMass_ne_top μ hμ _)]

variable (K : BooleanSubalgebra C)
  (hK : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) K)

local notation "PrK" => booleanEventProbability μ hμ K hK
local notation "CEK" => booleanConditionalExpectation μ hμ K hK

/-- The events on which two conditional probabilities agree form a
monotone class in the original algebra. -/
theorem booleanEventProbability_agreement_monotoneClass :
    IsBooleanMonotoneClass {a | PrK a = PrH a} := by
  constructor
  · change PrK ⊤ = PrH ⊤
    simp only [booleanEventProbability_top]
  · intro a b ha hb hba
    change PrK a = PrH a at ha
    change PrK b = PrH b at hb
    have hd : Disjoint b (a \ b) := disjoint_sdiff_self_right
    have he : b ⊔ (a \ b) = a := sup_sdiff_cancel_right hba
    have hk := booleanEventProbability_sup_of_disjoint μ hμ K hK b (a \ b) hd
    have hh := booleanEventProbability_sup_of_disjoint μ hμ H hH b (a \ b) hd
    rw [he] at hh
    rw [he, ha, hb, hh] at hk
    exact scalarAdd_left_cancel hk.symm
  · intro f hf he
    have hk := booleanEventProbability_isLUB μ hμ K hK f hf
    have hh := booleanEventProbability_isLUB μ hμ H hH f hf
    rw [show (fun n => PrK (f n)) = (fun n => PrH (f n)) from funext he] at hk
    exact hk.unique hh

/-- If two expectations agree on all the indicators of a closed subalgebra,
they agree on every bounded scalar measurable over it. -/
theorem booleanConditionalExpectation_eq_of_eventAgreement
    (hHK : H ≤ K) (S : BooleanSubalgebra C)
    (hS : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) S)
    (he : ∀ a ∈ S, PrK a = PrH a) (F : Scalar) (M : ℝ≥0)
    (hF : BooleanScalarBoundedBy M F) (hFS : ∀ q, F.cut q ∈ S) :
    CEK F M hF = CEH F M hF := by
  let U := CEH F M hF
  have hk := booleanConditionalExpectation_spec μ hμ K hK F M hF
  have hu := booleanConditionalExpectation_spec μ hμ H hH F M hF
  refine booleanConditionalExpectation_unique μ hμ hk.1 hu.1 hk.2 ⟨fun q => hHK (hu.2.1 q), ?_⟩
  intro c hc
  have hpc := booleanEventProbability_spec μ hμ H hH c
  have htest (a : C) (ha : a ∈ S) : eventI μ (PrH c) a = eventI μ (χ c) a := by
    have hpa := booleanEventProbability_spec μ hμ H hH a
    calc
      _ = eventI μ (mul (χ a) (PrH c)) ⊤ := by
        rw [booleanSignedEventIntegral_indicator_mul μ hμ a ⊤ _ 1 hpc.1, top_inf_eq]
      _ = eventI μ (mul (PrH c) (PrH a)) ⊤ := by
        rw [booleanScalarMul_comm (χ a) (PrH c)]
        exact (booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH c) (χ a) (PrH a)
          1 1 hpc.1 (booleanScalarIndicator_bounded a) hpa.1 hpc.2.1 hpa.2 ⊤ H.top_mem).symm
      _ = eventI μ (mul (PrH a) (χ c)) ⊤ := by
        rw [booleanScalarMul_comm (PrH c) (PrH a)]
        exact booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH a) (χ c) (PrH c)
          1 1 hpa.1 (booleanScalarIndicator_bounded c) hpc.1 hpa.2.1 hpc.2 ⊤ H.top_mem
      _ = eventI μ (PrH a) c := by
        rw [booleanScalarMul_comm (PrH a) (χ c),
          booleanSignedEventIntegral_indicator_mul μ hμ c ⊤ _ 1 hpa.1, top_inf_eq]
      _ = eventI μ (χ a) c := by
        rw [← he a ha]
        exact (booleanEventProbability_spec μ hμ K hK a).2.2 c hc
      _ = _ := by
        have h₁ := booleanSignedEventIntegral_indicator_mul μ hμ c ⊤ (χ a) 1
          (booleanScalarIndicator_bounded a)
        have h₂ := booleanSignedEventIntegral_indicator_mul μ hμ a ⊤ (χ c) 1
          (booleanScalarIndicator_bounded c)
        rw [top_inf_eq] at h₁ h₂
        rw [← h₁, ← h₂, booleanScalarMul_comm]
  have hfTest : eventI μ (mul F (PrH c)) ⊤ = eventI μ (mul F (χ c)) ⊤ := by
    apply booleanSignedEventIntegral_mul_of_scalarTests μ hμ F (χ c) (PrH c) M 1
      hF (booleanScalarIndicator_bounded c) hpc.1 ⊤
    intro A hA
    have ha : (unary F).value A hA ∈ S :=
      conditioning_jointBorelValue_mem μ hμ S hS (fun _ : Fin 1 => F)
        (fun _ => hFS) (measurable_pi_apply (0 : Fin 1) hA)
    rw [top_inf_eq]
    exact htest _ ha
  calc
    eventI μ U c = eventI μ (mul U (χ c)) ⊤ := by
      rw [booleanScalarMul_comm U (χ c), booleanSignedEventIntegral_indicator_mul μ hμ c ⊤ _ M hu.1, top_inf_eq]
    _ = eventI μ (mul (PrH c) U) ⊤ := by
      rw [booleanScalarMul_comm (PrH c) U]
      exact (booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH U (χ c) (PrH c)
        M 1 hu.1 (booleanScalarIndicator_bounded c) hpc.1 hu.2.1 hpc.2 ⊤ H.top_mem).symm
    _ = eventI μ (mul F (PrH c)) ⊤ := by
      rw [booleanScalarMul_comm F (PrH c)]
      exact booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH c) F U
        1 M hpc.1 hF hu.1 hpc.2.1 hu.2 ⊤ H.top_mem
    _ = eventI μ (mul F (χ c)) ⊤ := hfTest
    _ = eventI μ F c := by
      rw [booleanScalarMul_comm F (χ c), booleanSignedEventIntegral_indicator_mul μ hμ c ⊤ _ M hF, top_inf_eq]

end
end NakanoLattices
