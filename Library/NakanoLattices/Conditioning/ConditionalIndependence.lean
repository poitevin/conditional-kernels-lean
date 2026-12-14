import NakanoLattices.Conditioning.ConditionalProbabilityLocality

/-! Conditional independence of original Boolean subalgebras. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" => BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "mul" => booleanScalarMul joinSeq joinLUB
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "onEvent" => booleanScalarOnEvent (cSup := joinSeq) (hcSup := joinLUB)
local notation "eventI" => booleanSignedEventIntegral

theorem booleanScalarMul_comm (f g : Scalar) : mul f g = mul g f := by
  let z : Fin 2 → Scalar := ![f, g]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let G : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hF : Measurable F := measurable_pi_apply 0
  have hG : Measurable G := measurable_pi_apply 1
  have eF : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq z 0
  have eG : (coordinateScalar β joinLUB G hG).toRational = g := jointCoordinate_eq z 1
  rw [← eF, ← eG, booleanScalarMul_coordinate, booleanScalarMul_coordinate]
  simp only [_root_.mul_comm]

/-- Multiplication by the indicator of an event is its original cut
projection, extended by zero. -/
theorem booleanScalarIndicator_mul_onEvent (a : C) (f : Scalar) : mul (χ a) f = onEvent a f := by
  let z : Fin 2 → Scalar := ![f, χ a]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have ef : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq z 0
  let A := (Function.eval (1 : Fin 2) : (Fin 2 → ℝ) → ℝ) ⁻¹' Ioi 0
  have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
  have ea : β.value A hA = a := by
    simpa [A, z, β] using intrinsicJointBorel_coordinateCut joinSeq joinLUB z 1 0
  let J := A.indicator (fun _ => (1 : ℝ))
  have hJ : Measurable J := measurable_const.indicator hA
  have ej : χ a = (coordinateScalar β joinLUB J hJ).toRational := by
    rw [← ea]
    exact booleanScalarIndicator_coordinate β A hA
  have hm := booleanScalarOnEvent_coordinate (hcSup := joinLUB) β A hA F hF
  change onEvent (β.value A hA) (coordinateScalar β joinLUB F hF).toRational =
    (coordinateScalar β joinLUB (A.indicator F) (hF.indicator hA)).toRational at hm
  rw [ea, ef] at hm
  rw [ej, ← ef, booleanScalarMul_coordinate, ef, hm]
  congr 1
  ext x
  by_cases hx : x ∈ A <;> simp [J, hx]

theorem booleanScalarIndicator_mul (a b : C) : mul (χ a) (χ b) = χ (a ⊓ b) := by
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanScalarIndicator_mul_onEvent, booleanScalarOnEvent_cut]
  simp only [booleanScalarIndicator_cut]
  by_cases hr : r < 0
  · simp [hr]
  · by_cases hs : r < 1 <;> simp [hr, hs]

theorem booleanScalarIndicator_measurable {A : BooleanSubalgebra C} {a : C} (ha : a ∈ A) :
    ∀ q, (χ a).cut q ∈ A := by
  intro q
  rw [booleanScalarIndicator_cut]
  split_ifs <;> simp [ha]

/-- Testing a bounded scalar against an indicator restricts the test event
by intersection. -/
theorem booleanSignedEventIntegral_indicator_mul (μ : Mass) (hμ : μ.mass ⊤ ≠ ∞)
    (a c : C) (f : Scalar) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    eventI μ (mul (χ a) f) c = eventI μ f (c ⊓ a) := by
  rw [booleanScalarIndicator_mul_onEvent, booleanSignedEventIntegral_onEvent μ hμ a c f M hf]

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "CE" => booleanConditionalExpectation μ hμ H hH
local notation "PrH" => booleanEventProbability μ hμ H hH
local notation "boundMul" => booleanScalarBoundedBy_mul μ

include μ hμ H hH in
/-- Definition 6.13, stated for the original cut scalars measurable over
the two original Boolean subalgebras. -/
def BooleanConditionalIndependence (A B : BooleanSubalgebra C) : Prop :=
  ∀ (F G : Scalar) (M N : ℝ≥0)
    (hF : BooleanScalarBoundedBy M F) (hG : BooleanScalarBoundedBy N G),
    (∀ r, F.cut r ∈ A) → (∀ r, G.cut r ∈ B) →
      CE (mul F G) (M * N) (boundMul hF hG) = mul (CE F M hF) (CE G N hG)

/-- Conditional independence of bounded scalars is equivalent to the
factorization on original pairs of events. -/
theorem booleanConditionalIndependence_iff_events (A B : BooleanSubalgebra C)
    (hA : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) A)
    (hB : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) B) :
    BooleanConditionalIndependence μ hμ H hH A B ↔
      ∀ a ∈ A, ∀ b ∈ B, PrH (a ⊓ b) = mul (PrH a) (PrH b) := by
  constructor
  · intro h a ha b hb
    have hχa := booleanScalarIndicator_bounded a
    have hχb := booleanScalarIndicator_bounded b
    have hs := booleanConditionalExpectation_spec μ hμ H hH (mul (χ a) (χ b)) (1 * 1) (boundMul hχa hχb)
    have he : IsBooleanConditionalExpectation μ H (χ (a ⊓ b))
        (CE (mul (χ a) (χ b)) (1 * 1) (boundMul hχa hχb)) := by
      refine ⟨hs.2.1, ?_⟩
      intro c hc
      exact (hs.2.2 c hc).trans (congrArg (fun f => eventI μ f c) (booleanScalarIndicator_mul a b))
    exact (booleanConditionalExpectation_unique μ hμ (booleanEventProbability_spec μ hμ H hH (a ⊓ b)).1
      hs.1 (booleanEventProbability_spec μ hμ H hH (a ⊓ b)).2 he).trans
      (h (χ a) (χ b) 1 1 hχa hχb (booleanScalarIndicator_measurable ha)
        (booleanScalarIndicator_measurable hb))
  · intro h F G M N hF hG hFA hGB
    let U := CE F M hF
    let V := CE G N hG
    have hU := booleanConditionalExpectation_spec μ hμ H hH F M hF
    have hV := booleanConditionalExpectation_spec μ hμ H hH G N hG
    have hprod := booleanConditionalExpectation_spec μ hμ H hH (mul F G) (M * N) (boundMul hF hG)
    refine booleanConditionalExpectation_unique μ hμ hprod.1 (boundMul hU.1 hV.1) hprod.2 ⟨?_, ?_⟩
    · intro r
      change (mul U V).cut r ∈ H
      rw [booleanScalarMul, intrinsicJointBorelApply_cut]
      apply conditioning_jointBorelValue_mem μ hμ H hH
      intro i s
      fin_cases i
      · exact hU.2.1 s
      · exact hV.2.1 s
    · intro c hc
      have hEvent (a b : C) (ha : a ∈ A) (hb : b ∈ B) :
          eventI μ (χ b) (c ⊓ a) = eventI μ (PrH b) (c ⊓ a) := by
        have hPa := booleanEventProbability_spec μ hμ H hH a
        have hPb := booleanEventProbability_spec μ hμ H hH b
        rw [← booleanSignedEventIntegral_indicator_mul μ hμ a c _ 1 (booleanScalarIndicator_bounded b),
          ← booleanSignedEventIntegral_indicator_mul μ hμ a c _ 1 hPb.1, booleanScalarIndicator_mul]
        calc
          _ = eventI μ (PrH (a ⊓ b)) c :=
            ((booleanEventProbability_spec μ hμ H hH (a ⊓ b)).2.2 c hc).symm
          _ = eventI μ (mul (PrH a) (PrH b)) c := congrArg (fun f => eventI μ f c) (h a ha b hb)
          _ = _ := by
            rw [booleanScalarMul_comm (PrH a) (PrH b), booleanScalarMul_comm (χ a) (PrH b)]
            exact booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH b) (χ a) (PrH a)
              1 1 hPb.1 (booleanScalarIndicator_bounded a) hPa.1 hPb.2.1 hPa.2 c hc
      have hFtest (b : C) (hb : b ∈ B) :
          eventI μ (mul (χ b) F) c = eventI μ (mul (χ b) U) c := by
        have hPb := booleanEventProbability_spec μ hμ H hH b
        have ht : eventI μ (mul F (PrH b)) c = eventI μ (mul F (χ b)) c := by
          apply booleanSignedEventIntegral_mul_of_scalarTests μ hμ F (χ b) (PrH b) M 1 hF
            (booleanScalarIndicator_bounded b) hPb.1 c
          intro S hS
          have ha : (unary F).value S hS ∈ A :=
            conditioning_jointBorelValue_mem μ hμ A hA (fun _ : Fin 1 => F)
              (fun _ => hFA) (measurable_pi_apply (0 : Fin 1) hS)
          exact (hEvent _ b ha hb).symm
        calc
          _ = eventI μ (mul F (χ b)) c := by rw [booleanScalarMul_comm (χ b) F]
          _ = eventI μ (mul (PrH b) F) c := by rw [booleanScalarMul_comm (PrH b) F, ht]
          _ = eventI μ (mul (PrH b) U) c :=
            (booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH (PrH b) F U
              1 M hPb.1 hF hU.1 hPb.2.1 hU.2 c hc).symm
          _ = eventI μ (mul U (χ b)) c := by
            rw [booleanScalarMul_comm (PrH b) U]
            exact booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH U (χ b) (PrH b)
              M 1 hU.1 (booleanScalarIndicator_bounded b) hPb.1 hU.2.1 hPb.2 c hc
          _ = _ := by rw [booleanScalarMul_comm U (χ b)]
      have ht : eventI μ (mul G U) c = eventI μ (mul G F) c := by
        apply booleanSignedEventIntegral_mul_of_scalarTests μ hμ G F U N M hG hF hU.1 c
        intro S hS
        have hb : (unary G).value S hS ∈ B :=
          conditioning_jointBorelValue_mem μ hμ B hB (fun _ : Fin 1 => G)
            (fun _ => hGB) (measurable_pi_apply (0 : Fin 1) hS)
        rw [← booleanSignedEventIntegral_indicator_mul μ hμ _ c U M hU.1,
          ← booleanSignedEventIntegral_indicator_mul μ hμ _ c F M hF]
        exact (hFtest _ hb).symm
      calc
        eventI μ (mul U V) c = eventI μ (mul U G) c :=
          booleanSignedEventIntegral_mul_of_conditioning μ hμ H hH U G V
            M N hU.1 hG hV.1 hU.2.1 hV.2 c hc
        _ = eventI μ (mul F G) c := by
          rw [booleanScalarMul_comm U G, booleanScalarMul_comm F G]
          exact ht

end
end NakanoLattices
