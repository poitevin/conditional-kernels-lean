import NakanoLattices.MeasureAlgebras.BooleanScalarRestriction
import NakanoLattices.Conditioning.ConditionalEventProbability
import NakanoLattices.MeasureAlgebras.BooleanNakanoProjections

/-! Locality on an original conditioning event. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "χ" => booleanScalarIndicator joinSeq joinLUB
local notation "onEvent" => booleanScalarOnEvent (cSup := joinSeq) (hcSup := joinLUB)

private theorem boundedBy_onEvent (d : C) {f : Scalar} {M : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) : BooleanScalarBoundedBy M (onEvent d f) := by
  constructor
  · intro q
    rw [booleanScalarConst_cut, booleanScalarOnEvent_cut]
    by_cases hq : (q : ℝ) < -(M : ℝ)
    · have hq₀ : q < 0 := by exact_mod_cast hq.trans_le (neg_nonpos.mpr M.coe_nonneg)
      have htop : f.cut q = ⊤ := top_unique (by simpa only [booleanScalarConst_cut, if_pos hq] using hf.1 q)
      rw [if_pos hq, if_pos hq₀, htop, inf_top_eq, sup_compl_eq_top]
    · simp only [if_neg hq, bot_le]
  · intro q
    rw [booleanScalarConst_cut, booleanScalarOnEvent_cut]
    by_cases hq : (q : ℝ) < (M : ℝ)
    · rw [if_pos hq]
      exact le_top
    · have hq₀ : ¬ q < 0 := fun h => hq ((Rat.cast_lt_zero.mpr h).trans_le M.coe_nonneg)
      have hbot : f.cut q = ⊥ := bot_unique (by simpa only [booleanScalarConst_cut, if_neg hq] using hf.2 q)
      rw [if_neg hq, if_neg hq₀, hbot, inf_bot_eq, bot_sup_eq]

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞)

include hμ in
/-- Integrating the zero extension of a bounded scalar restricts the test
event by intersection on the original algebra. -/
theorem booleanSignedEventIntegral_onEvent (d c : C) (f : Scalar) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f) :
    booleanSignedEventIntegral μ (onEvent d f) c = booleanSignedEventIntegral μ f (c ⊓ d) := by
  let z : Fin 2 → Scalar := ![f, χ d]
  let β := intrinsicJointBorel joinSeq joinLUB z
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 0
  have hF : Measurable F := measurable_pi_apply 0
  have he : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq z 0
  let A := (Function.eval (1 : Fin 2) : (Fin 2 → ℝ) → ℝ) ⁻¹' Ioi 0
  have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
  have hd : β.value A hA = d := by
    simpa [A, z, β] using intrinsicJointBorel_coordinateCut joinSeq joinLUB z 1 0
  have hi (b : C) := eventCoordinate_integrable μ hμ β b hF (he.symm ▸ hf)
  have hm := booleanScalarOnEvent_coordinate (hcSup := joinLUB) β A hA F hF
  change onEvent (β.value A hA) (coordinateScalar β joinLUB F hF).toRational =
    (coordinateScalar β joinLUB (A.indicator F) (hF.indicator hA)).toRational at hm
  rw [hd, he] at hm
  calc
    _ = ∫ x in A, F x ∂coordinateEventDistribution β μ c := by
      rw [hm, booleanSignedEventIntegral_coordinate β μ c _ _ ((hi c).indicator hA), integral_indicator hA]
    _ = _ := by
      rw [coordinateEventDistribution_restrict μ β c hA, hd, ← booleanSignedEventIntegral_coordinate β μ _ F hF (hi _), he]

variable (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH

/-- Conditional probabilities of events agreeing on a conditioning event
have identical scalar restrictions to that original event. -/
theorem booleanEventProbability_restrict_eq (d a b : C) (hd : d ∈ H)
    (hab : d ⊓ a = d ⊓ b) :
    booleanScalarRestrict d (PrH a) = booleanScalarRestrict d (PrH b) := by
  have ha := booleanEventProbability_spec μ hμ H hH a
  have hb := booleanEventProbability_spec μ hμ H hH b
  have hmem (x : C) (q : ℚ) : (onEvent d (PrH x)).cut q ∈ H := by
    rw [booleanScalarOnEvent_cut]
    apply H.sup_mem (H.inf_mem hd ((booleanEventProbability_spec μ hμ H hH x).2.1 q))
    split
    · exact H.compl_mem hd
    · exact H.bot_mem
  have hevents (c : C) (hc : c ∈ H) :
      booleanSignedEventIntegral μ (onEvent d (PrH a)) c =
        booleanSignedEventIntegral μ (onEvent d (PrH b)) c := by
    rw [booleanSignedEventIntegral_onEvent μ hμ d c _ 1 ha.1,
      booleanSignedEventIntegral_onEvent μ hμ d c _ 1 hb.1,
      booleanEventProbability_eventIntegral μ hμ H hH a _ (H.inf_mem hc hd),
      booleanEventProbability_eventIntegral μ hμ H hH b _ (H.inf_mem hc hd)]
    simp only [inf_assoc, hab]
  have he : onEvent d (PrH a) = onEvent d (PrH b) := le_antisymm
    (boundedScalar_le_of_eventTests μ hμ H (boundedBy_onEvent d ha.1) (boundedBy_onEvent d hb.1)
      (hmem a) (hmem b) (fun c hc => (hevents c hc).le))
    (boundedScalar_le_of_eventTests μ hμ H (boundedBy_onEvent d hb.1) (boundedBy_onEvent d ha.1)
      (hmem b) (hmem a) (fun c hc => (hevents c hc).ge))
  apply IntrinsicRationalScalar.ext
  intro q
  apply Subtype.ext
  have hcut := congrArg (fun f : Scalar => d ⊓ f.cut q) he
  simp only [booleanScalarOnEvent_cut, inf_sup_left, ← inf_assoc, inf_idem] at hcut
  by_cases hq : q < 0 <;> simpa only [hq, if_true, if_false, inf_compl_eq_bot, inf_bot_eq, sup_bot_eq] using hcut

end
end NakanoLattices
