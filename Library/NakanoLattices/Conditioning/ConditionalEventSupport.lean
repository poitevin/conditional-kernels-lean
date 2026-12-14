import NakanoLattices.Conditioning.ConditionalQuantileThresholds
import NakanoLattices.MeasureAlgebras.BooleanScalarSignCuts

/-! The conditioning support of an event is its least cover in the
original conditioning algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "negS" => booleanScalarNeg joinSeq joinLUB
local notation "weight" => booleanWeightedEventMass joinSeq joinLUB

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "PrH" => booleanEventProbability μ hμ H hH

private theorem neg_cut_zero_of_nonneg (u : Scalar) (hu : constS 0 ≤ u) :
    (negS u).cut 0 = ⊥ := by
  apply le_antisymm ((booleanScalarNeg_cut_isLUB joinSeq joinLUB u 0).2 ?_) bot_le
  rintro _ ⟨r, rfl⟩
  have hr : (r.1 : ℝ) < 0 := by
    have h : r.1 < 0 := by simpa using r.2
    exact_mod_cast h
  have htop : u.cut r.1 = ⊤ := top_unique (by simpa only [booleanScalarConst_cut, if_pos hr] using hu r.1)
  change (u.cut r.1)ᶜ ≤ ⊥
  rw [htop, compl_top]

/-- On a conditioning event, the input event and the positive cut of its
conditional probability have the same vanishing test. -/
theorem booleanEventProbability_inf_eq_bot_iff (a c : C) (hc : c ∈ H) :
    c ⊓ (PrH a).cut 0 = ⊥ ↔ c ⊓ a = ⊥ := by
  let u := PrH a
  have hu := booleanEventProbability_bounds μ hμ H hH a
  have hneg : weight μ (negS u) c = 0 :=
    (booleanWeightedEventMass_eq_zero_iff joinSeq joinLUB μ _ c).2
      (by rw [neg_cut_zero_of_nonneg u hu.1, inf_bot_eq])
  have hweightFinite : weight μ u c ≠ ∞ := by
    have hbound := booleanWeightedEventMass_le μ u 1 hu.2 c
    simp only [ENNReal.coe_one, one_mul] at hbound
    exact ne_top_of_le_ne_top (booleanMass_ne_top μ hμ c) hbound
  have he := booleanEventProbability_eventIntegral μ hμ H hH a c hc
  change (weight μ u c).toReal - (weight μ (negS u) c).toReal = _ at he
  rw [hneg, ENNReal.toReal_zero, sub_zero] at he
  rw [← booleanWeightedEventMass_eq_zero_iff joinSeq joinLUB μ u c, ← μ.mass_eq_zero_iff]
  have hmf := booleanMass_ne_top μ hμ (c ⊓ a)
  have hz {x : ℝ≥0∞} (hx : x ≠ ∞) : x.toReal = 0 ↔ x = 0 := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hx]
  exact (hz hweightFinite).symm.trans ((congrArg (· = 0) he).to_iff.trans (hz hmf))

/-- The positive cut of the conditional probability is the least original
conditioning event containing the input event. -/
theorem booleanEventProbability_support_isLeast (a : C) :
    IsLeast {d | d ∈ H ∧ a ≤ d} ((PrH a).cut 0) := by
  let s := (PrH a).cut 0
  have hs : s ∈ H := (booleanEventProbability_spec μ hμ H hH a).2.1 0
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · apply disjoint_compl_left_iff.mp
    rw [disjoint_iff]
    exact (booleanEventProbability_inf_eq_bot_iff μ hμ H hH a sᶜ (H.compl_mem hs)).mp
      (compl_inf_eq_bot)
  · intro d hd
    have hd' : d ∈ H ∧ a ≤ d := hd
    apply disjoint_compl_left_iff.mp
    rw [disjoint_iff]
    exact (booleanEventProbability_inf_eq_bot_iff μ hμ H hH a dᶜ (H.compl_mem hd'.1)).mpr
      ((disjoint_compl_left_iff.mpr hd'.2).eq_bot)

include hH in
private theorem conditioning_iSup_mem {ι : Type*} [Countable ι] (e : ι → C) (he : ∀ i, e i ∈ H) :
    (⨆ i, e i) ∈ H := by
  cases isEmpty_or_nonempty ι with
  | inl h => simpa only [iSup_of_empty] using H.bot_mem
  | inr h =>
    obtain ⟨s, hs⟩ := exists_surjective_nat ι
    have heq : (⨆ n, e (s n)) = ⨆ i, e i := by
      refine le_antisymm (iSup_le fun n => le_iSup e (s n)) (iSup_le fun i => ?_)
      obtain ⟨n, rfl⟩ := hs i
      exact le_iSup (e ∘ s) n
    rw [← heq]
    exact hH _ fun n => he (s n)

/-- Taking the least conditioning cover commutes with countable joins. -/
theorem booleanEventProbability_support_iSup {ι : Type*} [Countable ι] (e : ι → C) :
    (PrH (⨆ i, e i)).cut 0 = ⨆ i, (PrH (e i)).cut 0 := by
  have hall := booleanEventProbability_support_isLeast μ hμ H hH (⨆ i, e i)
  have he (i : ι) := booleanEventProbability_support_isLeast μ hμ H hH (e i)
  refine le_antisymm (hall.2 ⟨?_, ?_⟩) ?_
  · exact conditioning_iSup_mem H hH _ (fun i => (he i).1.1)
  · exact iSup_le fun i => (he i).1.2.trans (le_iSup (fun j => (PrH (e j)).cut 0) i)
  · exact iSup_le fun i => (he i).2 ⟨hall.1.1, (le_iSup e i).trans hall.1.2⟩

end
end NakanoLattices
