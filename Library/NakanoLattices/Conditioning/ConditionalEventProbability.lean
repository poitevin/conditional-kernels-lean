import NakanoLattices.Conditioning.ConditionalDistribution
import NakanoLattices.Signatures.BooleanExponentDistribution

/-! Conditional probabilities and increasing or decreasing limits of original events. -/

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
local notation "addS" => booleanScalarAdd joinSeq joinLUB

private theorem indicator_const_bounds (a : C) : constS 0 ≤ χ a ∧ χ a ≤ constS 1 := by
  constructor <;> intro q <;> rw [booleanScalarIndicator_cut, booleanScalarConst_cut]
  · by_cases hq : q < 0
    · rw [if_pos hq, if_pos (by exact_mod_cast hq : (q : ℝ) < 0)]
    · rw [if_neg (by exact_mod_cast hq : ¬ (q : ℝ) < 0)]
      exact bot_le
  · by_cases hq : q < 1
    · rw [if_pos (by exact_mod_cast hq : (q : ℝ) < 1)]
      exact le_top
    · have hq₀ : ¬ q < 0 := fun h => hq (h.trans zero_lt_one)
      rw [if_neg hq₀, if_neg hq, if_neg (by exact_mod_cast hq : ¬ (q : ℝ) < 1)]

theorem booleanScalarIndicator_bounded (a : C) : BooleanScalarBoundedBy 1 (χ a) := by
  have h : (constS (-1) : Scalar) ≤ constS 0 := by
    intro q
    rw [booleanScalarConst_cut, booleanScalarConst_cut]
    by_cases hq : (q : ℝ) < -1
    · rw [if_pos hq, if_pos (hq.trans (by norm_num))]
    · rw [if_neg hq]
      exact bot_le
  exact ⟨h.trans (indicator_const_bounds a).1, (indicator_const_bounds a).2⟩

private theorem indicator_mono : Monotone (χ : C → Scalar) := by
  intro a b hab q
  rw [booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  split_ifs <;> first | exact hab | exact le_rfl

private theorem indicator_isLUB (f : ℕ → C) :
    IsLUB (range fun n => χ (f n)) (χ (⨆ n, f n)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact indicator_mono (le_iSup f n)
  · intro s hs q
    have hn (n : ℕ) := hs (mem_range_self n) q
    simp only [booleanScalarIndicator_cut] at hn ⊢
    split_ifs with h₀ h₁
    · simpa only [if_pos h₀] using hn 0
    · exact iSup_le fun n => by simpa only [if_neg h₀, if_pos h₁] using hn n
    · exact bot_le

private theorem indicator_isGLB (f : ℕ → C) :
    IsGLB (range fun n => χ (f n)) (χ (⨅ n, f n)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact indicator_mono (iInf_le f n)
  · intro s hs q
    have hn (n : ℕ) := hs (mem_range_self n) q
    simp only [booleanScalarIndicator_cut] at hn ⊢
    split_ifs with h₀ h₁
    · exact le_top
    · exact le_iInf fun n => by simpa only [if_neg h₀, if_pos h₁] using hn n
    · simpa only [if_neg h₀, if_neg h₁] using hn 0

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

/-- The conditional expectation of the indicator of an original event. -/
def booleanEventProbability (a : C) : Scalar :=
  booleanConditionalExpectation μ hμ H hH (χ a) 1 (booleanScalarIndicator_bounded a)

local notation "PrH" => booleanEventProbability μ hμ H hH

theorem booleanEventProbability_spec (a : C) :
    BooleanScalarBoundedBy 1 (PrH a) ∧ IsBooleanConditionalExpectation μ H (χ a) (PrH a) :=
  booleanConditionalExpectation_spec μ hμ H hH _ _ _

theorem booleanEventProbability_mono : Monotone (PrH : C → Scalar) := by
  intro a b hab
  exact booleanConditionalExpectation_mono μ hμ H hH 1 1 _ _ (indicator_mono hab)

private theorem indicator_const_of_top_bot (b : Bool) :
    χ (if b then ⊤ else ⊥) = constS (if b then 1 else 0) := by
  apply IntrinsicRationalScalar.ext
  intro q
  cases b
  · rw [booleanScalarIndicator_cut, booleanScalarConst_cut]
    by_cases h : q < 0
    · simp [h, show (q : ℝ) < 0 by exact_mod_cast h]
    · simp [h, show ¬ (q : ℝ) < 0 by exact_mod_cast h]
  · rw [booleanScalarIndicator_cut, booleanScalarConst_cut]
    by_cases h : q < 1
    · simp [h, show (q : ℝ) < 1 by exact_mod_cast h]
    · have hn : ¬ q < 0 := fun h₀ => h (h₀.trans zero_lt_one)
      simp [hn, h, show ¬ (q : ℝ) < 1 by exact_mod_cast h]

theorem booleanEventProbability_fix (a : C) (ha : a ∈ H) : PrH a = χ a := by
  apply booleanConditionalExpectation_fix
  intro q
  rw [booleanScalarIndicator_cut]
  split_ifs <;> simp [ha]

@[simp] theorem booleanEventProbability_bot : PrH ⊥ = constS 0 :=
  (booleanEventProbability_fix μ hμ H hH ⊥ H.bot_mem).trans (indicator_const_of_top_bot false)

@[simp] theorem booleanEventProbability_top : PrH ⊤ = constS 1 :=
  (booleanEventProbability_fix μ hμ H hH ⊤ H.top_mem).trans (indicator_const_of_top_bot true)

theorem booleanEventProbability_bounds (a : C) : constS 0 ≤ PrH a ∧ PrH a ≤ constS 1 := by
  constructor
  · rw [← booleanEventProbability_bot μ hμ H hH]
    exact booleanEventProbability_mono μ hμ H hH bot_le
  · rw [← booleanEventProbability_top μ hμ H hH]
    exact booleanEventProbability_mono μ hμ H hH le_top

theorem booleanEventProbability_isLUB (f : ℕ → C) (hf : Monotone f) :
    IsLUB (range fun n => PrH (f n)) (PrH (⨆ n, f n)) :=
  (booleanConditionalExpectation_monotone_isLUB μ hμ H hH _ _ 1
    (indicator_mono.comp hf) (fun _ => booleanScalarIndicator_bounded _) (indicator_isLUB f)).2

theorem booleanEventProbability_isGLB (f : ℕ → C) (hf : Antitone f) :
    IsGLB (range fun n => PrH (f n)) (PrH (⨅ n, f n)) :=
  (booleanConditionalExpectation_antitone_isGLB μ hμ H hH _ _ 1
    (indicator_mono.comp_antitone hf) (fun _ => booleanScalarIndicator_bounded _) (indicator_isGLB f)).2

theorem booleanScalarIndicator_coordinate {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) (D : Set X) (hD : MeasurableSet D) :
    χ (β.value D hD) =
      (coordinateScalar β joinLUB (D.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hD)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarIndicator_cut]
  let J := D.indicator (fun _ => (1 : ℝ))
  have hJ : Measurable J := measurable_const.indicator hD
  change (if q < 0 then ⊤ else if q < 1 then β.value D hD else ⊥) =
    β.value (J ⁻¹' Ioi (q : ℝ)) (hJ measurableSet_Ioi)
  by_cases hq₀ : q < 0
  · rw [if_pos hq₀]
    have hr : (q : ℝ) < 0 := by exact_mod_cast hq₀
    have hs : J ⁻¹' Ioi (q : ℝ) = univ := by
      ext x
      by_cases hx : x ∈ D <;> simp [J, hx, hr, hr.trans zero_lt_one]
    exact β.map_univ.symm.trans (by congr 1; exact hs.symm)
  · rw [if_neg hq₀]
    have hr₀ : ¬ (q : ℝ) < 0 := by exact_mod_cast hq₀
    by_cases hq₁ : q < 1
    · rw [if_pos hq₁]
      have hr₁ : (q : ℝ) < 1 := by exact_mod_cast hq₁
      have hs : J ⁻¹' Ioi (q : ℝ) = D := by
        ext x
        by_cases hx : x ∈ D <;> simp [J, hx, hr₀, hr₁]
      congr 1
      exact hs.symm
    · rw [if_neg hq₁]
      have hr₁ : ¬ (q : ℝ) < 1 := by exact_mod_cast hq₁
      have hs : J ⁻¹' Ioi (q : ℝ) = ∅ := by
        ext x
        by_cases hx : x ∈ D <;> simp [J, hx, hr₀, hr₁]
      exact β.map_empty.symm.trans (by congr 1; exact hs.symm)

private theorem indicator_add_compl (a : C) : addS (χ a) (χ aᶜ) = χ ⊤ := by
  let z : Fin 1 → Scalar := fun _ => χ a
  let β := intrinsicJointBorel joinSeq joinLUB z
  let D := (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Ioi 0
  have hD : MeasurableSet D := measurable_pi_apply 0 measurableSet_Ioi
  have ha : β.value D hD = a := by
    simpa [D, z, β] using intrinsicJointBorel_coordinateCut joinSeq joinLUB z 0 0
  have hb : β.value Dᶜ hD.compl = aᶜ := (β.map_compl D hD).trans (congrArg (·ᶜ) ha)
  have h₁ := booleanScalarIndicator_coordinate β D hD
  have h₂ := booleanScalarIndicator_coordinate β Dᶜ hD.compl
  rw [ha] at h₁
  rw [hb] at h₂
  rw [h₁, h₂, booleanScalarAdd_coordinate]
  have hsum : D.indicator (fun _ => (1 : ℝ)) + Dᶜ.indicator (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext x
    by_cases hx : x ∈ D <;> simp [hx]
  have hm : Measurable fun x => D.indicator (fun _ => (1 : ℝ)) x + Dᶜ.indicator (fun _ => (1 : ℝ)) x :=
    (measurable_const.indicator hD).add (measurable_const.indicator hD.compl)
  change (coordinateScalar β joinLUB
    (D.indicator (fun _ => (1 : ℝ)) + Dᶜ.indicator (fun _ => (1 : ℝ))) hm).toRational = _
  rw [show (χ (⊤ : C)) = constS 1 from indicator_const_of_top_bot true,
    booleanScalarConst_coordinate joinSeq joinLUB β 1]
  congr 2

/-- The conditional probabilities of complementary events sum to one. -/
theorem booleanEventProbability_add_compl (a : C) : addS (PrH a) (PrH aᶜ) = constS 1 := by
  have hadd := booleanConditionalExpectation_add μ hμ H hH (χ a) (χ aᶜ) 1 1
    (booleanScalarIndicator_bounded a) (booleanScalarIndicator_bounded aᶜ)
  have h₂ : BooleanScalarBoundedBy (1 + 1) (χ (⊤ : C)) :=
    indicator_add_compl a ▸ booleanScalarBoundedBy_add μ (booleanScalarIndicator_bounded a) (booleanScalarIndicator_bounded aᶜ)
  refine hadd.symm.trans ?_
  refine (conditionalExpectation_eq_of_input_eq μ hμ H hH (indicator_add_compl a) _ h₂).trans ?_
  rw [booleanConditionalExpectation_fix μ hμ H hH _ _ h₂,
    show χ (⊤ : C) = constS 1 from indicator_const_of_top_bot true]
  intro q
  rw [booleanScalarIndicator_cut]
  split_ifs <;> simp

theorem booleanEventProbability_eq_conditionalLawIndicator {ι : Type*} [Countable ι]
    (z : ι → Scalar) (D : Set (ι → ℝ)) (hD : MeasurableSet D) :
    PrH ((intrinsicJointBorel joinSeq joinLUB z).value D hD) =
      booleanConditionalLawIndicator z μ hμ H hH D hD := by
  unfold booleanEventProbability booleanConditionalLawIndicator booleanConditionalLaw
  exact conditionalExpectation_eq_of_input_eq μ hμ H hH
    (booleanScalarIndicator_coordinate (intrinsicJointBorel joinSeq joinLUB z) D hD) _ _

theorem booleanEventProbability_eventIntegral (a c : C) (hc : c ∈ H) :
    booleanSignedEventIntegral μ (PrH a) c = (μ.mass (c ⊓ a)).toReal := by
  let z : Fin 1 → Scalar := fun _ => χ a
  let β := intrinsicJointBorel joinSeq joinLUB z
  let D := (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Ioi 0
  have hD : MeasurableSet D := measurable_pi_apply 0 measurableSet_Ioi
  have he : β.value D hD = a := by
    simpa [D, z, β] using intrinsicJointBorel_coordinateCut joinSeq joinLUB z 0 0
  calc
    _ = booleanSignedEventIntegral μ (PrH (β.value D hD)) c :=
      congrArg (fun b => booleanSignedEventIntegral μ (PrH b) c) he.symm
    _ = _ := by
      rw [booleanEventProbability_eq_conditionalLawIndicator μ hμ H hH z D hD,
        booleanConditionalLawIndicator_eventIntegral z μ hμ H hH c hc D hD, he]

end
end NakanoLattices
