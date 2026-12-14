import NakanoLattices.Stability.TupleNormalization
import NakanoLattices.MeasureAlgebras.BooleanNakanoEventPieces
import NakanoLattices.Conditioning.ConditionalQuantileSupports
import NakanoLattices.Conditioning.ConditionalIndicatorLaw
import NakanoLattices.Signatures.BooleanExponentDistribution

/-! Indicator weight and quantiles for the product example. Extracted from
the manuscript's ThreeIntervalExponentHalving and ThreeIntervalIndicatorQuantiles. -/

namespace NakanoLattices

open MeasureTheory Set BooleanNakanoSpace
open scoped ENNReal

noncomputable section
set_option autoImplicit false

section Indicator

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)}
  {μ : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}
  (w : BooleanNakanoSpace μ p)

local notation "χ" => booleanScalarIndicator cSup hcSup
local notation "s" => booleanScalarSupport cSup hcSup w.scalar

local instance indicatorRelativeBoolean (e : C) : BooleanAlgebra (Iic e) := principalIdealBooleanAlgebra e

/-- The support weight of a unit indicator is the original mass on each
event of its relative algebra. -/
theorem weightOn_mass_of_indicator {e : C} (hw : w.scalar = χ e) (d : Iic s) :
    (weightOn w le_rfl).mass d = μ.mass d.1 := by
  have hs : s = e := by rw [hw, booleanScalarSupport_indicator]
  have hp : (eventProjection d.1 w).scalar = χ d.1 := by
    rw [scalar_eventProjection]
    refine (congrArg (booleanScalarOnEvent (cSup := cSup) (hcSup := hcSup) d.1) hw).trans ?_
    apply IntrinsicRationalScalar.ext
    intro q
    simp only [booleanScalarOnEvent_cut, booleanScalarIndicator_cut]
    by_cases h₀ : q < 0
    · simp [h₀]
    · by_cases h₁ : q < 1
      · simp [h₀, h₁, inf_eq_left.mpr (d.2.trans_eq hs)]
      · simp [h₀, h₁]
  change booleanWeightedEventMass _ _ μ (booleanNakanoPower _ _ w.scalar p.scalar) d.1 = _
  rw [← modular_eventProjection, cutModular, hp, booleanNakanoModular_indicator]

end Indicator

section QuantileCuts

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "realS" => booleanScalarReal joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "χ" => booleanScalarIndicator joinSeq joinLUB

/-- Extend the upper-cut table of a piecewise constant scalar to real thresholds. -/
theorem booleanScalarReal_cut_eq_iSup_levels {ι : Type*} (f : Scalar) (a : ι → C) (v : ι → ℝ)
    (h : ∀ q : ℚ, f.cut q = ⨆ i, if (q : ℝ) < v i then a i else ⊥) (r : ℝ) :
    (realS f).cut r = ⨆ i, if r < v i then a i else ⊥ := by
  classical
  have he : (realS f).cut r = ⨆ q : {q : ℚ // r < (q : ℝ)}, f.cut q := by
    simpa only [booleanScalarReal_rat] using ((realS f).rounded r).unique isLUB_iSup
  simp_rw [he, h]
  rw [iSup_comm]
  congr 1
  funext i
  by_cases hi : r < v i
  · rw [if_pos hi]
    apply le_antisymm
    · exact iSup_le fun q => by split_ifs <;> simp
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hi
      exact (show a i ≤ if (q : ℝ) < v i then a i else ⊥ by rw [if_pos hq']).trans
        (le_iSup (fun q : {q : ℚ // r < (q : ℝ)} => if (q.1 : ℝ) < v i then a i else ⊥) ⟨q, hq⟩)
  · rw [if_neg hi]
    exact le_antisymm (iSup_le fun q => by rw [if_neg (fun hq => hi (q.2.trans hq))]) bot_le

private theorem realCut_const (r u : ℝ) :
    (realS (constS u : Scalar)).cut r = if r < u then ⊤ else ⊥ := by
  simpa using booleanScalarReal_cut_eq_iSup_levels (constS u) (fun _ : Unit => (⊤ : C))
    (fun _ => u) (fun q => by simp [booleanScalarConst_cut]) r

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH
local notation "Pr" => booleanEventProbability μ hμ H hH

/-- The upper cut of a lower quantile reads the complementary upper-tail
probability at the complementary level. -/
theorem booleanConditionalLowerQuantile_cut_eq_probabilityCut (Z : Scalar) (t : ℝ)
    (ht₀ : 0 < t) (ht₁ : t < 1) (q : ℚ) :
    (booleanConditionalLowerQuantile μ hμ H hH Z t ht₀ ht₁).cut q =
      (booleanScalarReal joinSeq joinLUB (booleanEventProbability μ hμ H hH (Z.cut q))).cut (1 - t) := by
  have he := congrArg compl
    (booleanEventProbability_compl_comparison μ hμ H hH (Z.cut q) (1 - t))
  rw [sub_sub_cancel, booleanScalarLEEvent_constReal, compl_compl,
    booleanScalarLEEvent_realConst, ← (unary (Pr (Z.cut q))).map_compl] at he
  simp only [compl_Iic] at he
  rw [booleanConditionalLowerQuantile_cut, booleanConditionalCDF_eq_closedCut, he]
  rfl

/-- The lower quantile of an indicator is the indicator of the part where
the conditional probability of one is strictly above the complementary level. -/
theorem booleanConditionalLowerQuantile_indicator (a : C) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanConditionalLowerQuantile μ hμ H hH (χ a) t ht₀ ht₁ =
      χ ((booleanScalarReal joinSeq joinLUB (booleanEventProbability μ hμ H hH a)).cut (1 - t)) := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanConditionalLowerQuantile_cut_eq_probabilityCut,
    booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  by_cases h₀ : q < 0
  · simp only [if_pos h₀, booleanEventProbability_top, realCut_const]
    rw [if_pos (sub_lt_self 1 ht₀)]
  · by_cases h₁ : q < 1
    · simp only [if_neg h₀, if_pos h₁]
    · simp only [if_neg h₀, if_neg h₁, booleanEventProbability_bot, realCut_const]
      rw [if_neg (not_lt_of_ge (sub_nonneg.mpr ht₁.le))]

end QuantileCuts
end
end NakanoLattices
