import Nakano.ContinuousLogic.WeightedDefect
import Mathlib.Tactic.DeriveCountable

/-!
# Finite weighted partition defect

This file formalizes the finite sum/maximum aggregation and proves that the
truth-value clamps preserve every comparison with a strictly subunit
threshold.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace PartitionDefect

/-- Clamping a nonnegative real preserves comparison with a threshold below
one. -/
theorem clampTruthValue_le_iff {value threshold : ℝ}
    (hvalue : 0 ≤ value) (hthreshold : threshold < 1) :
    (clampTruthValue value : ℝ) ≤ threshold ↔ value ≤ threshold := by
  rw [clampTruthValue_coe,
    max_eq_right (le_min zero_le_one hvalue)]
  constructor
  · intro h
    by_cases hvalueOne : value ≤ 1
    · simpa [min_eq_right hvalueOne] using h
    · have hone : min 1 value = 1 := min_eq_left (le_of_not_ge hvalueOne)
      rw [hone] at h
      exact (not_le_of_gt hthreshold h).elim
  · exact fun h ↦ (min_le_right 1 value).trans h

/-- Clamped finite addition as a controlled truth-value connective. -/
noncomputable def clampedSumConnective (count : ℕ) : Connective count :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue (∑ i, (values i : ℝ)))
    (continuous_clampTruthValue.comp
      (continuous_finset_sum Finset.univ fun i _ ↦
        continuous_subtype_val.comp (continuous_apply i)))

@[simp]
theorem clampedSumConnective_apply {count : ℕ}
    (values : Fin count → TruthValue) :
    clampedSumConnective count values =
      clampTruthValue (∑ i, (values i : ℝ)) :=
  rfl

theorem clampedSumConnective_le_iff {count : ℕ}
    (values : Fin count → TruthValue) {threshold : ℝ}
    (hthreshold : threshold < 1) :
    (clampedSumConnective count values : ℝ) ≤ threshold ↔
      ∑ i, (values i : ℝ) ≤ threshold := by
  rw [clampedSumConnective_apply, clampTruthValue_le_iff]
  exact Finset.sum_nonneg fun _ _ ↦ (values _).property.1
  exact hthreshold

theorem coe_clampTruthValue_eq_self {value : ℝ}
    (hvalue : 0 ≤ value) (hvalueOne : value ≤ 1) :
    (clampTruthValue value : ℝ) = value := by
  simp [clampTruthValue_coe, min_eq_right hvalueOne, max_eq_right hvalue]

theorem term_le_sum_of_nonneg {count : ℕ} (values : Fin count → ℝ)
    (hvalues : ∀ i, 0 ≤ values i) (i : Fin count) :
    values i ≤ ∑ j, values j := by
  exact Finset.single_le_sum (fun j _ ↦ hvalues j) (Finset.mem_univ i)

/-- Termwise and outer clamping preserve a finite-sum comparison below one. -/
theorem sum_clampTruthValue_le_iff {count : ℕ} (values : Fin count → ℝ)
    (hvalues : ∀ i, 0 ≤ values i) {threshold : ℝ}
    (hthreshold : threshold < 1) :
    (∑ i, (clampTruthValue (values i) : ℝ)) ≤ threshold ↔
      ∑ i, values i ≤ threshold := by
  constructor
  · intro hsum
    have hterm : ∀ i, values i ≤ threshold := by
      intro i
      apply (clampTruthValue_le_iff (hvalues i) hthreshold).mp
      exact (term_le_sum_of_nonneg
        (fun j ↦ (clampTruthValue (values j) : ℝ))
        (fun j ↦ (clampTruthValue (values j)).property.1) i).trans hsum
    have heach : ∀ i, (clampTruthValue (values i) : ℝ) = values i := by
      intro i
      apply coe_clampTruthValue_eq_self (hvalues i)
      exact (hterm i).trans hthreshold.le
    simpa only [heach] using hsum
  · intro hsum
    have hterm : ∀ i, values i ≤ threshold := by
      intro i
      exact (term_le_sum_of_nonneg values hvalues i).trans hsum
    have heach : ∀ i, (clampTruthValue (values i) : ℝ) = values i := by
      intro i
      apply coe_clampTruthValue_eq_self (hvalues i)
      exact (hterm i).trans hthreshold.le
    simpa only [heach] using hsum

/-- A finite nonempty inversion-stable rational scale family, together with
the ambient-ball bounds needed by all scale terms.  Enumeration duplicates
are harmless for the finite maximum. -/
structure ScaleFamily (n N : BallRadius) (count : ℕ) where
  scale : Fin count → ℚ
  positive : ∀ i, 0 < scale i
  forwardBound : ∀ i,
    (scale i).nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0)
  backwardBound : ∀ i,
    (scale i)⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0)
  nonempty : Nonempty (Fin count)
  inverseClosed : ∀ i, ∃ j, scale j = (scale i)⁻¹
  deriving Countable

/-- The raw single-scale weighted defect value denoted by the corresponding
full-language formula. -/
def rawWeightedValue (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (M : Prestructure (nakanoSignature parameters))
    (term : Term (nakanoSignature parameters) formulaContext n)
    (assignment : M.Assignment formulaContext) : ℝ :=
  WeightedDefect.semanticRaw
    (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
      (scales.positive scaleIndex))
    ((modularBound parameters n : ℝ) *
      (M.predicateInterpretation (.modular n)
        (fun _ ↦ term.realize M assignment) : ℝ))
    ((modularBound parameters N : ℝ) *
      (M.predicateInterpretation (.modular N)
        (fun _ ↦ (NakanoTerm.smul (scales.scale scaleIndex) n N
          (scales.forwardBound scaleIndex) term).realize M assignment) : ℝ))
    ((modularBound parameters N : ℝ) *
      (M.predicateInterpretation (.modular N)
        (fun _ ↦ (NakanoTerm.smul (scales.scale scaleIndex)⁻¹ n N
          (scales.backwardBound scaleIndex) term).realize M assignment) : ℝ))

theorem rawWeightedValue_nonneg (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (M : Prestructure (nakanoSignature parameters))
    (term : Term (nakanoSignature parameters) formulaContext n)
    (assignment : M.Assignment formulaContext) :
    0 ≤ rawWeightedValue parameters interval scales scaleIndex M term assignment := by
  apply mul_nonneg
  · exact mul_nonneg (by positivity)
      (M.predicateInterpretation (.modular n)
        (fun _ ↦ term.realize M assignment)).property.1
  · exact le_max_right _ _

/-- The single-scale formula for one piece. -/
def weightedFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (term : Term (nakanoSignature parameters) formulaContext n) :
    Formula (nakanoSignature parameters) formulaContext :=
  NakanoFormula.weightedDefect parameters
    (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
      (scales.positive scaleIndex))
    (scales.scale scaleIndex) (scales.forwardBound scaleIndex)
    (scales.backwardBound scaleIndex) term

@[simp]
theorem weightedFormula_realize (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (M : Prestructure (nakanoSignature parameters))
    (term : Term (nakanoSignature parameters) formulaContext n)
    (assignment : M.Assignment formulaContext) :
    ((weightedFormula parameters interval scales scaleIndex term).realize
      M assignment : ℝ) =
      (clampTruthValue
        (rawWeightedValue parameters interval scales scaleIndex M term assignment) : ℝ) := by
  rw [weightedFormula, NakanoFormula.weightedDefect_realize]
  rfl

/-- Clamp the finite sum of a family of formulas. -/
def clampedSumFormula {L : Signature} {formulaArity count : ℕ}
    {formulaContext : Context L formulaArity}
    (formulas : Fin count → Formula L formulaContext) :
    Formula L formulaContext :=
  .connective (clampedSumConnective count) formulas

/-- The finite maximum, over scales, of the clamped sums of the weighted
defects of all pieces. -/
def formula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : ScaleFamily n N scaleCount)
    {pieceCount formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (pieces : Fin pieceCount →
      Term (nakanoSignature parameters) formulaContext n) :
    Formula (nakanoSignature parameters) formulaContext :=
  .connective (Connective.finiteSup scaleCount) fun scaleIndex ↦
    clampedSumFormula fun pieceIndex ↦
      weightedFormula parameters interval scales scaleIndex (pieces pieceIndex)

/-- Below a strict subunit threshold, all clamps in the formal partition
defect preserve exactly the manuscript's family of raw sum inequalities. -/
theorem formula_realize_le_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : ScaleFamily n N scaleCount)
    {pieceCount formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (pieces : Fin pieceCount →
      Term (nakanoSignature parameters) formulaContext n)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment formulaContext) (threshold : TruthValue)
    (hthreshold : (threshold : ℝ) < 1) :
    (formula parameters interval scales pieces).realize M assignment ≤ threshold ↔
      ∀ scaleIndex, ∑ pieceIndex,
        rawWeightedValue parameters interval scales scaleIndex M
          (pieces pieceIndex) assignment ≤ (threshold : ℝ) := by
  change Connective.finiteSup scaleCount (fun scaleIndex ↦
      clampedSumConnective pieceCount (fun pieceIndex ↦
        (weightedFormula parameters interval scales scaleIndex
          (pieces pieceIndex)).realize M assignment)) ≤ threshold ↔ _
  rw [Connective.finiteSup_le_iff]
  constructor
  · intro h scaleIndex
    have hsum : ∑ pieceIndex,
        ((weightedFormula parameters interval scales scaleIndex
          (pieces pieceIndex)).realize M assignment : ℝ) ≤
        (threshold : ℝ) :=
      (clampedSumConnective_le_iff _ hthreshold).mp (h scaleIndex)
    simp_rw [weightedFormula_realize] at hsum
    exact (sum_clampTruthValue_le_iff _
      (fun pieceIndex ↦ rawWeightedValue_nonneg parameters interval scales
        scaleIndex M (pieces pieceIndex) assignment) hthreshold).mp hsum
  · intro h scaleIndex
    apply (clampedSumConnective_le_iff _ hthreshold).mpr
    simp_rw [weightedFormula_realize]
    exact (sum_clampTruthValue_le_iff _
      (fun pieceIndex ↦ rawWeightedValue_nonneg parameters interval scales
        scaleIndex M (pieces pieceIndex) assignment) hthreshold).mpr
      (h scaleIndex)

end PartitionDefect

end

end Nakano.ContinuousLogic
