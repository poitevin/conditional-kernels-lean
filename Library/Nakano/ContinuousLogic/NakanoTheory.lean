import Nakano.ContinuousLogic.BanachLatticeCompletion
import Nakano.ContinuousLogic.PartitionDecompositionType
import ContinuousLogic.Guarded
import ContinuousLogic.Syntax.Countable

/-!
# The exact non-analytic core of the Nakano theory

This file starts the literal assembly of the manuscript's
`Sigma_{Nak,K}` without importing any variable-exponent integration theorem.
It first lifts the proved recursive Banach-lattice theory to the language with
the named modular.  It then compiles both `(OL1)` clauses, scheduled `(OL2)`,
dyadic convexity, scaling-window, and fixed `Delta_2` control.

Scheduled `(OL2)` remains outside `sigmaNakanoNonanalyticCore` and is exposed
only through an explicitly schedule-parameterized proper extension.  Later
application modules compile the remaining guarded Orlicz and fragmentation
schemes without enlarging this foundational module.  Correct canonical
schedules and concrete-model proofs cross the analytic boundary recorded in
`audit/AXIOMS_ANALYTIC_BOUNDARY.md`.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace BanachLatticeClosedCondition

/-- Translate a closed condition in the Banach-lattice reduct into the full
Nakano language. -/
def toNakano (parameters : LanguageParameters) :
    ClosedCondition banachLatticeSignature →
      ClosedCondition (nakanoSignature parameters)
  | .upper sentence threshold =>
      .upper (BanachLatticeFormula.toNakano parameters sentence) threshold
  | .lower sentence threshold =>
      .lower (BanachLatticeFormula.toNakano parameters sentence) threshold

@[simp]
theorem toNakano_satisfiedBy_iff (parameters : LanguageParameters)
    (condition : ClosedCondition banachLatticeSignature)
    (M : Prestructure (nakanoSignature parameters)) :
    (toNakano parameters condition).SatisfiedBy M ↔
      condition.SatisfiedBy (banachLatticeReduct parameters M) := by
  cases condition with
  | upper sentence threshold =>
      change ((BanachLatticeFormula.toNakano parameters sentence).realize M
          (fun i => Fin.elim0 i) : ℝ) ≤ ((threshold : ℚ) : ℝ) ↔
        (sentence.realize (banachLatticeReduct parameters M)
          (fun i => Fin.elim0 i) : ℝ) ≤ ((threshold : ℚ) : ℝ)
      rw [BanachLatticeFormula.realize_toNakano]
      rfl
  | lower sentence threshold =>
      change ((threshold : ℚ) : ℝ) ≤
          ((BanachLatticeFormula.toNakano parameters sentence).realize M
            (fun i => Fin.elim0 i) : ℝ) ↔
        ((threshold : ℚ) : ℝ) ≤
          (sentence.realize (banachLatticeReduct parameters M)
            (fun i => Fin.elim0 i) : ℝ)
      rw [BanachLatticeFormula.realize_toNakano]
      rfl

end BanachLatticeClosedCondition

namespace BanachLatticeTheoryExpansion

/-- Lift a reduct theory to the full language by translating each closed
condition. -/
def lift (parameters : LanguageParameters)
    (theory : Theory banachLatticeSignature) :
    Theory (nakanoSignature parameters) :=
  BanachLatticeClosedCondition.toNakano parameters '' theory

theorem models_lift_iff (parameters : LanguageParameters)
    (theory : Theory banachLatticeSignature)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (lift parameters theory) M ↔
      Theory.Models theory (banachLatticeReduct parameters M) := by
  constructor
  · intro hmodels condition hcondition
    exact (BanachLatticeClosedCondition.toNakano_satisfiedBy_iff
      parameters condition M).mp
        (hmodels (BanachLatticeClosedCondition.toNakano parameters condition)
          ⟨condition, hcondition, rfl⟩)
  · intro hmodels condition hcondition
    rcases hcondition with ⟨source, hsource, rfl⟩
    exact (BanachLatticeClosedCondition.toNakano_satisfiedBy_iff
      parameters source M).mpr (hmodels source hsource)

theorem lift_countable (parameters : LanguageParameters)
    {theory : Theory banachLatticeSignature} (htheory : Set.Countable theory) :
    Set.Countable (lift parameters theory) :=
  htheory.image _

end BanachLatticeTheoryExpansion

namespace NakanoTheory

@[simp]
private theorem vectorThree_get_two {α : Type*} (first second third : α) :
    (![first, second, third] : Fin 3 → α) 2 = third :=
  rfl

/-- The proved recursive `Sigma_BL`, read in the language with the modular
predicate. -/
def sigmaBL (parameters : LanguageParameters) :
    Theory (nakanoSignature parameters) :=
  BanachLatticeTheoryExpansion.lift parameters BanachLatticeTheory.Sigma_BL

theorem models_sigmaBL_iff (parameters : LanguageParameters)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaBL parameters) M ↔
      Theory.Models BanachLatticeTheory.Sigma_BL
        (banachLatticeReduct parameters M) :=
  BanachLatticeTheoryExpansion.models_lift_iff parameters _ M

theorem sigmaBL_countable (parameters : LanguageParameters) :
    Set.Countable (sigmaBL parameters) :=
  BanachLatticeTheoryExpansion.lift_countable parameters
    BanachLatticeTheory.closedBallCoreTheory_countable

/-- A positive dyadic scale, represented by its positive numerator and
power-of-two denominator.  Repeated representations are harmless in an axiom
scheme. -/
structure PositiveDyadic where
  numerator : ℕ+
  exponent : ℕ
  deriving Countable

namespace PositiveDyadic

/-- The rational value of a positive dyadic code. -/
def value (scale : PositiveDyadic) : ℚ :=
  (scale.numerator : ℕ) / (2 ^ scale.exponent : ℕ)

theorem value_pos (scale : PositiveDyadic) : 0 < scale.value := by
  unfold value
  positivity

/-- The canonical code for the dyadic scale one. -/
def one : PositiveDyadic where
  numerator := 1
  exponent := 0

@[simp]
theorem value_one : one.value = 1 := by
  norm_num [one, value]

end PositiveDyadic

/-- A dyadic interpolation weight in the closed unit interval. -/
structure DyadicWeight where
  numerator : ℕ
  exponent : ℕ
  numerator_le : numerator ≤ 2 ^ exponent
  deriving Countable

namespace DyadicWeight

/-- The rational value of a unit-interval dyadic weight. -/
def value (weight : DyadicWeight) : ℚ :=
  weight.numerator / (2 ^ weight.exponent : ℕ)

theorem value_nonneg (weight : DyadicWeight) : 0 ≤ weight.value := by
  unfold value
  positivity

theorem value_le_one (weight : DyadicWeight) : weight.value ≤ 1 := by
  unfold value
  rw [div_le_one (by positivity : (0 : ℚ) < (2 ^ weight.exponent : ℕ))]
  exact_mod_cast weight.numerator_le

end DyadicWeight

/-- The raw modular value represented by the normalized predicate on `B_n`. -/
def rawModularValue (parameters : LanguageParameters)
    (M : Prestructure (nakanoSignature parameters)) (n : BallRadius)
    (x : M.Carrier n) : ℝ :=
  (modularBound parameters n : ℝ) *
    (M.predicateInterpretation (.modular n) (fun _ => x) : ℝ)

/-- The raw norm value represented by the normalized predicate on `B_n`. -/
def rawNormValue (parameters : LanguageParameters)
    (M : Prestructure (nakanoSignature parameters)) (n : BallRadius)
    (x : M.Carrier n) : ℝ :=
  ((n : ℕ) : ℝ) *
    (M.predicateInterpretation (.norm n) (fun _ => x) : ℝ)

/-- Countable codes for positive rational tolerances and guard radii. -/
structure PositiveRational where
  value : ℚ
  positive : 0 < value
  deriving Countable

namespace PositiveRational

theorem realValue_pos (code : PositiveRational) : 0 < (code.value : ℝ) := by
  exact_mod_cast code.positive

end PositiveRational

/-- The literal product defect in the quantitative faithfulness part of
`(OL1)`.  Inputs are the normalized norm and modular values. -/
def rawFaithfulnessDefectConnective
    (normBound modularBound epsilon lower : ℝ) : Connective 2 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (max (lower - modularBound * (values 1 : ℝ)) 0 *
        max (normBound * (values 0 : ℝ) - epsilon) 0))
    (continuous_clampTruthValue.comp <| by
      have hmodular : Continuous (fun values : Fin 2 → TruthValue ↦
          lower - modularBound * (values 1 : ℝ)) :=
        continuous_const.sub
          (continuous_const.mul
            (continuous_subtype_val.comp (continuous_apply 1)))
      have hnorm : Continuous (fun values : Fin 2 → TruthValue ↦
          normBound * (values 0 : ℝ) - epsilon) :=
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0))).sub
            continuous_const
      exact (hmodular.max continuous_const).mul
        (hnorm.max continuous_const))

@[simp]
theorem rawFaithfulnessDefectConnective_apply
    (normBound modularBound epsilon lower : ℝ)
    (values : Fin 2 → TruthValue) :
    rawFaithfulnessDefectConnective normBound modularBound epsilon lower values =
      clampTruthValue
        (max (lower - modularBound * (values 1 : ℝ)) 0 *
          max (normBound * (values 0 : ℝ) - epsilon) 0) :=
  rfl

theorem rawFaithfulnessDefectConnective_eq_trueValue_iff
    (normBound modularBound epsilon lower : ℝ)
    (values : Fin 2 → TruthValue) :
    rawFaithfulnessDefectConnective normBound modularBound epsilon lower values =
        trueValue ↔
      normBound * (values 0 : ℝ) ≤ epsilon ∨
        lower ≤ modularBound * (values 1 : ℝ) := by
  rw [rawFaithfulnessDefectConnective_apply,
    clampTruthValue_eq_trueValue_iff]
  let modularDefect := max (lower - modularBound * (values 1 : ℝ)) 0
  let normDefect := max (normBound * (values 0 : ℝ) - epsilon) 0
  have hmodular : 0 ≤ modularDefect := le_max_right _ _
  have hnorm : 0 ≤ normDefect := le_max_right _ _
  constructor
  · intro hproduct
    have hzero : modularDefect * normDefect = 0 :=
      le_antisymm hproduct (mul_nonneg hmodular hnorm)
    rcases mul_eq_zero.mp hzero with hmodularZero | hnormZero
    · right
      exact sub_nonpos.mp ((le_max_left _ 0).trans_eq hmodularZero)
    · left
      exact sub_nonpos.mp ((le_max_left _ 0).trans_eq hnormZero)
  · rintro (hnormBound | hmodularBound)
    · rw [max_eq_right (sub_nonpos.mpr hnormBound), mul_zero]
    · rw [max_eq_right (sub_nonpos.mpr hmodularBound), zero_mul]

/-- The two-sided raw scaling-window defect.  The final clamp only adapts the
nonnegative real defect to the truth-value interval; its zero locus is
unchanged. -/
def rawWindowDefectConnective
    (sourceBound targetBound lower upper : ℝ) : Connective 2 :=
  Connective.ofContinuous
    (fun values => clampTruthValue
      (max (lower * sourceBound * (values 0 : ℝ) -
          targetBound * (values 1 : ℝ)) 0 +
       max (targetBound * (values 1 : ℝ) -
          upper * sourceBound * (values 0 : ℝ)) 0))
    (continuous_clampTruthValue.comp <| by
      have hzero : Continuous (fun _ : Fin 2 → TruthValue => (0 : ℝ)) :=
        continuous_const
      have hfirst : Continuous (fun values : Fin 2 → TruthValue =>
          lower * sourceBound * (values 0 : ℝ) -
            targetBound * (values 1 : ℝ)) :=
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0))).sub
            (continuous_const.mul
              (continuous_subtype_val.comp (continuous_apply 1)))
      have hsecond : Continuous (fun values : Fin 2 → TruthValue =>
          targetBound * (values 1 : ℝ) -
            upper * sourceBound * (values 0 : ℝ)) :=
        (continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 1))).sub
            (continuous_const.mul
              (continuous_subtype_val.comp (continuous_apply 0)))
      exact (hfirst.max hzero).add (hsecond.max hzero))

@[simp]
theorem rawWindowDefectConnective_apply
    (sourceBound targetBound lower upper : ℝ)
    (values : Fin 2 → TruthValue) :
    rawWindowDefectConnective sourceBound targetBound lower upper values =
      clampTruthValue
        (max (lower * sourceBound * (values 0 : ℝ) -
            targetBound * (values 1 : ℝ)) 0 +
         max (targetBound * (values 1 : ℝ) -
            upper * sourceBound * (values 0 : ℝ)) 0) :=
  rfl

theorem rawWindowDefectConnective_eq_trueValue_iff
    (sourceBound targetBound lower upper : ℝ)
    (values : Fin 2 → TruthValue) :
    rawWindowDefectConnective sourceBound targetBound lower upper values =
        trueValue ↔
      lower * sourceBound * (values 0 : ℝ) ≤
          targetBound * (values 1 : ℝ) ∧
        targetBound * (values 1 : ℝ) ≤
          upper * sourceBound * (values 0 : ℝ) := by
  let first := lower * sourceBound * (values 0 : ℝ) -
    targetBound * (values 1 : ℝ)
  let second := targetBound * (values 1 : ℝ) -
    upper * sourceBound * (values 0 : ℝ)
  have hnonneg : 0 ≤ max first 0 + max second 0 :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [rawWindowDefectConnective_apply, Subtype.ext_iff]
  change (clampTruthValue (max first 0 + max second 0) : ℝ) = 0 ↔ _
  constructor
  · intro hzero
    have hsum : max first 0 + max second 0 ≤ 0 :=
      (PartitionDefect.clampTruthValue_le_iff hnonneg (by norm_num)).mp hzero.le
    have hfirst : max first 0 ≤ 0 :=
      (le_add_of_nonneg_right (le_max_right second 0)).trans hsum
    have hsecond : max second 0 ≤ 0 :=
      (le_add_of_nonneg_left (le_max_right first 0)).trans hsum
    constructor
    · exact sub_nonpos.mp ((le_max_left first 0).trans hfirst)
    · exact sub_nonpos.mp ((le_max_left second 0).trans hsecond)
  · rintro ⟨hfirst, hsecond⟩
    have hfirst' : first ≤ 0 := sub_nonpos.mpr hfirst
    have hsecond' : second ≤ 0 := sub_nonpos.mpr hsecond
    simp [first, second, max_eq_right hfirst', max_eq_right hsecond',
      clampTruthValue_coe]

/-- The raw one-sided convexity defect with two source modular values and one
target modular value. -/
def rawConvexityDefectConnective
    (sourceBound targetBound weight : ℝ) : Connective 3 :=
  Connective.ofContinuous
    (fun values => clampTruthValue
      (max (targetBound * (values 2 : ℝ) -
        ((1 - weight) * sourceBound * (values 0 : ℝ) +
          weight * sourceBound * (values 1 : ℝ))) 0))
    (continuous_clampTruthValue.comp <| by
      have htarget : Continuous (fun values : Fin 3 → TruthValue =>
          targetBound * (values 2 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 2))
      have hleft : Continuous (fun values : Fin 3 → TruthValue =>
          (1 - weight) * sourceBound * (values 0 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0))
      have hright : Continuous (fun values : Fin 3 → TruthValue =>
          weight * sourceBound * (values 1 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 1))
      exact (htarget.sub (hleft.add hright)).max continuous_const)

@[simp]
theorem rawConvexityDefectConnective_apply
    (sourceBound targetBound weight : ℝ)
    (values : Fin 3 → TruthValue) :
    rawConvexityDefectConnective sourceBound targetBound weight values =
      clampTruthValue
        (max (targetBound * (values 2 : ℝ) -
          ((1 - weight) * sourceBound * (values 0 : ℝ) +
            weight * sourceBound * (values 1 : ℝ))) 0) :=
  rfl

theorem rawConvexityDefectConnective_eq_trueValue_iff
    (sourceBound targetBound weight : ℝ)
    (values : Fin 3 → TruthValue) :
    rawConvexityDefectConnective sourceBound targetBound weight values =
        trueValue ↔
      targetBound * (values 2 : ℝ) ≤
        (1 - weight) * sourceBound * (values 0 : ℝ) +
          weight * sourceBound * (values 1 : ℝ) := by
  let defect := targetBound * (values 2 : ℝ) -
    ((1 - weight) * sourceBound * (values 0 : ℝ) +
      weight * sourceBound * (values 1 : ℝ))
  have hnonneg : 0 ≤ max defect 0 := le_max_right _ _
  rw [rawConvexityDefectConnective_apply, Subtype.ext_iff]
  change (clampTruthValue (max defect 0) : ℝ) = 0 ↔ _
  constructor
  · intro hzero
    have hmax : max defect 0 ≤ 0 :=
      (PartitionDefect.clampTruthValue_le_iff hnonneg (by norm_num)).mp hzero.le
    exact sub_nonpos.mp ((le_max_left defect 0).trans hmax)
  · intro h
    have hdefect : defect ≤ 0 := sub_nonpos.mpr h
    simp [defect, max_eq_right hdefect, clampTruthValue_coe]

/-- Apply the normalized modular predicate to a term. -/
def modularFormula {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n) :
    Formula (nakanoSignature parameters) domain :=
  .predicate (.modular n) (fun _ => term)

@[simp]
theorem realize_zeroTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain)
    (arguments : (i : Fin 0) → Term (nakanoSignature parameters) domain (Fin.elim0 i)) :
    (Term.func (.zero n) arguments :
      Term (nakanoSignature parameters) domain n).realize M assignment =
        M.functionInterpretation (.zero n) nofun := by
  simp only [Term.realize]
  congr 1
  funext i
  exact Fin.elim0 i

namespace NakanoTerm

/-- Addition directly in the full Nakano language. -/
def add {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain (n + n) :=
  .func (.add n) (fun i => Fin.cases left
    (fun j => Fin.cases right (fun k => Fin.elim0 k) j) i)

end NakanoTerm

/-- A full-language formula whose zero locus is exactly one raw two-sided
scaling window for a typed scalar operation. -/
def rawScalingWindowFormula (parameters : LanguageParameters)
    (lower upper : ℝ) (scale : ℚ)
    {n m : BallRadius}
    (hscale : scale.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  let term : Term (nakanoSignature parameters)
      (BanachLatticeTheory.unaryContext n) n := .variable (.ofIndex 0)
  .connective
    (rawWindowDefectConnective
      (modularBound parameters n) (modularBound parameters m)
      lower upper)
    ![modularFormula term,
      modularFormula (NakanoTerm.smul scale n m hscale term)]

/-- The manuscript's power window obtained from the compact exponent
interval. -/
def scalingWindowFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) (scale : ℚ)
    {n m : BallRadius}
    (hscale : scale.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  rawScalingWindowFormula parameters
    (min ((scale : ℝ) ^ interval.lower) ((scale : ℝ) ^ interval.upper))
    (max ((scale : ℝ) ^ interval.lower) ((scale : ℝ) ^ interval.upper))
    scale hscale

/-- The literal `(OL3)` formula at one dyadic interpolation weight. -/
def convexityFormula (parameters : LanguageParameters)
    (weight : DyadicWeight) {n m : BallRadius}
    (hleft : (1 - weight.value).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (hright : weight.value.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  let left : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 0)
  let right : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 1)
  let combination : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) (m + m) :=
    NakanoTerm.add
      (NakanoTerm.smul (1 - weight.value) n m hleft left)
      (NakanoTerm.smul weight.value n m hright right)
  .connective
    (rawConvexityDefectConnective
      (modularBound parameters n) (modularBound parameters (m + m)) weight.value)
    ![modularFormula left, modularFormula right, modularFormula combination]

theorem convexityFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters) (weight : DyadicWeight)
    {n m : BallRadius}
    (hleft : (1 - weight.value).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (hright : weight.value.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    (convexityFormula parameters weight hleft hright).realize M assignment =
        trueValue ↔
      rawModularValue parameters M (m + m)
          ((NakanoTerm.add
            (NakanoTerm.smul (1 - weight.value) n m hleft
              (.variable (.ofIndex 0)))
            (NakanoTerm.smul weight.value n m hright
              (.variable (.ofIndex 1)))).realize M assignment) ≤
        (1 - (weight.value : ℝ)) *
            rawModularValue parameters M n (assignment 0) +
          (weight.value : ℝ) *
            rawModularValue parameters M n (assignment 1) := by
  rw [convexityFormula]
  change rawConvexityDefectConnective _ _ _ ![
      M.predicateInterpretation (.modular n) (fun _ => assignment 0),
      M.predicateInterpretation (.modular n) (fun _ => assignment 1),
      M.predicateInterpretation (.modular (m + m)) (fun _ =>
        (NakanoTerm.add
          (NakanoTerm.smul (1 - weight.value) n m hleft
            (.variable (.ofIndex 0)))
          (NakanoTerm.smul weight.value n m hright
            (.variable (.ofIndex 1)))).realize M assignment)] = trueValue ↔ _
  rw [rawConvexityDefectConnective_eq_trueValue_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vectorThree_get_two]
  simp only [rawModularValue]
  ring_nf

theorem rawScalingWindowFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (lower upper : ℝ) (scale : ℚ)
    {n m : BallRadius}
    (hscale : scale.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    (rawScalingWindowFormula parameters lower upper scale hscale).realize M assignment =
        trueValue ↔
      lower * rawModularValue parameters M n (assignment 0) ≤
        rawModularValue parameters M m
          ((NakanoTerm.smul scale n m hscale
            (.variable (.ofIndex 0))).realize M assignment) ∧
      rawModularValue parameters M m
          ((NakanoTerm.smul scale n m hscale
            (.variable (.ofIndex 0))).realize M assignment) ≤
        upper *
          rawModularValue parameters M n (assignment 0) := by
  rw [rawScalingWindowFormula]
  change rawWindowDefectConnective _ _ _ _ ![
      M.predicateInterpretation (.modular n) (fun _ => assignment 0),
      M.predicateInterpretation (.modular m) (fun _ =>
        (NakanoTerm.smul scale n m hscale
          (.variable (.ofIndex 0))).realize M assignment)] = trueValue ↔ _
  rw [rawWindowDefectConnective_eq_trueValue_iff]
  simp only [rawModularValue]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa [mul_assoc] using h₁, by simpa [mul_assoc] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa [mul_assoc] using h₁, by simpa [mul_assoc] using h₂⟩

theorem scalingWindowFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) (scale : ℚ)
    {n m : BallRadius}
    (hscale : scale.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    (scalingWindowFormula parameters interval scale hscale).realize M assignment =
        trueValue ↔
      min ((scale : ℝ) ^ interval.lower) ((scale : ℝ) ^ interval.upper) *
          rawModularValue parameters M n (assignment 0) ≤
        rawModularValue parameters M m
          ((NakanoTerm.smul scale n m hscale
            (.variable (.ofIndex 0))).realize M assignment) ∧
      rawModularValue parameters M m
          ((NakanoTerm.smul scale n m hscale
            (.variable (.ofIndex 0))).realize M assignment) ≤
        max ((scale : ℝ) ^ interval.lower) ((scale : ℝ) ^ interval.upper) *
          rawModularValue parameters M n (assignment 0) := by
  exact rawScalingWindowFormula_realize_eq_trueValue_iff parameters _ _ scale
    hscale M assignment

/-- The manuscript lower bound appearing in the quantitative faithfulness
part of `(OL1)`. -/
def faithfulnessLowerBound (interval : WeightedDefect.ExponentInterval)
    (epsilon : PositiveRational) : ℝ :=
  min ((epsilon.value : ℝ) ^ interval.lower)
    ((epsilon.value : ℝ) ^ interval.upper)

/-- The literal unguarded product formula for quantitative faithfulness in
`(OL1)`. -/
def faithfulnessFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (epsilon : PositiveRational) (n : BallRadius) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  let term : Term (nakanoSignature parameters)
      (BanachLatticeTheory.unaryContext n) n := .variable (.ofIndex 0)
  .connective
    (rawFaithfulnessDefectConnective (n : ℕ)
      (modularBound parameters n) epsilon.value
      (faithfulnessLowerBound interval epsilon))
    ![BanachLatticeFormula.toNakano parameters
        (BanachLatticeFormula.norm
          (.variable (.ofIndex 0) : Term banachLatticeSignature
            (BanachLatticeTheory.unaryContext n) n)),
      modularFormula term]

theorem faithfulnessFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (epsilon : PositiveRational) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    (faithfulnessFormula parameters interval epsilon n).realize M assignment =
        trueValue ↔
      rawNormValue parameters M n (assignment 0) ≤ (epsilon.value : ℝ) ∨
        faithfulnessLowerBound interval epsilon ≤
          rawModularValue parameters M n (assignment 0) := by
  rw [faithfulnessFormula]
  change rawFaithfulnessDefectConnective _ _ _ _ ![
      M.predicateInterpretation (.norm n) (fun _ ↦ assignment 0),
      M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0)] =
        trueValue ↔ _
  rw [rawFaithfulnessDefectConnective_eq_trueValue_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    rawNormValue, rawModularValue]

/-- The canonical `B_(4n)` term `(|f|-|g|)^+` used as the order guard in
`(OL2)`.  It follows the manuscript's primitive-supremum presentation. -/
def monotonicityGuardTerm (parameters : LanguageParameters) (n : BallRadius) :
    Term (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n)
      ((n + n) + (n + n)) :=
  let left : Term banachLatticeSignature
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 0)
  let right : Term banachLatticeSignature
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 1)
  let difference := BanachLatticeTerm.sub
    (BanachLatticeTerm.abs left) (BanachLatticeTerm.abs right)
  let zero : Term banachLatticeSignature
      (BanachLatticeTheory.binaryContext n) (n + n) :=
    .func (.zero (n + n)) nofun
  BanachLatticeTerm.toNakano parameters (BanachLatticeTerm.sup difference zero)

/-- The normalized norm of the literal `(OL2)` order-guard term. -/
def monotonicityGuardFormula (parameters : LanguageParameters) (n : BallRadius) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  BanachLatticeFormula.toNakano parameters
    (BanachLatticeFormula.norm
      (BanachLatticeTerm.sup
        (BanachLatticeTerm.sub
          (BanachLatticeTerm.abs
            (.variable (.ofIndex 0) : Term banachLatticeSignature
              (BanachLatticeTheory.binaryContext n) n))
          (BanachLatticeTerm.abs
            (.variable (.ofIndex 1) : Term banachLatticeSignature
              (BanachLatticeTheory.binaryContext n) n)))
        (.func (.zero (n + n)) nofun)))

@[simp]
theorem monotonicityGuardFormula_realize
    (parameters : LanguageParameters) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    (monotonicityGuardFormula parameters n).realize M assignment =
      M.predicateInterpretation (.norm ((n + n) + (n + n)))
        (fun _ ↦ (monotonicityGuardTerm parameters n).realize M assignment) := by
  simp only [monotonicityGuardFormula,
    BanachLatticeFormula.realize_toNakano, BanachLatticeFormula.norm,
    Formula.realize, banachLatticeReduct, monotonicityGuardTerm,
    BanachLatticeTerm.realize_toNakano]

/-- The normalized modular-order defect `(Theta(f)-Theta(g))_+`.  Multiplying
its value by `M_n` restores the raw manuscript defect. -/
def monotonicityTargetFormula (parameters : LanguageParameters)
    (n : BallRadius) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  let left : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 0)
  let right : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 1)
  Formula.leDefect (modularFormula left) (modularFormula right)

@[simp]
theorem monotonicityTargetFormula_realize
    (parameters : LanguageParameters) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    (monotonicityTargetFormula parameters n).realize M assignment =
      TruthValue.positiveDifference
        (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0))
        (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1)) := by
  rfl

/-- One literal scheduled `(OL2)` clause with explicit rational target
tolerance and guard radius. -/
def monotonicityFormula (parameters : LanguageParameters)
    (n : BallRadius) (rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  let guardSort := (n + n) + (n + n)
  Formula.scheduledMultiGuard (L := nakanoSignature parameters)
    (BanachLatticeTheory.binaryContext n) []
    (fun _ : Fin 1 ↦ ((guardSort : ℕ) : ℝ)) sigma.value
    ![monotonicityGuardFormula parameters n]
    (modularBound parameters n) rho.value
    (monotonicityTargetFormula parameters n)

theorem monotonicityFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters) (n : BallRadius)
    (rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    (monotonicityFormula parameters n rho sigma).realize M assignment =
        trueValue ↔
      rawNormValue parameters M ((n + n) + (n + n))
          ((monotonicityGuardTerm parameters n).realize M assignment) <
          (sigma.value : ℝ) →
        rawModularValue parameters M n (assignment 0) ≤
          rawModularValue parameters M n (assignment 1) + (rho.value : ℝ) := by
  rw [monotonicityFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_one, Matrix.cons_val_zero, List.length_nil,
    Context.prepend, Formula.iInfList, Formula.realize_rawExcess,
    Connective.rawExcess_eq_trueValue_iff,
    monotonicityGuardFormula_realize, monotonicityTargetFormula_realize]
  simp only [TruthValue.positiveDifference_coe, rawNormValue,
    rawModularValue]
  constructor
  · intro h hguard
    have htarget := h hguard
    have hbound : 0 ≤ (modularBound parameters n : ℝ) := by positivity
    by_cases hmodular :
        (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0) : ℝ) ≤
          (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1) : ℝ)
    · exact (mul_le_mul_of_nonneg_left hmodular hbound).trans
        (le_add_of_nonneg_right rho.realValue_pos.le)
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hmodular))] at htarget
      linarith
  · intro h hguard
    have htarget := h hguard
    have hbound : 0 ≤ (modularBound parameters n : ℝ) := by positivity
    by_cases hmodular :
        (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0) : ℝ) ≤
          (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1) : ℝ)
    · rw [max_eq_right (sub_nonpos.mpr hmodular)]
      rw [mul_zero]
      exact rho.realValue_pos.le
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hmodular))]
      linarith

/-- Codes for the quantitative faithfulness part of `(OL1)`. -/
inductive FaithfulnessAxiom : Type
  | atThreshold (epsilon : PositiveRational) (n : BallRadius)
  deriving Countable

def FaithfulnessAxiom.condition (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    FaithfulnessAxiom → ClosedCondition (nakanoSignature parameters)
  | .atThreshold epsilon n =>
      universalExactCondition (BanachLatticeTheory.unaryContext n)
        (faithfulnessFormula parameters interval epsilon n)

def faithfulnessTheory (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Theory (nakanoSignature parameters) :=
  Set.range (FaithfulnessAxiom.condition parameters interval)

theorem faithfulnessTheory_countable (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Set.Countable (faithfulnessTheory parameters interval) :=
  Set.countable_range _

theorem FaithfulnessAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (epsilon : PositiveRational) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters)) :
    (FaithfulnessAxiom.condition parameters interval
      (.atThreshold epsilon n)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.unaryContext n),
        rawNormValue parameters M n (assignment 0) ≤ (epsilon.value : ℝ) ∨
          faithfulnessLowerBound interval epsilon ≤
            rawModularValue parameters M n (assignment 0) := by
  rw [FaithfulnessAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    faithfulnessFormula_realize_eq_trueValue_iff parameters interval
      epsilon n M assignment

/-- A guard-radius schedule for `(OL2)`, kept as explicit syntactic data.  No
claim that such a schedule is analytically valid is built into this type. -/
abbrev MonotonicityGuardSchedule :=
  BallRadius → PositiveRational → PositiveRational

/-- Countable indices for the scheduled `(OL2)` clauses. -/
inductive MonotonicityAxiom : Type
  | atTolerance (n : BallRadius) (rho : PositiveRational)
  deriving Countable

def MonotonicityAxiom.condition (parameters : LanguageParameters)
    (schedule : MonotonicityGuardSchedule) :
    MonotonicityAxiom → ClosedCondition (nakanoSignature parameters)
  | .atTolerance n rho =>
      universalExactCondition (BanachLatticeTheory.binaryContext n)
        (monotonicityFormula parameters n rho (schedule n rho))

def monotonicityTheory (parameters : LanguageParameters)
    (schedule : MonotonicityGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  Set.range (MonotonicityAxiom.condition parameters schedule)

theorem monotonicityTheory_countable (parameters : LanguageParameters)
    (schedule : MonotonicityGuardSchedule) :
    Set.Countable (monotonicityTheory parameters schedule) :=
  Set.countable_range _

theorem MonotonicityAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (schedule : MonotonicityGuardSchedule)
    (n : BallRadius) (rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters)) :
    (MonotonicityAxiom.condition parameters schedule
      (.atTolerance n rho)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.binaryContext n),
        rawNormValue parameters M ((n + n) + (n + n))
            ((monotonicityGuardTerm parameters n).realize M assignment) <
            ((schedule n rho).value : ℝ) →
          rawModularValue parameters M n (assignment 0) ≤
            rawModularValue parameters M n (assignment 1) +
              (rho.value : ℝ) := by
  rw [MonotonicityAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    monotonicityFormula_realize_eq_trueValue_iff parameters n rho
      (schedule n rho) M assignment

/-- Codes for the modular-zero part of `(OL1)`. -/
inductive ModularZeroAxiom : Type
  | atRadius (n : BallRadius)
  deriving Countable

def ModularZeroAxiom.condition (parameters : LanguageParameters) :
    ModularZeroAxiom → ClosedCondition (nakanoSignature parameters)
  | .atRadius n =>
      let zero : Term (nakanoSignature parameters)
          (Context.empty (nakanoSignature parameters)) n := .func (.zero n) nofun
      universalExactCondition (Context.empty (nakanoSignature parameters))
        (modularFormula zero)

def modularZeroTheory (parameters : LanguageParameters) :
    Theory (nakanoSignature parameters) :=
  Set.range (ModularZeroAxiom.condition parameters)

theorem ModularZeroAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters)) :
    (ModularZeroAxiom.condition parameters (.atRadius n)).SatisfiedBy M ↔
      rawModularValue parameters M n
        ((Term.func (.zero n) nofun : Term (nakanoSignature parameters)
          (Context.empty (nakanoSignature parameters)) n).realize M
            (fun i => Fin.elim0 i)) = 0 := by
  rw [ModularZeroAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  constructor
  · intro h
    have hnormalized := h (fun i => Fin.elim0 i)
    have hnormalized' : M.predicateInterpretation (.modular n) (fun _ =>
        (Term.func (.zero n) nofun : Term (nakanoSignature parameters)
          (Context.empty (nakanoSignature parameters)) n).realize M
            (fun i => Fin.elim0 i)) = trueValue := by
      simpa [modularFormula] using hnormalized
    unfold rawModularValue
    rw [hnormalized']
    simp
  · intro h assignment
    have hassignment : assignment = (fun i => Fin.elim0 i) :=
      Subsingleton.elim _ _
    subst assignment
    have hbound : (modularBound parameters n : ℝ) ≠ 0 := by
      exact_mod_cast (modularBound_pos parameters n).ne'
    have hnormalized : M.predicateInterpretation (.modular n) (fun _ =>
        (Term.func (.zero n) nofun : Term (nakanoSignature parameters)
          (Context.empty (nakanoSignature parameters)) n).realize M
            (fun i => Fin.elim0 i)) = trueValue := by
      apply Subtype.ext
      simp only [trueValue_coe]
      unfold rawModularValue at h
      exact (mul_eq_zero.mp h).resolve_left hbound
    simpa [modularFormula] using hnormalized

/-- Codes for the unguarded dyadic convexity clause `(OL3)`. -/
inductive ConvexityAxiom : Type
  | atWeight (weight : DyadicWeight) (n m : BallRadius)
      (hleft : (1 - weight.value).nnabs * ((n : ℕ) : ℚ≥0) ≤
        ((m : ℕ) : ℚ≥0))
      (hright : weight.value.nnabs * ((n : ℕ) : ℚ≥0) ≤
        ((m : ℕ) : ℚ≥0))
  deriving Countable

def ConvexityAxiom.condition (parameters : LanguageParameters) :
    ConvexityAxiom → ClosedCondition (nakanoSignature parameters)
  | .atWeight weight _ _ hleft hright =>
      universalExactCondition (BanachLatticeTheory.binaryContext _)
        (convexityFormula parameters weight hleft hright)

def convexityTheory (parameters : LanguageParameters) :
    Theory (nakanoSignature parameters) :=
  Set.range (ConvexityAxiom.condition parameters)

theorem ConvexityAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters) (weight : DyadicWeight)
    (n m : BallRadius)
    (hleft : (1 - weight.value).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (hright : weight.value.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters)) :
    (ConvexityAxiom.condition parameters
      (.atWeight weight n m hleft hright)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.binaryContext n),
        rawModularValue parameters M (m + m)
            ((NakanoTerm.add
              (NakanoTerm.smul (1 - weight.value) n m hleft
                (.variable (.ofIndex 0)))
              (NakanoTerm.smul weight.value n m hright
                (.variable (.ofIndex 1)))).realize M assignment) ≤
          (1 - (weight.value : ℝ)) *
              rawModularValue parameters M n (assignment 0) +
            (weight.value : ℝ) *
              rawModularValue parameters M n (assignment 1) := by
  rw [ConvexityAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment =>
    convexityFormula_realize_eq_trueValue_iff parameters weight
      hleft hright M assignment

/-- Codes for the exact positive-dyadic power window. -/
inductive ScalingWindowAxiom : Type
  | atScale (scale : PositiveDyadic) (n m : BallRadius)
      (hscale : scale.value.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
  deriving Countable

def ScalingWindowAxiom.condition (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    ScalingWindowAxiom → ClosedCondition (nakanoSignature parameters)
  | .atScale scale _ _ hscale =>
      universalExactCondition (BanachLatticeTheory.unaryContext _)
        (scalingWindowFormula parameters interval scale.value hscale)

def scalingWindowTheory (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Theory (nakanoSignature parameters) :=
  Set.range (ScalingWindowAxiom.condition parameters interval)

theorem ScalingWindowAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (scale : PositiveDyadic) (n m : BallRadius)
    (hscale : scale.value.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters)) :
    (ScalingWindowAxiom.condition parameters interval
      (.atScale scale n m hscale)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.unaryContext n),
        min ((scale.value : ℝ) ^ interval.lower)
            ((scale.value : ℝ) ^ interval.upper) *
            rawModularValue parameters M n (assignment 0) ≤
          rawModularValue parameters M m
            ((NakanoTerm.smul scale.value n m hscale
              (.variable (.ofIndex 0))).realize M assignment) ∧
        rawModularValue parameters M m
            ((NakanoTerm.smul scale.value n m hscale
              (.variable (.ofIndex 0))).realize M assignment) ≤
          max ((scale.value : ℝ) ^ interval.lower)
              ((scale.value : ℝ) ^ interval.upper) *
            rawModularValue parameters M n (assignment 0) := by
  rw [ScalingWindowAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment =>
    scalingWindowFormula_realize_eq_trueValue_iff parameters interval
      scale.value hscale M assignment

/-- The scale-one member of the power window makes the raw modular
independent of the chosen target sort for the named scalar-one operation.
This is the exact coherence fact used by the manuscript. -/
theorem rawModular_smulOne_eq_of_models_scalingWindowTheory
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (M : Prestructure (nakanoSignature parameters))
    (hmodels : Theory.Models (scalingWindowTheory parameters interval) M)
    {n m : BallRadius} (hnm : n ≤ m) (x : M.Carrier n) :
    let hscale : PositiveDyadic.one.value.nnabs *
        ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0) := by
      have hone : (1 : ℚ).nnabs = 1 := by
        apply Subtype.ext
        norm_num [Rat.coe_nnabs]
      rw [PositiveDyadic.value_one, hone, one_mul]
      exact_mod_cast hnm
    rawModularValue parameters M m
        ((NakanoTerm.smul PositiveDyadic.one.value n m hscale
          (.variable (.ofIndex 0) : Term (nakanoSignature parameters)
            (BanachLatticeTheory.unaryContext n) n)).realize M
              (fun _ : Fin 1 => x)) =
      rawModularValue parameters M n x := by
  let hscale : PositiveDyadic.one.value.nnabs *
      ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0) := by
    have hone : (1 : ℚ).nnabs = 1 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    rw [PositiveDyadic.value_one, hone, one_mul]
    exact_mod_cast hnm
  have hsatisfied := hmodels
    (ScalingWindowAxiom.condition parameters interval
      (.atScale PositiveDyadic.one n m hscale))
    ⟨.atScale PositiveDyadic.one n m hscale, rfl⟩
  have hwindow :=
    (ScalingWindowAxiom.condition_satisfiedBy_iff parameters interval
      PositiveDyadic.one n m hscale M).mp hsatisfied (fun _ => x)
  have hlower : min ((PositiveDyadic.one.value : ℝ) ^ interval.lower)
      ((PositiveDyadic.one.value : ℝ) ^ interval.upper) = 1 := by
    rw [PositiveDyadic.value_one]
    norm_num [Real.one_rpow]
  have hupper : max ((PositiveDyadic.one.value : ℝ) ^ interval.lower)
      ((PositiveDyadic.one.value : ℝ) ^ interval.upper) = 1 := by
    rw [PositiveDyadic.value_one]
    norm_num [Real.one_rpow]
  rw [hlower, hupper, one_mul] at hwindow
  exact le_antisymm hwindow.2 hwindow.1

/-- Codes for `(OL6)`, the named fixed `Delta_2^{k_0}` upper bound at scale
two. -/
inductive DeltaTwoAxiom : Type
  | atRadius (n m : BallRadius)
      (hscale : (2 : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
  deriving Countable

def DeltaTwoAxiom.condition (parameters : LanguageParameters) :
    DeltaTwoAxiom → ClosedCondition (nakanoSignature parameters)
  | .atRadius _ _ hscale =>
      universalExactCondition (BanachLatticeTheory.unaryContext _)
        (rawScalingWindowFormula parameters 0 parameters.k₀ 2 hscale)

def deltaTwoTheory (parameters : LanguageParameters) :
    Theory (nakanoSignature parameters) :=
  Set.range (DeltaTwoAxiom.condition parameters)

theorem DeltaTwoAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters) (n m : BallRadius)
    (hscale : (2 : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters)) :
    (DeltaTwoAxiom.condition parameters
      (.atRadius n m hscale)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.unaryContext n),
        rawModularValue parameters M m
            ((NakanoTerm.smul 2 n m hscale
              (.variable (.ofIndex 0))).realize M assignment) ≤
          parameters.k₀ * rawModularValue parameters M n (assignment 0) := by
  rw [DeltaTwoAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  constructor
  · intro h assignment
    exact (rawScalingWindowFormula_realize_eq_trueValue_iff
      parameters 0 parameters.k₀ 2 hscale M assignment).mp
        (h assignment) |>.2
  · intro h assignment
    apply (rawScalingWindowFormula_realize_eq_trueValue_iff
      parameters 0 parameters.k₀ 2 hscale M assignment).mpr
    constructor
    · simp only [zero_mul]
      exact mul_nonneg (by positivity)
        (M.predicateInterpretation (.modular m) _).property.1
    · exact h assignment

/-- The exact, currently formalized non-analytic subtheory of
`Sigma_{Nak,K}`.  It contains the full proved `Sigma_BL` background and the
unguarded modular-zero and quantitative-faithfulness clauses, dyadic
convexity, scaling-window, and fixed `Delta_2` schemes. -/
def sigmaNakanoNonanalyticCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Theory (nakanoSignature parameters) :=
  sigmaBL parameters ∪ modularZeroTheory parameters ∪
    faithfulnessTheory parameters interval ∪ convexityTheory parameters ∪
      scalingWindowTheory parameters interval ∪ deltaTwoTheory parameters

theorem sigmaNakanoNonanalyticCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Set.Countable (sigmaNakanoNonanalyticCore parameters interval) := by
  unfold sigmaNakanoNonanalyticCore
  exact (((((sigmaBL_countable parameters).union
    (Set.countable_range _)).union (Set.countable_range _)).union
      (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)

theorem models_sigmaNakanoNonanalyticCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoNonanalyticCore parameters interval) M ↔
      Theory.Models (sigmaBL parameters) M ∧
      Theory.Models (modularZeroTheory parameters) M ∧
      Theory.Models (faithfulnessTheory parameters interval) M ∧
      Theory.Models (convexityTheory parameters) M ∧
      Theory.Models (scalingWindowTheory parameters interval) M ∧
      Theory.Models (deltaTwoTheory parameters) M := by
  simp only [sigmaNakanoNonanalyticCore, Theory.Models]
  aesop

/-- The current assembled core after adjoining an explicit scheduled `(OL2)`
family.  The schedule is data, not an assumed analytic correctness theorem. -/
def sigmaNakanoScheduledMonotonicityCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : MonotonicityGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoNonanalyticCore parameters interval ∪
    monotonicityTheory parameters schedule

theorem sigmaNakanoScheduledMonotonicityCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : MonotonicityGuardSchedule) :
    Set.Countable
      (sigmaNakanoScheduledMonotonicityCore parameters interval schedule) :=
  (sigmaNakanoNonanalyticCore_countable parameters interval).union
    (monotonicityTheory_countable parameters schedule)

theorem models_sigmaNakanoScheduledMonotonicityCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : MonotonicityGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models
        (sigmaNakanoScheduledMonotonicityCore parameters interval schedule) M ↔
      Theory.Models (sigmaNakanoNonanalyticCore parameters interval) M ∧
        Theory.Models (monotonicityTheory parameters schedule) M := by
  simp only [sigmaNakanoScheduledMonotonicityCore, Theory.Models]
  aesop

end NakanoTheory

end

end Nakano.ContinuousLogic
