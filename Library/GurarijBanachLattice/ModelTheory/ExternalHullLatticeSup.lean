import GurarijBanachLattice.ModelTheory.ExternalHullPositiveCone
import Mathlib.Order.Lattice

/-!
# Supremum and lattice structure on the reconstructed hull

The manuscript's formula
`x ⊔ y = (x + y) / 2 + |(x - y) / 2|` gives upper bounds by `(BL4)`.
This file interprets arbitrary bounded-language terms in each fixed-scale
hull copy, transfers the explicit rational `(BL5)` axiom, and uses it to
prove leastness of the candidate supremum.  Negation supplies the dual
infimum, yielding the reconstructed lattice structure.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- The positive-part expression determined by hull lattice absolute value. -/
def positivePart (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  (1 / 2 : ℝ) • (latticeAbs modelTheory point + point)

/-- The negative-part expression determined by hull lattice absolute value. -/
def negativePart (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  (1 / 2 : ℝ) • (latticeAbs modelTheory point - point)

/-- The manuscript's candidate supremum reconstructed from lattice absolute
value. -/
def sup (first second : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  (1 / 2 : ℝ) • (first + second) +
    latticeAbs modelTheory ((1 / 2 : ℝ) • (first - second))

theorem isPositive_positivePart
    (point : DyadicBalancedHull model modelTheory) :
    IsPositive modelTheory (positivePart modelTheory point) :=
  isPositive_half_add_self modelTheory point

theorem isPositive_negativePart
    (point : DyadicBalancedHull model modelTheory) :
    IsPositive modelTheory (negativePart modelTheory point) := by
  have positive := isPositive_half_add_self modelTheory (-point)
  simpa only [positivePart, negativePart, latticeAbs_neg,
    sub_eq_add_neg] using positive

/-- The candidate supremum minus its left endpoint is the positive part of
the opposite difference. -/
theorem sup_sub_left (first second : DyadicBalancedHull model modelTheory) :
    sup modelTheory first second - first =
      positivePart modelTheory (second - first) := by
  unfold sup positivePart
  rw [latticeAbs_smul_of_nonneg modelTheory (1 / 2 : ℝ) (by norm_num)]
  have differenceNeg : first - second = -(second - first) := by abel
  rw [differenceNeg, latticeAbs_neg modelTheory]
  module

/-- The candidate supremum minus its right endpoint is the positive part of
the first difference. -/
theorem sup_sub_right (first second : DyadicBalancedHull model modelTheory) :
    sup modelTheory first second - second =
      positivePart modelTheory (first - second) := by
  unfold sup positivePart
  rw [latticeAbs_smul_of_nonneg modelTheory (1 / 2 : ℝ) (by norm_num)]
  module

theorem le_sup_left_candidate
    (first second : DyadicBalancedHull model modelTheory) :
    first ≤ sup modelTheory first second := by
  rw [le_iff_latticeAbs_sub_eq modelTheory, sup_sub_left modelTheory]
  exact isPositive_positivePart modelTheory _

theorem le_sup_right_candidate
    (first second : DyadicBalancedHull model modelTheory) :
    second ≤ sup modelTheory first second := by
  rw [le_iff_latticeAbs_sub_eq modelTheory, sup_sub_right modelTheory]
  exact isPositive_positivePart modelTheory _

/-- Interpret a bounded-language term in the reconstructed hull, using the
now available zero, negation, average, and lattice absolute value. -/
@[simp]
def evalTerm
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    {arity : ℕ} (term : UnitBallTerm arity)
    (assignment : Fin arity → DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  match term with
  | .variable coordinate => assignment coordinate
  | .zero => 0
  | .neg child => -evalTerm (modelTheory := modelTheory) child assignment
  | .midpoint left right =>
      (1 / 2 : ℝ) •
        (evalTerm (modelTheory := modelTheory) left assignment +
          evalTerm (modelTheory := modelTheory) right assignment)
  | .latticeAbs child =>
      latticeAbs modelTheory
        (evalTerm (modelTheory := modelTheory) child assignment)

/-- Every fixed-scale copy sends external zero to hull zero. -/
theorem atScale_zero (exponent : ℕ) :
    atScale modelTheory exponent model.zero =
      (0 : DyadicBalancedHull model modelTheory) := by
  apply Quotient.sound'
  exact DyadicScalePoint.equivalent_zero_scale modelTheory exponent

/-- Evaluation of every bounded-language term commutes with insertion into
one fixed-scale hull copy. -/
theorem atScale_evalTerm {arity : ℕ} (exponent : ℕ)
    (term : UnitBallTerm arity) (assignment : Fin arity → model.Carrier) :
    atScale modelTheory exponent (model.evalTerm term assignment) =
      evalTerm (modelTheory := modelTheory) term
        (fun coordinate => atScale modelTheory exponent (assignment coordinate)) := by
  induction term with
  | «variable» coordinate => rfl
  | zero => exact atScale_zero modelTheory exponent
  | neg child induction =>
      change -atScale modelTheory exponent (model.evalTerm child assignment) =
        -evalTerm (modelTheory := modelTheory) child
          (fun coordinate => atScale modelTheory exponent (assignment coordinate))
      rw [induction]
  | midpoint left right leftInduction rightInduction =>
      change atScale modelTheory exponent
          (model.midpoint (model.evalTerm left assignment)
            (model.evalTerm right assignment)) =
        (1 / 2 : ℝ) •
          (evalTerm (modelTheory := modelTheory) left
              (fun coordinate => atScale modelTheory exponent
                (assignment coordinate)) +
            evalTerm (modelTheory := modelTheory) right
              (fun coordinate => atScale modelTheory exponent
                (assignment coordinate)))
      rw [atScale_midpoint modelTheory, leftInduction, rightInduction]
  | latticeAbs child induction =>
      change latticeAbs modelTheory
          (atScale modelTheory exponent (model.evalTerm child assignment)) =
        latticeAbs modelTheory
          (evalTerm (modelTheory := modelTheory) child
            (fun coordinate => atScale modelTheory exponent
              (assignment coordinate)))
      rw [induction]

/-- The concrete rational `(BL5)` axiom says that its explicitly rescaled
three-variable term is positive in the external carrier. -/
theorem latticeAbs_eval_bl5Term
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (assignment : Fin 3 → model.Carrier) :
    model.latticeAbs (model.evalTerm bl5Term assignment) =
      model.evalTerm bl5Term assignment := by
  have latticeAxiomMem : bl5Sentence ∈ rationalLatticeAxiomTheory :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have axiomMem : bl5Sentence ∈ rationalRealBanachLatticeAxiomTheory :=
    Or.inr latticeAxiomMem
  have identity := evalTerm_eq_of_termEqualitySentence_mem modelTheory
    axiomMem assignment
  simpa only [bl5Sentence, nonnegativeSentence, ExternalStructure.evalTerm]
    using identity

/-- Transfer `(BL5)` to arbitrary triples in the reconstructed hull. -/
theorem isPositive_evalTerm_bl5Term
    (first second third : DyadicBalancedHull model modelTheory) :
    IsPositive modelTheory
      (evalTerm (modelTheory := modelTheory) bl5Term
        ![first, second, third]) := by
  refine Quotient.ind' ?_ first
  intro firstRepresentative
  refine Quotient.ind' ?_ second
  intro secondRepresentative
  refine Quotient.ind' ?_ third
  intro thirdRepresentative
  let commonExponent := firstRepresentative.exponent +
    secondRepresentative.exponent + thirdRepresentative.exponent
  let firstPoint := radialContractionPow model
    (secondRepresentative.exponent + thirdRepresentative.exponent)
    firstRepresentative.point
  let secondPoint := radialContractionPow model
    (firstRepresentative.exponent + thirdRepresentative.exponent)
    secondRepresentative.point
  let thirdPoint := radialContractionPow model
    (firstRepresentative.exponent + secondRepresentative.exponent)
    thirdRepresentative.point
  have firstEq :
      atScale modelTheory commonExponent firstPoint =
        Quotient.mk'' firstRepresentative := by
    rw [show commonExponent = firstRepresentative.exponent +
      (secondRepresentative.exponent + thirdRepresentative.exponent) by
        dsimp only [commonExponent]
        omega]
    exact atScale_radialContractionPow_eq_mk modelTheory firstRepresentative
      (secondRepresentative.exponent + thirdRepresentative.exponent)
  have secondEq :
      atScale modelTheory commonExponent secondPoint =
        Quotient.mk'' secondRepresentative := by
    rw [show commonExponent = secondRepresentative.exponent +
      (firstRepresentative.exponent + thirdRepresentative.exponent) by
        dsimp only [commonExponent]
        omega]
    exact atScale_radialContractionPow_eq_mk modelTheory secondRepresentative
      (firstRepresentative.exponent + thirdRepresentative.exponent)
  have thirdEq :
      atScale modelTheory commonExponent thirdPoint =
        Quotient.mk'' thirdRepresentative := by
    rw [show commonExponent = thirdRepresentative.exponent +
      (firstRepresentative.exponent + secondRepresentative.exponent) by
        dsimp only [commonExponent]
        omega]
    exact atScale_radialContractionPow_eq_mk modelTheory thirdRepresentative
      (firstRepresentative.exponent + secondRepresentative.exponent)
  rw [← firstEq, ← secondEq, ← thirdEq]
  unfold IsPositive
  have evaluation := atScale_evalTerm modelTheory commonExponent bl5Term
    ![firstPoint, secondPoint, thirdPoint]
  have evaluation' :
      atScale modelTheory commonExponent
          (model.evalTerm bl5Term ![firstPoint, secondPoint, thirdPoint]) =
        evalTerm (modelTheory := modelTheory) bl5Term
          ![atScale modelTheory commonExponent firstPoint,
            atScale modelTheory commonExponent secondPoint,
            atScale modelTheory commonExponent thirdPoint] := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using evaluation
  rw [← evaluation']
  change atScale modelTheory commonExponent
      (model.latticeAbs
        (model.evalTerm bl5Term ![firstPoint, secondPoint, thirdPoint])) = _
  rw [latticeAbs_eval_bl5Term modelTheory]

/-- Exact hull evaluation of the rescaled `(BL5)` term, expressed through
the reconstructed supremum candidate and negative-part operation. -/
theorem evalTerm_bl5Term
    (first second third : DyadicBalancedHull model modelTheory) :
    evalTerm (modelTheory := modelTheory) bl5Term
        ![first, second, third] =
      (1 / 4 : ℝ) •
        ((1 / 2 : ℝ) • third -
          (1 / 2 : ℝ) • sup modelTheory first second +
          negativePart modelTheory ((1 / 2 : ℝ) • (third - first)) +
          negativePart modelTheory ((1 / 2 : ℝ) • (third - second))) := by
  unfold bl5Term bl5HalfZTerm bl5HalfSupTerm
    bl5XDefectNegativeTerm bl5YDefectNegativeTerm
    termHalf termHalfSup termNegativePart termHalfDifference
  simp only [evalTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  unfold sup negativePart
  simp_rw [latticeAbs_smul_of_nonneg modelTheory (1 / 2 : ℝ) (by norm_num)]
  simp only [sub_eq_add_neg]
  module

/-- A positive point has vanishing reconstructed negative part. -/
theorem negativePart_eq_zero_of_isPositive
    {point : DyadicBalancedHull model modelTheory}
    (pointPositive : IsPositive modelTheory point) :
    negativePart modelTheory point = 0 := by
  unfold IsPositive at pointPositive
  unfold negativePart
  rw [pointPositive]
  module

/-- Explicit hull form of `(BL5)`. -/
theorem isPositive_bl5Expression
    (first second third : DyadicBalancedHull model modelTheory) :
    IsPositive modelTheory
      ((1 / 4 : ℝ) •
        ((1 / 2 : ℝ) • third -
          (1 / 2 : ℝ) • sup modelTheory first second +
          negativePart modelTheory ((1 / 2 : ℝ) • (third - first)) +
          negativePart modelTheory ((1 / 2 : ℝ) • (third - second)))) := by
  rw [← evalTerm_bl5Term modelTheory]
  exact isPositive_evalTerm_bl5Term modelTheory first second third

/-- `(BL5)` makes the supremum candidate below every common upper bound. -/
theorem sup_le_candidate
    {first second third : DyadicBalancedHull model modelTheory}
    (firstLe : first ≤ third) (secondLe : second ≤ third) :
    sup modelTheory first second ≤ third := by
  have firstDifferencePositive : IsPositive modelTheory (third - first) :=
    (nonnegative_iff_isPositive modelTheory).1 (sub_nonneg.mpr firstLe)
  have secondDifferencePositive : IsPositive modelTheory (third - second) :=
    (nonnegative_iff_isPositive modelTheory).1 (sub_nonneg.mpr secondLe)
  have firstHalfPositive :
      IsPositive modelTheory ((1 / 2 : ℝ) • (third - first)) :=
    firstDifferencePositive.smul modelTheory (1 / 2 : ℝ) (by norm_num)
  have secondHalfPositive :
      IsPositive modelTheory ((1 / 2 : ℝ) • (third - second)) :=
    secondDifferencePositive.smul modelTheory (1 / 2 : ℝ) (by norm_num)
  have firstNegativePartZero :=
    negativePart_eq_zero_of_isPositive modelTheory firstHalfPositive
  have secondNegativePartZero :=
    negativePart_eq_zero_of_isPositive modelTheory secondHalfPositive
  have bl5Positive := isPositive_bl5Expression modelTheory first second third
  rw [firstNegativePartZero, secondNegativePartZero] at bl5Positive
  have scaledDifferencePositive :
      IsPositive modelTheory
        ((1 / 8 : ℝ) • (third - sup modelTheory first second)) := by
    rw [show (1 / 8 : ℝ) • (third - sup modelTheory first second) =
        (1 / 4 : ℝ) •
          ((1 / 2 : ℝ) • third -
            (1 / 2 : ℝ) • sup modelTheory first second + 0 + 0) by
      module]
    exact bl5Positive
  have differencePositive :=
    scaledDifferencePositive.smul modelTheory 8 (by norm_num)
  have scaleEq :
      (8 : ℝ) • ((1 / 8 : ℝ) •
        (third - sup modelTheory first second)) =
      third - sup modelTheory first second := by module
  rw [scaleEq] at differencePositive
  rw [le_iff_latticeAbs_sub_eq modelTheory]
  exact differencePositive

/-- Candidate infimum obtained by negating the supremum of the negatives. -/
def inf (first second : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  -sup modelTheory (-first) (-second)

theorem inf_le_left_candidate
    (first second : DyadicBalancedHull model modelTheory) :
    inf modelTheory first second ≤ first := by
  have upper := le_sup_left_candidate modelTheory (-first) (-second)
  have negated := neg_le_neg upper
  simpa [inf] using negated

theorem inf_le_right_candidate
    (first second : DyadicBalancedHull model modelTheory) :
    inf modelTheory first second ≤ second := by
  have upper := le_sup_right_candidate modelTheory (-first) (-second)
  have negated := neg_le_neg upper
  simpa [inf] using negated

theorem le_inf_candidate
    {first second third : DyadicBalancedHull model modelTheory}
    (thirdLeFirst : third ≤ first) (thirdLeSecond : third ≤ second) :
    third ≤ inf modelTheory first second := by
  have firstNegLe : -first ≤ -third := neg_le_neg thirdLeFirst
  have secondNegLe : -second ≤ -third := neg_le_neg thirdLeSecond
  have upper := sup_le_candidate modelTheory firstNegLe secondNegLe
  have negated := neg_le_neg upper
  simpa [inf] using negated

/-- The supremum candidate is the least upper bound of the pair. -/
theorem isLUB_pair_sup (first second : DyadicBalancedHull model modelTheory) :
    IsLUB {first, second} (sup modelTheory first second) := by
  constructor
  · intro point pointMem
    rcases pointMem with pointEq | pointMem
    · subst point
      exact le_sup_left_candidate modelTheory first second
    · have pointEq : point = second := by simpa only [Set.mem_singleton_iff]
        using pointMem
      subst point
      exact le_sup_right_candidate modelTheory first second
  · intro upper upperBound
    apply sup_le_candidate modelTheory
    · exact upperBound (Set.mem_insert first {second})
    · exact upperBound (Set.mem_insert_of_mem first (Set.mem_singleton second))

/-- The infimum candidate is the greatest lower bound of the pair. -/
theorem isGLB_pair_inf (first second : DyadicBalancedHull model modelTheory) :
    IsGLB {first, second} (inf modelTheory first second) := by
  constructor
  · intro point pointMem
    rcases pointMem with pointEq | pointMem
    · subst point
      exact inf_le_left_candidate modelTheory first second
    · have pointEq : point = second := by simpa only [Set.mem_singleton_iff]
        using pointMem
      subst point
      exact inf_le_right_candidate modelTheory first second
  · intro lower lowerBound
    apply le_inf_candidate modelTheory
    · exact lowerBound (Set.mem_insert first {second})
    · exact lowerBound (Set.mem_insert_of_mem first (Set.mem_singleton second))

/-- Install the reconstructed lattice structure from the proved least-upper-
bound and greatest-lower-bound formulas. -/
noncomputable instance instLattice :
    Lattice (DyadicBalancedHull model modelTheory) :=
  Lattice.ofIsLUBofIsGLB (sup modelTheory) (inf modelTheory)
    (isLUB_pair_sup modelTheory) (isGLB_pair_inf modelTheory)

@[simp]
theorem sup_eq_candidate
    (first second : DyadicBalancedHull model modelTheory) :
    first ⊔ second = sup modelTheory first second :=
  rfl

@[simp]
theorem inf_eq_candidate
    (first second : DyadicBalancedHull model modelTheory) :
    first ⊓ second = inf modelTheory first second :=
  rfl

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
