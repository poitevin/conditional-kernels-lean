import GurarijBanachLattice.ModelTheory.ExternalFullness

/-!
# Rational Banach-lattice axioms in external semantics

This file begins the explicit rational encoding of the manuscript's
conditions `(BL1)`--`(BL5)`.  Universal formulas are regarded as
finite-inductive formulas with an empty existential block, and their
bundled validity is transferred to arbitrary external models.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace UnitDyadic

/-- A genuine dyadic presentation of the absolute value of a signed unit
dyadic. -/
def magnitude (coefficient : UnitDyadic) : UnitDyadic :=
  if 0 ≤ coefficient.value then coefficient else .neg coefficient

@[simp]
theorem value_magnitude (coefficient : UnitDyadic) :
    coefficient.magnitude.value = |coefficient.value| := by
  unfold magnitude
  split_ifs with nonnegative
  · exact (abs_of_nonneg nonnegative).symm
  · rw [value, abs_of_nonpos (le_of_not_ge nonnegative)]

end UnitDyadic

namespace BoundedUnitBall

attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Every finite-universal bundled-valid sentence is finite-inductive with
an empty existential block. -/
theorem finiteUniversalRealBanachLatticeTheory_subset_finiteInductive :
    finiteUniversalRealBanachLatticeTheory.{u} ⊆
      finiteInductiveRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  obtain ⟨arity, body, sentence_eq, sentenceValid⟩ := sentenceMem
  subst sentence
  exact ⟨arity, 0, body, rfl, sentenceValid⟩

/-- An explicit term identity valid in all bundled structures is an axiom of
the corrected finite-inductive theory. -/
theorem equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    {arity : ℕ} {left right : UnitBallTerm arity}
    (valid : IsBundledTermIdentity.{u} left right) :
    termEqualitySentence left right ∈
      finiteInductiveRealBanachLatticeTheory.{u} :=
  finiteUniversalRealBanachLatticeTheory_subset_finiteInductive
    (ExternalStructure.equalitySentence_mem_finiteUniversalRealBanachLatticeTheory
      valid)

/-- A bundled-valid universal rational zero law is an axiom of the corrected
finite-inductive theory, again via an empty existential block. -/
theorem universalQFSentence_mem_finiteInductiveRealBanachLatticeTheory
    {arity : ℕ} {body : RationalQFFormula arity}
    (valid : IsBundledUniversalQFZero.{u} body) :
    RationalFormula.universalQFSentence body ∈
      finiteInductiveRealBanachLatticeTheory.{u} :=
  finiteUniversalRealBanachLatticeTheory_subset_finiteInductive
    (ExternalStructure.universalQFSentence_mem_finiteUniversalRealBanachLatticeTheory
      valid)

/-- Genuine term for one half of a bounded term. -/
def termHalf {arity : ℕ} (term : UnitBallTerm arity) :
    UnitBallTerm arity :=
  .midpoint term .zero

/-- Genuine term for `(left - right) / 2`. -/
def termHalfDifference {arity : ℕ} (left right : UnitBallTerm arity) :
    UnitBallTerm arity :=
  .midpoint left (.neg right)

/-- Genuine term for the negative part of a bounded term. -/
def termNegativePart {arity : ℕ} (term : UnitBallTerm arity) :
    UnitBallTerm arity :=
  .midpoint (.latticeAbs term) (.neg term)

/-- Genuine term for `(left ∨ right) / 2`, using the manuscript's rescaled
supremum identity. -/
def termHalfSup {arity : ℕ} (left right : UnitBallTerm arity) :
    UnitBallTerm arity :=
  .midpoint (.midpoint left right)
    (.latticeAbs (termHalfDifference left right))

namespace TermRescaling

variable {arity : ℕ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- Evaluation of the half term. -/
theorem termHalf_eval_val (term : UnitBallTerm arity)
    (assignment : Fin arity → ClosedUnitBall E) :
    ((termHalf term).eval assignment).1 =
      (1 / 2 : ℝ) • (term.eval assignment).1 := by
  simp [termHalf]

/-- Evaluation of the half-difference term. -/
theorem termHalfDifference_eval_val (left right : UnitBallTerm arity)
    (assignment : Fin arity → ClosedUnitBall E) :
    ((termHalfDifference left right).eval assignment).1 =
      (1 / 2 : ℝ) •
        ((left.eval assignment).1 - (right.eval assignment).1) := by
  simp only [termHalfDifference, UnitBallTerm.eval,
    ClosedUnitBall.midpoint_val, ClosedUnitBall.neg_val]
  module

/-- Evaluation of the negative-part term. -/
theorem termNegativePart_eval_val (term : UnitBallTerm arity)
    (assignment : Fin arity → ClosedUnitBall E) :
    ((termNegativePart term).eval assignment).1 =
      (term.eval assignment).1⁻ := by
  let point := (term.eval assignment).1
  change (1 / 2 : ℝ) • (|point| + -point) = point⁻
  calc
    (1 / 2 : ℝ) • (|point| + -point) =
        (1 / 2 : ℝ) • (|point| - point) := by rw [sub_eq_add_neg]
    _ = (1 / 2 : ℝ) • (2 • point⁻) := by
      rw [abs_sub_eq_two_nsmul_negPart]
    _ = point⁻ := by module

/-- Evaluation of the rescaled supremum term. -/
theorem termHalfSup_eval_val (left right : UnitBallTerm arity)
    (assignment : Fin arity → ClosedUnitBall E) :
    ((termHalfSup left right).eval assignment).1 =
      (1 / 2 : ℝ) •
        ((left.eval assignment).1 ⊔ (right.eval assignment).1) := by
  let leftPoint := (left.eval assignment).1
  let rightPoint := (right.eval assignment).1
  have supIdentity :
      leftPoint ⊔ rightPoint =
        (1 / 2 : ℝ) •
          (leftPoint + rightPoint + |leftPoint - rightPoint|) := by
    simpa [sup_comm, add_comm] using
      (sup_eq_half_smul_add_add_abs_sub rightPoint leftPoint)
  change
    (1 / 2 : ℝ) •
      ((1 / 2 : ℝ) • (leftPoint + rightPoint) +
        |(1 / 2 : ℝ) • (leftPoint + -rightPoint)|) = _
  rw [latticeAbs_smul_of_nonneg (1 / 2 : ℝ) (by norm_num)]
  have difference_eq : leftPoint + -rightPoint =
      leftPoint - rightPoint := (sub_eq_add_neg _ _).symm
  rw [difference_eq]
  calc
    (1 / 2 : ℝ) •
        ((1 / 2 : ℝ) • (leftPoint + rightPoint) +
          (1 / 2 : ℝ) • |leftPoint - rightPoint|) =
        (1 / 2 : ℝ) •
          ((1 / 2 : ℝ) •
            (leftPoint + rightPoint + |leftPoint - rightPoint|)) := by
      module
    _ = (1 / 2 : ℝ) • (leftPoint ⊔ rightPoint) := by
      rw [← supIdentity]

end TermRescaling

private theorem bl5Expression_nonnegative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] (x y z : E) :
    0 ≤
      (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • (x ⊔ y) +
        ((1 / 2 : ℝ) • (z - x))⁻ +
        ((1 / 2 : ℝ) • (z - y))⁻ := by
  let xHalf := (1 / 2 : ℝ) • x
  let yHalf := (1 / 2 : ℝ) • y
  let zHalf := (1 / 2 : ℝ) • z
  let xDefect := (1 / 2 : ℝ) • (z - x)
  let yDefect := (1 / 2 : ℝ) • (z - y)
  let upper := zHalf + xDefect⁻ + yDefect⁻
  have xHalf_le_zHalf_add : xHalf ≤ zHalf + xDefect⁻ := by
    have defectBound : xHalf - zHalf ≤ xDefect⁻ := by
      calc
        xHalf - zHalf = -xDefect := by
          dsimp [xHalf, zHalf, xDefect]
          module
        _ ≤ xDefect⁻ := neg_le_negPart xDefect
    simpa only [add_comm] using
      (sub_le_iff_le_add.mp defectBound)
  have yHalf_le_zHalf_add : yHalf ≤ zHalf + yDefect⁻ := by
    have defectBound : yHalf - zHalf ≤ yDefect⁻ := by
      calc
        yHalf - zHalf = -yDefect := by
          dsimp [yHalf, zHalf, yDefect]
          module
        _ ≤ yDefect⁻ := neg_le_negPart yDefect
    simpa only [add_comm] using
      (sub_le_iff_le_add.mp defectBound)
  have xHalf_le_upper : xHalf ≤ upper := by
    calc
      xHalf ≤ zHalf + xDefect⁻ := xHalf_le_zHalf_add
      _ ≤ (zHalf + xDefect⁻) + yDefect⁻ :=
        le_add_of_nonneg_right (negPart_nonneg yDefect)
      _ = upper := rfl
  have yHalf_le_upper : yHalf ≤ upper := by
    calc
      yHalf ≤ zHalf + yDefect⁻ := yHalf_le_zHalf_add
      _ ≤ xDefect⁻ + (zHalf + yDefect⁻) :=
        le_add_of_nonneg_left (negPart_nonneg xDefect)
      _ = upper := by
        dsimp [upper]
        abel
  have halfSup_le_upper :
      (1 / 2 : ℝ) • (x ⊔ y) ≤ upper := by
    rw [smul_latticeSup_of_nonneg (1 / 2 : ℝ) (by norm_num)]
    exact sup_le xHalf_le_upper yHalf_le_upper
  calc
    0 ≤ upper - (1 / 2 : ℝ) • (x ⊔ y) :=
      sub_nonneg.mpr halfSup_le_upper
    _ = (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • (x ⊔ y) +
          ((1 / 2 : ℝ) • (z - x))⁻ +
          ((1 / 2 : ℝ) • (z - y))⁻ := by
      dsimp [upper, zHalf, xDefect, yDefect]
      abel

/-- The left side of `(BL1)`: `|αx|`. -/
def bl1LeftTerm (coefficient : UnitDyadic) : UnitBallTerm 1 :=
  .latticeAbs (coefficient.smulTerm (.variable 0))

/-- The right side of `(BL1)`: `|α| |x|`. -/
def bl1RightTerm (coefficient : UnitDyadic) : UnitBallTerm 1 :=
  coefficient.magnitude.smulTerm (.latticeAbs (.variable 0))

/-- The universal rational `(BL1)` instance for a presented unit dyadic. -/
def bl1Sentence (coefficient : UnitDyadic) : RationalFormula.Sentence :=
  termEqualitySentence (bl1LeftTerm coefficient) (bl1RightTerm coefficient)

/-- `(BL1)` holds in every bundled real Banach lattice. -/
theorem bl1_isBundledTermIdentity (coefficient : UnitDyadic) :
    IsBundledTermIdentity.{u} (bl1LeftTerm coefficient)
      (bl1RightTerm coefficient) := by
  intro model assignment
  apply Subtype.ext
  simp only [bl1LeftTerm, bl1RightTerm, Structure.evalTerm,
    UnitBallTerm.eval, ClosedUnitBall.latticeAbs_val]
  rw [UnitDyadic.smulTerm_eval_val, UnitDyadic.smulTerm_eval_val,
    latticeAbs_smul_real]
  simp only [UnitDyadic.value_magnitude]
  norm_cast

/-- Every dyadic instance of `(BL1)` is present in the corrected theory. -/
theorem bl1Sentence_mem_finiteInductiveRealBanachLatticeTheory
    (coefficient : UnitDyadic) :
    bl1Sentence coefficient ∈
      finiteInductiveRealBanachLatticeTheory.{u} := by
  exact equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    (bl1_isBundledTermIdentity coefficient)

/-- A term is syntactically declared nonnegative by the equation `|v| = v`.
This is the positivity convention used in `(BL2)`, `(BL4)`, and `(BL5)`. -/
def nonnegativeSentence {arity : ℕ} (term : UnitBallTerm arity) :
    RationalFormula.Sentence :=
  termEqualitySentence (.latticeAbs term) term

/-- The positive term in `(BL2)`, namely `(|x| + |y|) / 2`. -/
def bl2Term : UnitBallTerm 2 :=
  .midpoint (.latticeAbs (.variable 0)) (.latticeAbs (.variable 1))

/-- The universal rational `(BL2)` sentence. -/
def bl2Sentence : RationalFormula.Sentence :=
  nonnegativeSentence bl2Term

/-- `(BL2)` holds in every bundled real Banach lattice. -/
theorem bl2_isBundledTermIdentity :
    IsBundledTermIdentity.{u} (.latticeAbs bl2Term) bl2Term := by
  intro model assignment
  apply Subtype.ext
  simp only [bl2Term, Structure.evalTerm, UnitBallTerm.eval,
    ClosedUnitBall.latticeAbs_val, ClosedUnitBall.midpoint_val]
  rw [abs_of_nonneg]
  positivity

/-- `(BL2)` is present in the corrected finite-inductive theory. -/
theorem bl2Sentence_mem_finiteInductiveRealBanachLatticeTheory :
    bl2Sentence ∈ finiteInductiveRealBanachLatticeTheory.{u} := by
  exact equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    bl2_isBundledTermIdentity

/-- The norm-invariance half of `(BL3)`, encoded as zero discrepancy between
`‖x‖` and `‖|x|‖`. -/
def bl3NormFormula : RationalQFFormula 1 :=
  qfEqualityFormula (.norm (.variable 0))
    (.norm (.latticeAbs (.variable 0)))

/-- The rescaled norm-monotonicity half of `(BL3)`.  Its zero set states
`(1/2) ‖x‖ ≤ ‖(|x| + |y|)/2‖`, equivalently
`‖x‖ ≤ ‖|x| + |y|‖`. -/
def bl3MonotonicityFormula : RationalQFFormula 2 :=
  .affine₂ 0 (1 / 2) (-1) (.norm (.variable 0)) (.norm bl2Term)

/-- Universal sentence for the norm-invariance half of `(BL3)`. -/
def bl3NormSentence : RationalFormula.Sentence :=
  RationalFormula.universalQFSentence bl3NormFormula

/-- Universal sentence for the rescaled monotonicity half of `(BL3)`. -/
def bl3MonotonicitySentence : RationalFormula.Sentence :=
  RationalFormula.universalQFSentence bl3MonotonicityFormula

/-- The norm-discrepancy formula in `(BL3)` vanishes in every bundled real
Banach lattice. -/
theorem bl3Norm_isBundledUniversalQFZero :
    IsBundledUniversalQFZero.{u} bl3NormFormula := by
  intro model assignment
  have formulasEqual :
      model.evalFormula (RationalQFFormula.norm (.variable 0)) assignment =
        model.evalFormula
          (RationalQFFormula.norm (.latticeAbs (.variable 0)))
          assignment := by
    apply Subtype.ext
    simp [Structure.evalFormula, RationalQFFormula.eval,
      normTruthValue, ClosedUnitBall.normPredicate, norm_latticeAbs_eq]
  have externalZero :=
    (ExternalStructure.evalQF_qfEqualityFormula_eq_zero_iff
      (model := ExternalStructure.ofBundled model)
      (RationalQFFormula.norm (.variable 0))
      (RationalQFFormula.norm (.latticeAbs (.variable 0))) assignment).2
        (by
          rw [ExternalStructure.evalQF_ofBundled,
            ExternalStructure.evalQF_ofBundled]
          exact formulasEqual)
  rwa [ExternalStructure.evalQF_ofBundled] at externalZero

/-- The rescaled norm-monotonicity formula in `(BL3)` vanishes in every
bundled real Banach lattice. -/
theorem bl3Monotonicity_isBundledUniversalQFZero :
    IsBundledUniversalQFZero.{u} bl3MonotonicityFormula := by
  intro model assignment
  have sumNonnegative :
      0 ≤ |(assignment 0).1| + |(assignment 1).1| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have absLeSum :
      |(assignment 0).1| ≤
        |(assignment 0).1| + |(assignment 1).1| :=
    le_add_of_nonneg_right (abs_nonneg _)
  have normLe :
      ‖(assignment 0).1‖ ≤
        ‖|(assignment 0).1| + |(assignment 1).1|‖ := by
    rw [← norm_latticeAbs_eq (assignment 0).1]
    apply norm_le_norm_of_abs_le_abs
    rw [abs_abs, abs_of_nonneg sumNonnegative]
    exact absLeSum
  have scaledNormLe :
      (1 / 2 : ℝ) * ‖(assignment 0).1‖ ≤
        ‖(1 / 2 : ℝ) •
          (|(assignment 0).1| + |(assignment 1).1|)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith
  apply Subtype.ext
  simp only [bl3MonotonicityFormula, Structure.evalFormula,
    RationalQFFormula.eval, UnitBallTerm.eval, normTruthValue_val, bl2Term,
    ClosedUnitBall.midpoint_val, ClosedUnitBall.latticeAbs_val,
    Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
  rw [clampTruthValue_val, clampTruthValue_val]
  norm_num
  simpa only [smul_add] using scaledNormLe

/-- The norm-invariance half of `(BL3)` is in the corrected theory. -/
theorem bl3NormSentence_mem_finiteInductiveRealBanachLatticeTheory :
    bl3NormSentence ∈ finiteInductiveRealBanachLatticeTheory.{u} :=
  universalQFSentence_mem_finiteInductiveRealBanachLatticeTheory
    bl3Norm_isBundledUniversalQFZero

/-- The rescaled monotonicity half of `(BL3)` is in the corrected theory. -/
theorem bl3MonotonicitySentence_mem_finiteInductiveRealBanachLatticeTheory :
    bl3MonotonicitySentence ∈
      finiteInductiveRealBanachLatticeTheory.{u} :=
  universalQFSentence_mem_finiteInductiveRealBanachLatticeTheory
    bl3Monotonicity_isBundledUniversalQFZero

/-- The positive-part term in `(BL4)`, namely
`x⁺ = (|x| + x) / 2`. -/
def bl4Term : UnitBallTerm 1 :=
  .midpoint (.latticeAbs (.variable 0)) (.variable 0)

/-- The universal rational `(BL4)` sentence `|x⁺| = x⁺`. -/
def bl4Sentence : RationalFormula.Sentence :=
  nonnegativeSentence bl4Term

/-- `(BL4)` holds in every bundled real Banach lattice. -/
theorem bl4_isBundledTermIdentity :
    IsBundledTermIdentity.{u} (.latticeAbs bl4Term) bl4Term := by
  intro model assignment
  apply Subtype.ext
  simp only [bl4Term, Structure.evalTerm, UnitBallTerm.eval,
    ClosedUnitBall.latticeAbs_val, ClosedUnitBall.midpoint_val]
  rw [abs_of_nonneg]
  exact smul_nonneg (by norm_num)
    ((neg_le_iff_add_nonneg).mp (neg_le_abs (assignment 0).1))

/-- `(BL4)` is present in the corrected finite-inductive theory. -/
theorem bl4Sentence_mem_finiteInductiveRealBanachLatticeTheory :
    bl4Sentence ∈ finiteInductiveRealBanachLatticeTheory.{u} := by
  exact equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    bl4_isBundledTermIdentity

/-- The `z/2` summand in `(BL5)`. -/
def bl5HalfZTerm : UnitBallTerm 3 :=
  termHalf (.variable 2)

/-- The rescaled supremum `(x ∨ y)/2` in `(BL5)`. -/
def bl5HalfSupTerm : UnitBallTerm 3 :=
  termHalfSup (.variable 0) (.variable 1)

/-- The negative-part summand `((z - x)/2)⁻` in `(BL5)`. -/
def bl5XDefectNegativeTerm : UnitBallTerm 3 :=
  termNegativePart (termHalfDifference (.variable 2) (.variable 0))

/-- The negative-part summand `((z - y)/2)⁻` in `(BL5)`. -/
def bl5YDefectNegativeTerm : UnitBallTerm 3 :=
  termNegativePart (termHalfDifference (.variable 2) (.variable 1))

/-- A genuine unit-ball term for one quarter of the `(BL5)` expression.
The extra factor `1/4` is the explicit rescaling needed to add its four
unit-ball summands. -/
def bl5Term : UnitBallTerm 3 :=
  .midpoint
    (.midpoint bl5HalfZTerm (.neg bl5HalfSupTerm))
    (.midpoint bl5XDefectNegativeTerm bl5YDefectNegativeTerm)

/-- Exact bundled evaluation of the rescaled `(BL5)` term. -/
theorem bl5Term_eval_val {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E]
    (assignment : Fin 3 → ClosedUnitBall E) :
    (bl5Term.eval assignment).1 =
      (1 / 4 : ℝ) •
        ((1 / 2 : ℝ) • (assignment 2).1 -
          (1 / 2 : ℝ) • ((assignment 0).1 ⊔ (assignment 1).1) +
          ((1 / 2 : ℝ) • ((assignment 2).1 - (assignment 0).1))⁻ +
          ((1 / 2 : ℝ) • ((assignment 2).1 - (assignment 1).1))⁻) := by
  unfold bl5Term bl5HalfZTerm bl5HalfSupTerm
    bl5XDefectNegativeTerm bl5YDefectNegativeTerm
  simp only [UnitBallTerm.eval, ClosedUnitBall.midpoint_val,
    ClosedUnitBall.neg_val]
  rw [TermRescaling.termHalf_eval_val,
    TermRescaling.termHalfSup_eval_val,
    TermRescaling.termNegativePart_eval_val,
    TermRescaling.termNegativePart_eval_val,
    TermRescaling.termHalfDifference_eval_val,
    TermRescaling.termHalfDifference_eval_val]
  simp only [UnitBallTerm.eval]
  module

/-- Universal rational `(BL5)` sentence, using the explicit factor-`1/4`
rescaling in `bl5Term`. -/
def bl5Sentence : RationalFormula.Sentence :=
  nonnegativeSentence bl5Term

/-- `(BL5)` holds in every bundled real Banach lattice. -/
theorem bl5_isBundledTermIdentity :
    IsBundledTermIdentity.{u} (.latticeAbs bl5Term) bl5Term := by
  intro model assignment
  apply Subtype.ext
  simp only [Structure.evalTerm, UnitBallTerm.eval,
    ClosedUnitBall.latticeAbs_val]
  rw [abs_of_nonneg]
  rw [bl5Term_eval_val]
  exact smul_nonneg (by norm_num)
    (bl5Expression_nonnegative (assignment 0).1 (assignment 1).1
      (assignment 2).1)

/-- `(BL5)` is present in the corrected finite-inductive theory. -/
theorem bl5Sentence_mem_finiteInductiveRealBanachLatticeTheory :
    bl5Sentence ∈ finiteInductiveRealBanachLatticeTheory.{u} := by
  exact equalitySentence_mem_finiteInductiveRealBanachLatticeTheory
    bl5_isBundledTermIdentity

/-- The explicit rational universal lattice-axiom theory: all dyadic
instances of `(BL1)`, the positivity axioms `(BL2)`, `(BL4)`, `(BL5)`, and
the two norm clauses of `(BL3)`. -/
def rationalLatticeAxiomTheory : Theory :=
  {sentence |
    (∃ coefficient : UnitDyadic, sentence = bl1Sentence coefficient) ∨
      sentence = bl2Sentence ∨
      sentence = bl3NormSentence ∨
      sentence = bl3MonotonicitySentence ∨
      sentence = bl4Sentence ∨
      sentence = bl5Sentence}

/-- Every explicit rational lattice axiom belongs to the corrected semantic
finite-inductive theory. -/
theorem rationalLatticeAxiomTheory_subset_finiteInductive :
    rationalLatticeAxiomTheory ⊆
      finiteInductiveRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  rcases sentenceMem with
    ⟨coefficient, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact bl1Sentence_mem_finiteInductiveRealBanachLatticeTheory coefficient
  · exact bl2Sentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact bl3NormSentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact bl3MonotonicitySentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact bl4Sentence_mem_finiteInductiveRealBanachLatticeTheory
  · exact bl5Sentence_mem_finiteInductiveRealBanachLatticeTheory

/-- The explicit lattice axioms are genuinely finite universal
quantifier-free sentences; no existential quantifier is hidden in this
subtheory. -/
theorem rationalLatticeAxiomTheory_isFiniteUniversalQFTheory :
    IsFiniteUniversalQFTheory rationalLatticeAxiomTheory := by
  intro sentence sentenceMem
  rcases sentenceMem with
    ⟨coefficient, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,
      termEqualityFormula (bl1LeftTerm coefficient)
        (bl1RightTerm coefficient), rfl⟩
  · exact ⟨2, termEqualityFormula (.latticeAbs bl2Term) bl2Term, rfl⟩
  · exact ⟨1, bl3NormFormula, rfl⟩
  · exact ⟨2, bl3MonotonicityFormula, rfl⟩
  · exact ⟨1, termEqualityFormula (.latticeAbs bl4Term) bl4Term, rfl⟩
  · exact ⟨3, termEqualityFormula (.latticeAbs bl5Term) bl5Term, rfl⟩

/-- The explicit rational lattice-axiom theory is preserved by all
constructed unit-ball directed colimits. -/
theorem rationalLatticeAxiomTheory_closedUnderUnitBallDirectedColimits :
    IsClosedUnderUnitBallDirectedColimits.{u} rationalLatticeAxiomTheory :=
  isClosedUnderUnitBallDirectedColimits_of_finiteUniversalQF
    rationalLatticeAxiomTheory_isFiniteUniversalQFTheory

/-- Every bundled real Banach lattice models the explicitly listed rational
lattice theory. -/
theorem Structure.isModel_rationalLatticeAxiomTheory
    (model : Structure.{u}) :
    model.IsModel rationalLatticeAxiomTheory := by
  intro sentence sentenceMem
  exact model.isModel_finiteInductiveRealBanachLatticeTheory sentence
    (rationalLatticeAxiomTheory_subset_finiteInductive sentenceMem)

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- Every model of the corrected theory is in particular a model of the
finite-universal fragment, so all previously extracted affine laws apply. -/
theorem isModel_finiteUniversal_of_isModel_finiteInductive
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u}) :
    model.IsModel finiteUniversalRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  exact modelTheory sentence
    (finiteUniversalRealBanachLatticeTheory_subset_finiteInductive sentenceMem)

/-- Every external model of the corrected theory satisfies the explicit
rational lattice-axiom subtheory. -/
theorem isModel_rationalLatticeAxiomTheory_of_isModel_finiteInductive
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u}) :
    model.IsModel rationalLatticeAxiomTheory := by
  intro sentence sentenceMem
  exact modelTheory sentence
    (rationalLatticeAxiomTheory_subset_finiteInductive sentenceMem)

/-- Pointwise external form of `(BL1)`. -/
theorem latticeAbs_dyadicSmul
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u})
    (coefficient : UnitDyadic) (point : model.Carrier) :
    model.evalTerm (bl1LeftTerm coefficient) (fun _ => point) =
      model.evalTerm (bl1RightTerm coefficient) (fun _ => point) := by
  exact evalTerm_eq_of_isBundledIdentity
    (isModel_finiteUniversal_of_isModel_finiteInductive modelTheory)
    (bl1_isBundledTermIdentity coefficient) (fun _ => point)

/-- Intrinsic positivity of the `(BL2)` average in every external model of
the corrected theory. -/
theorem latticeAbs_bl2Term_eq
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u})
    (left right : model.Carrier) :
    model.latticeAbs
        (model.midpoint (model.latticeAbs left) (model.latticeAbs right)) =
      model.midpoint (model.latticeAbs left) (model.latticeAbs right) := by
  simpa only [bl2Term, evalTerm] using
    (evalTerm_eq_of_isBundledIdentity
      (isModel_finiteUniversal_of_isModel_finiteInductive modelTheory)
      bl2_isBundledTermIdentity ![left, right])

/-- Pointwise norm invariance from the first half of `(BL3)`. -/
theorem normPredicate_latticeAbs_bl3
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u})
    (point : model.Carrier) :
    model.normPredicate (model.latticeAbs point) =
      model.normPredicate point := by
  exact normPredicate_latticeAbs
    (isModel_finiteUniversal_of_isModel_finiteInductive modelTheory) point

/-- Pointwise rescaled norm monotonicity from the second half of `(BL3)`. -/
theorem half_normPredicate_le_normPredicate_midpoint_latticeAbs
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u})
    (left right : model.Carrier) :
    (1 / 2 : ℝ) * (model.normPredicate left : ℝ) ≤
      (model.normPredicate
        (model.midpoint (model.latticeAbs left)
          (model.latticeAbs right)) : ℝ) := by
  have formulaZero := evalQF_eq_zero_of_isBundledUniversalQFZero
    (isModel_finiteUniversal_of_isModel_finiteInductive modelTheory)
    bl3Monotonicity_isBundledUniversalQFZero ![left, right]
  have realZero := congrArg Subtype.val formulaZero
  simp only [bl3MonotonicityFormula, evalQF, evalTerm,
    Matrix.cons_val_zero, Matrix.cons_val_one, bl2Term,
    Rat.cast_zero, Rat.cast_one, Rat.cast_neg,
    clampTruthValue_val] at realZero
  norm_num at realZero
  exact realZero

/-- Intrinsic positivity of the `(BL4)` positive-part term in every external
model of the corrected theory. -/
theorem latticeAbs_bl4Term_eq
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u})
    (point : model.Carrier) :
    model.latticeAbs
        (model.midpoint (model.latticeAbs point) point) =
      model.midpoint (model.latticeAbs point) point := by
  simpa only [bl4Term, evalTerm] using
    (evalTerm_eq_of_isBundledIdentity
      (isModel_finiteUniversal_of_isModel_finiteInductive modelTheory)
      bl4_isBundledTermIdentity (fun _ => point))

/-- Intrinsic positivity of the explicitly rescaled `(BL5)` term in every
external model of the corrected theory. -/
theorem latticeAbs_bl5Term_eq
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteInductiveRealBanachLatticeTheory.{u})
    (assignment : Fin 3 → model.Carrier) :
    model.latticeAbs (model.evalTerm bl5Term assignment) =
      model.evalTerm bl5Term assignment := by
  simpa only [evalTerm] using
    (evalTerm_eq_of_isBundledIdentity
      (isModel_finiteUniversal_of_isModel_finiteInductive modelTheory)
      bl5_isBundledTermIdentity assignment)

end ExternalStructure

end BoundedUnitBall

end

end GurarijBanachLattice
