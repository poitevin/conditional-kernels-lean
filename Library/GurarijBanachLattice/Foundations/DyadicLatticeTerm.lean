import GurarijBanachLattice.Foundations.DyadicTerm

/-!
# Rescaling dyadic lattice expressions

Dyadic lattice expressions are convenient unbounded syntax.  This file
constructs, recursively, a genuine five-symbol unit-ball term and an inverse
power-of-two scale.  Its main theorem identifies the constructed term with
the scaled ambient expression on every unit-ball assignment.
-/

namespace GurarijBanachLattice

noncomputable section

/-- Vector-lattice expressions whose scalar nodes carry a concrete bounded
dyadic coefficient.  Arbitrary signed dyadic linear combinations can still
be assembled using addition. -/
inductive DyadicLatticeTerm (n : ℕ) where
  | variable (i : Fin n)
  | zero
  | neg (term : DyadicLatticeTerm n)
  | add (left right : DyadicLatticeTerm n)
  | smul (coefficient : UnitDyadic) (term : DyadicLatticeTerm n)
  | latticeSup (left right : DyadicLatticeTerm n)
  | latticeInf (left right : DyadicLatticeTerm n)
  | latticeAbs (term : DyadicLatticeTerm n)
  deriving DecidableEq

namespace DyadicLatticeTerm

variable {n : ℕ}

/-- Ambient evaluation of a dyadic lattice expression. -/
@[simp]
def eval {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (assignment : Fin n → E) : DyadicLatticeTerm n → E
  | .variable i => assignment i
  | .zero => 0
  | .neg term => -term.eval assignment
  | .add left right => left.eval assignment + right.eval assignment
  | .smul coefficient term =>
      (coefficient.value : ℝ) • term.eval assignment
  | .latticeSup left right => left.eval assignment ⊔ right.eval assignment
  | .latticeInf left right => left.eval assignment ⊓ right.eval assignment
  | .latticeAbs term => |term.eval assignment|

/-- A genuine unit-ball term together with the inverse-power-of-two exponent
at which it represents an ambient expression. -/
structure Rescaling (n : ℕ) where
  exponent : ℕ
  term : UnitBallTerm n
  deriving DecidableEq

namespace Rescaling

/-- Further scale a genuine term by `2⁻ˢ`. -/
def scaleTerm (steps : ℕ) (term : UnitBallTerm n) : UnitBallTerm n :=
  (UnitDyadic.invTwoPow steps).smulTerm term

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

theorem scaleTerm_eval_val (steps : ℕ) (term : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((scaleTerm steps term).eval assignment).1 =
      (1 / 2 : ℝ) ^ steps • (term.eval assignment).1 := by
  rw [scaleTerm, UnitDyadic.smulTerm_eval_val, UnitDyadic.value_invTwoPow]
  push_cast
  rfl

omit [Lattice E] [RealBanachLattice E] in
theorem invTwoPow_smul_invTwoPow (a b : ℕ) (x : E) :
    (1 / 2 : ℝ) ^ a • ((1 / 2 : ℝ) ^ b • x) =
      (1 / 2 : ℝ) ^ (a + b) • x := by
  rw [smul_smul, pow_add]

end Rescaling

namespace UnitBallTerm

/-- A genuine term denoting one half of the supremum of two term values. -/
def halfSup (left right : UnitBallTerm n) : UnitBallTerm n :=
  .midpoint (.midpoint left right)
    (.latticeAbs (.midpoint right (.neg left)))

/-- A genuine term denoting one half of the infimum of two term values. -/
def halfInf (left right : UnitBallTerm n) : UnitBallTerm n :=
  .midpoint (.midpoint left right)
    (.neg (.latticeAbs (.midpoint right (.neg left))))

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

theorem halfSup_eval_val (left right : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((halfSup left right).eval assignment).1 =
      (1 / 2 : ℝ) •
        ((left.eval assignment).1 ⊔ (right.eval assignment).1) := by
  simp only [halfSup, GurarijBanachLattice.UnitBallTerm.eval,
    ClosedUnitBall.midpoint_val,
    ClosedUnitBall.latticeAbs_val, ClosedUnitBall.neg_val]
  rw [sup_eq_half_smul_add_add_abs_sub]
  rw [show (right.eval assignment).1 + -(left.eval assignment).1 =
      (right.eval assignment).1 - (left.eval assignment).1 by module]
  rw [latticeAbs_smul_of_nonneg (1 / 2 : ℝ) (by norm_num)]
  module

theorem halfInf_eval_val (left right : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((halfInf left right).eval assignment).1 =
      (1 / 2 : ℝ) •
        ((left.eval assignment).1 ⊓ (right.eval assignment).1) := by
  simp only [halfInf, GurarijBanachLattice.UnitBallTerm.eval,
    ClosedUnitBall.midpoint_val,
    ClosedUnitBall.latticeAbs_val, ClosedUnitBall.neg_val]
  rw [inf_eq_half_smul_add_sub_abs_sub]
  rw [show (right.eval assignment).1 + -(left.eval assignment).1 =
      (right.eval assignment).1 - (left.eval assignment).1 by module]
  rw [latticeAbs_smul_of_nonneg (1 / 2 : ℝ) (by norm_num)]
  module

end UnitBallTerm

/-- Recursively choose a sufficiently small inverse power of two and a
genuine bounded-language term.  Binary nodes first align the two recursive
scales at the sum of their exponents; midpoint contributes one further
factor of two. -/
@[simp]
def rescale : DyadicLatticeTerm n → Rescaling n
  | .variable i => ⟨0, .variable i⟩
  | .zero => ⟨0, .zero⟩
  | .neg term =>
      let scaled := term.rescale
      ⟨scaled.exponent, .neg scaled.term⟩
  | .add left right =>
      let leftScaled := left.rescale
      let rightScaled := right.rescale
      ⟨leftScaled.exponent + rightScaled.exponent + 1,
        .midpoint
          (Rescaling.scaleTerm rightScaled.exponent leftScaled.term)
          (Rescaling.scaleTerm leftScaled.exponent rightScaled.term)⟩
  | .smul coefficient term =>
      let scaled := term.rescale
      ⟨scaled.exponent, coefficient.smulTerm scaled.term⟩
  | .latticeSup left right =>
      let leftScaled := left.rescale
      let rightScaled := right.rescale
      ⟨leftScaled.exponent + rightScaled.exponent + 1,
        UnitBallTerm.halfSup
          (Rescaling.scaleTerm rightScaled.exponent leftScaled.term)
          (Rescaling.scaleTerm leftScaled.exponent rightScaled.term)⟩
  | .latticeInf left right =>
      let leftScaled := left.rescale
      let rightScaled := right.rescale
      ⟨leftScaled.exponent + rightScaled.exponent + 1,
        UnitBallTerm.halfInf
          (Rescaling.scaleTerm rightScaled.exponent leftScaled.term)
          (Rescaling.scaleTerm leftScaled.exponent rightScaled.term)⟩
  | .latticeAbs term =>
      let scaled := term.rescale
      ⟨scaled.exponent, .latticeAbs scaled.term⟩

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- The recursive construction represents the original expression after the
recorded positive inverse-power-of-two rescaling. -/
theorem rescale_eval_val (expression : DyadicLatticeTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((expression.rescale.term).eval assignment).1 =
      (1 / 2 : ℝ) ^ expression.rescale.exponent •
        expression.eval (fun i => (assignment i).1) := by
  induction expression with
  | «variable» i => simp
  | zero => simp
  | neg expression induction =>
      simp only [rescale, UnitBallTerm.eval, ClosedUnitBall.neg_val, eval,
        induction]
      module
  | add left right leftInduction rightInduction =>
      simp only [rescale, UnitBallTerm.eval, ClosedUnitBall.midpoint_val,
        Rescaling.scaleTerm_eval_val, leftInduction, rightInduction, eval]
      simp only [Rescaling.invTwoPow_smul_invTwoPow]
      rw [Nat.add_comm right.rescale.exponent left.rescale.exponent]
      simp only [pow_add, pow_one]
      module
  | smul coefficient expression induction =>
      simp only [rescale, UnitDyadic.smulTerm_eval_val, induction, eval]
      module
  | latticeSup left right leftInduction rightInduction =>
      simp only [rescale, UnitBallTerm.halfSup_eval_val,
        Rescaling.scaleTerm_eval_val, leftInduction, rightInduction, eval]
      simp only [Rescaling.invTwoPow_smul_invTwoPow]
      rw [Nat.add_comm right.rescale.exponent left.rescale.exponent]
      rw [← smul_latticeSup_of_nonneg
        ((1 / 2 : ℝ) ^ (left.rescale.exponent + right.rescale.exponent))
        (by positivity)]
      simp only [pow_add, pow_one]
      module
  | latticeInf left right leftInduction rightInduction =>
      simp only [rescale, UnitBallTerm.halfInf_eval_val,
        Rescaling.scaleTerm_eval_val, leftInduction, rightInduction, eval]
      simp only [Rescaling.invTwoPow_smul_invTwoPow]
      rw [Nat.add_comm right.rescale.exponent left.rescale.exponent]
      rw [← smul_latticeInf_of_nonneg
        ((1 / 2 : ℝ) ^ (left.rescale.exponent + right.rescale.exponent))
        (by positivity)]
      simp only [pow_add, pow_one]
      module
  | latticeAbs expression induction =>
      simp only [rescale, UnitBallTerm.eval, ClosedUnitBall.latticeAbs_val,
        induction, eval]
      rw [latticeAbs_smul_of_nonneg]
      positivity

/-- Repeat an expression a natural number of times using addition. -/
@[simp]
def natMultiple : ℕ → DyadicLatticeTerm n → DyadicLatticeTerm n
  | 0, _ => .zero
  | multiplicity + 1, expression =>
      .add expression (natMultiple multiplicity expression)

/-- Multiply an expression by an integer using repeated addition and
negation. -/
@[simp]
def intMultiple : ℤ → DyadicLatticeTerm n → DyadicLatticeTerm n
  | .ofNat multiplicity, expression => natMultiple multiplicity expression
  | .negSucc multiplicity, expression =>
      .neg (natMultiple (multiplicity + 1) expression)

/-- Expand an unrestricted numerical dyadic scalar multiplication into an
inverse power of two followed by an integer multiple. -/
def coefficientMultiple (coefficient : DyadicCoefficient)
    (expression : DyadicLatticeTerm n) : DyadicLatticeTerm n :=
  .smul (UnitDyadic.invTwoPow coefficient.exponent)
    (intMultiple coefficient.numerator expression)

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [Lattice F]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] in
/-- Repeated-addition syntax evaluates as natural scalar multiplication. -/
theorem natMultiple_eval (multiplicity : ℕ)
    (expression : DyadicLatticeTerm n) (assignment : Fin n → F) :
    (natMultiple multiplicity expression).eval assignment =
      (multiplicity : ℝ) • expression.eval assignment := by
  induction multiplicity with
  | zero => simp
  | succ multiplicity induction =>
      simp only [natMultiple, eval, induction, Nat.cast_add, Nat.cast_one]
      module

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] in
/-- Integer-multiple syntax evaluates as real scalar multiplication by the
integer. -/
theorem intMultiple_eval (multiplicity : ℤ)
    (expression : DyadicLatticeTerm n) (assignment : Fin n → F) :
    (intMultiple multiplicity expression).eval assignment =
      (multiplicity : ℝ) • expression.eval assignment := by
  cases multiplicity with
  | ofNat multiplicity =>
      simp only [intMultiple, natMultiple_eval]
      rfl
  | negSucc multiplicity =>
      simp only [intMultiple, eval, natMultiple_eval]
      push_cast
      module

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] in
/-- The unrestricted coefficient expansion has exactly its advertised
dyadic scalar value. -/
theorem coefficientMultiple_eval (coefficient : DyadicCoefficient)
    (expression : DyadicLatticeTerm n) (assignment : Fin n → F) :
    (coefficientMultiple coefficient expression).eval assignment =
      (coefficient.value : ℝ) • expression.eval assignment := by
  rw [coefficientMultiple, eval, UnitDyadic.value_invTwoPow,
    intMultiple_eval]
  simp only [DyadicCoefficient.value]
  push_cast
  rw [smul_smul]
  congr 1
  rw [one_div_pow]
  field_simp

end DyadicLatticeTerm

/-- The same ambient expression language with scalar coefficients given by
arbitrary integer-over-power-of-two presentations. -/
inductive NumericalDyadicLatticeTerm (n : ℕ) where
  | variable (i : Fin n)
  | zero
  | neg (term : NumericalDyadicLatticeTerm n)
  | add (left right : NumericalDyadicLatticeTerm n)
  | smul (coefficient : DyadicCoefficient)
      (term : NumericalDyadicLatticeTerm n)
  | latticeSup (left right : NumericalDyadicLatticeTerm n)
  | latticeInf (left right : NumericalDyadicLatticeTerm n)
  | latticeAbs (term : NumericalDyadicLatticeTerm n)
  deriving DecidableEq

namespace NumericalDyadicLatticeTerm

variable {n : ℕ}

/-- Ambient evaluation of a numerically presented dyadic expression. -/
@[simp]
def eval {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (assignment : Fin n → E) : NumericalDyadicLatticeTerm n → E
  | .variable i => assignment i
  | .zero => 0
  | .neg term => -term.eval assignment
  | .add left right => left.eval assignment + right.eval assignment
  | .smul coefficient term =>
      (coefficient.value : ℝ) • term.eval assignment
  | .latticeSup left right => left.eval assignment ⊔ right.eval assignment
  | .latticeInf left right => left.eval assignment ⊓ right.eval assignment
  | .latticeAbs term => |term.eval assignment|

/-- Normalize every numerical coefficient into generated dyadic syntax. -/
@[simp]
def toGenerated : NumericalDyadicLatticeTerm n → DyadicLatticeTerm n
  | .variable i => .variable i
  | .zero => .zero
  | .neg term => .neg term.toGenerated
  | .add left right => .add left.toGenerated right.toGenerated
  | .smul coefficient term =>
      DyadicLatticeTerm.coefficientMultiple coefficient term.toGenerated
  | .latticeSup left right =>
      .latticeSup left.toGenerated right.toGenerated
  | .latticeInf left right =>
      .latticeInf left.toGenerated right.toGenerated
  | .latticeAbs term => .latticeAbs term.toGenerated

/-- Coefficient normalization preserves the ambient expression value. -/
theorem toGenerated_eval {E : Type*} [AddCommGroup E] [Module ℝ E] [Lattice E]
    (expression : NumericalDyadicLatticeTerm n) (assignment : Fin n → E) :
    expression.toGenerated.eval assignment = expression.eval assignment := by
  induction expression with
  | «variable» i => simp
  | zero => simp
  | neg expression induction => simp [induction]
  | add left right leftInduction rightInduction =>
      simp [leftInduction, rightInduction]
  | smul coefficient expression induction =>
      simp [DyadicLatticeTerm.coefficientMultiple_eval, induction]
  | latticeSup left right leftInduction rightInduction =>
      simp [leftInduction, rightInduction]
  | latticeInf left right leftInduction rightInduction =>
      simp [leftInduction, rightInduction]
  | latticeAbs expression induction => simp [induction]

/-- Rescale a numerically presented expression after normalizing all of its
coefficients into the genuine generated syntax. -/
def rescale (expression : NumericalDyadicLatticeTerm n) :
    DyadicLatticeTerm.Rescaling n :=
  expression.toGenerated.rescale

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- Every numerically presented dyadic expression admits the exact
inverse-power-of-two translation into a genuine unit-ball term. -/
theorem rescale_eval_val (expression : NumericalDyadicLatticeTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((expression.rescale.term).eval assignment).1 =
      (1 / 2 : ℝ) ^ expression.rescale.exponent •
        expression.eval (fun i => (assignment i).1) := by
  rw [rescale, DyadicLatticeTerm.rescale_eval_val,
    expression.toGenerated_eval]

end NumericalDyadicLatticeTerm

/-- Vector-lattice expressions whose scalar nodes carry arbitrary real
coefficients.  This small language is used for the real offset parameters
that occur before the later dyadic approximation step. -/
inductive NumericalRealLatticeTerm (n : ℕ) where
  | variable (i : Fin n)
  | zero
  | neg (term : NumericalRealLatticeTerm n)
  | add (left right : NumericalRealLatticeTerm n)
  | smul (coefficient : ℝ) (term : NumericalRealLatticeTerm n)
  | latticeSup (left right : NumericalRealLatticeTerm n)
  | latticeInf (left right : NumericalRealLatticeTerm n)
  | latticeAbs (term : NumericalRealLatticeTerm n)

namespace NumericalRealLatticeTerm

variable {n : ℕ}

/-- Ambient evaluation of a numerical real lattice expression. -/
@[simp]
def eval {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (assignment : Fin n → E) : NumericalRealLatticeTerm n → E
  | .variable i => assignment i
  | .zero => 0
  | .neg term => -term.eval assignment
  | .add left right => left.eval assignment + right.eval assignment
  | .smul coefficient term => coefficient • term.eval assignment
  | .latticeSup left right => left.eval assignment ⊔ right.eval assignment
  | .latticeInf left right => left.eval assignment ⊓ right.eval assignment
  | .latticeAbs term => |term.eval assignment|

/-- Difference syntax for arbitrary-real-coefficient lattice expressions. -/
def sub (left right : NumericalRealLatticeTerm n) :
    NumericalRealLatticeTerm n :=
  .add left (.neg right)

@[simp]
theorem eval_sub {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (left right : NumericalRealLatticeTerm n) (assignment : Fin n → E) :
    (left.sub right).eval assignment =
      left.eval assignment - right.eval assignment := by
  simp only [sub, eval, sub_eq_add_neg]

/-- Sum a finite list of arbitrary-real lattice expressions. -/
def listSum : List (NumericalRealLatticeTerm n) →
    NumericalRealLatticeTerm n
  | [] => .zero
  | term :: terms => .add term (listSum terms)

@[simp]
theorem eval_listSum {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (terms : List (NumericalRealLatticeTerm n)) (assignment : Fin n → E) :
    (listSum terms).eval assignment =
      (terms.map fun term => term.eval assignment).sum := by
  induction terms with
  | nil => rfl
  | cons term terms induction =>
      simp only [listSum, eval, List.map_cons, List.sum_cons, induction]

/-- The arbitrary-real expression `∑ j, |x_j|` used as the order unit of the
vector lattice generated by a finite tuple. -/
def orderUnit (n : ℕ) : NumericalRealLatticeTerm n :=
  listSum (Finset.univ.toList.map fun coordinate : Fin n =>
    .latticeAbs (.variable coordinate))

@[simp]
theorem eval_orderUnit {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (assignment : Fin n → E) :
    (orderUnit n).eval assignment = ∑ coordinate, |assignment coordinate| := by
  classical
  rw [orderUnit, eval_listSum]
  simp only [List.map_map]
  rw [← List.sum_toFinset _ (Finset.nodup_toList Finset.univ)]
  simp

/-- Regard a dyadic-coefficient expression as a real-coefficient one. -/
@[simp]
def ofDyadic : NumericalDyadicLatticeTerm n → NumericalRealLatticeTerm n
  | .variable i => .variable i
  | .zero => .zero
  | .neg term => .neg (ofDyadic term)
  | .add left right => .add (ofDyadic left) (ofDyadic right)
  | .smul coefficient term =>
      .smul (coefficient.value : ℝ) (ofDyadic term)
  | .latticeSup left right =>
      .latticeSup (ofDyadic left) (ofDyadic right)
  | .latticeInf left right =>
      .latticeInf (ofDyadic left) (ofDyadic right)
  | .latticeAbs term => .latticeAbs (ofDyadic term)

/-- Passing from dyadic to real coefficient syntax preserves evaluation. -/
@[simp]
theorem ofDyadic_eval {E : Type*} [AddCommGroup E] [SMul ℝ E] [Lattice E]
    (term : NumericalDyadicLatticeTerm n) (assignment : Fin n → E) :
    (ofDyadic term).eval assignment = term.eval assignment := by
  induction term with
  | «variable» i => rfl
  | zero => rfl
  | neg term induction =>
      simp only [ofDyadic, eval, NumericalDyadicLatticeTerm.eval, induction]
  | add left right leftInduction rightInduction =>
      simp only [ofDyadic, eval, NumericalDyadicLatticeTerm.eval,
        leftInduction, rightInduction]
  | smul coefficient term induction =>
      simp only [ofDyadic, eval, NumericalDyadicLatticeTerm.eval, induction]
  | latticeSup left right leftInduction rightInduction =>
      simp only [ofDyadic, eval, NumericalDyadicLatticeTerm.eval,
        leftInduction, rightInduction]
  | latticeInf left right leftInduction rightInduction =>
      simp only [ofDyadic, eval, NumericalDyadicLatticeTerm.eval,
        leftInduction, rightInduction]
  | latticeAbs term induction =>
      simp only [ofDyadic, eval, NumericalDyadicLatticeTerm.eval, induction]

end NumericalRealLatticeTerm

end
end GurarijBanachLattice
