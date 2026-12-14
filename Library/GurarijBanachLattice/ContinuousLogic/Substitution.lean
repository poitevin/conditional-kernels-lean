import GurarijBanachLattice.ContinuousLogic.QuantifierFreeDistortion
import GurarijBanachLattice.Foundations.DyadicLatticeTerm

/-!
# Substitution in bounded lattice terms and quantifier-free formulas

Finite-dimensional recovery from an arbitrary generating tuple pulls the
atom-listed formula inventory back along terms approximating the atoms.  This
file implements that syntactic substitution and proves its exact semantics.
-/

namespace GurarijBanachLattice

noncomputable section

namespace UnitBallTerm

/-- Simultaneously replace every variable of a genuine unit-ball term by a
genuine term in a new finite tuple of variables. -/
@[simp]
def substitute {n m : ℕ} (replacement : Fin n → UnitBallTerm m) :
    UnitBallTerm n → UnitBallTerm m
  | .variable i => replacement i
  | .zero => .zero
  | .neg term => .neg (term.substitute replacement)
  | .midpoint left right =>
      .midpoint (left.substitute replacement) (right.substitute replacement)
  | .latticeAbs term => .latticeAbs (term.substitute replacement)

variable {n m : ℕ}
variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- Evaluation commutes exactly with simultaneous term substitution. -/
theorem eval_substitute (term : UnitBallTerm n)
    (replacement : Fin n → UnitBallTerm m)
    (assignment : Fin m → ClosedUnitBall E) :
    (term.substitute replacement).eval assignment =
      term.eval (fun i => (replacement i).eval assignment) := by
  induction term with
  | «variable» i => rfl
  | zero => rfl
  | neg term induction => simp only [substitute, eval, induction]
  | midpoint left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]
  | latticeAbs term induction => simp only [substitute, eval, induction]

/-- Substitution by variables is the identity on genuine terms. -/
theorem substitute_variables (term : UnitBallTerm n) :
    term.substitute (fun i => .variable i) = term := by
  induction term <;> simp_all

/-- Consecutive substitutions compose syntactically. -/
theorem substitute_substitute {k : ℕ} (term : UnitBallTerm n)
    (first : Fin n → UnitBallTerm m) (second : Fin m → UnitBallTerm k) :
    (term.substitute first).substitute second =
      term.substitute (fun i => (first i).substitute second) := by
  induction term <;> simp_all

end UnitBallTerm

namespace NumericalDyadicLatticeTerm

/-- Regard a genuine unit-ball term as an unscaled numerical dyadic lattice
expression.  Midpoint becomes multiplication by the dyadic coefficient
`1 / 2`. -/
@[simp]
def ofUnitBallTerm {n : ℕ} :
    UnitBallTerm n → NumericalDyadicLatticeTerm n
  | .variable i => .variable i
  | .zero => .zero
  | .neg term => .neg (ofUnitBallTerm term)
  | .midpoint left right =>
      .smul ⟨1, 1⟩ (.add (ofUnitBallTerm left) (ofUnitBallTerm right))
  | .latticeAbs term => .latticeAbs (ofUnitBallTerm term)

variable {n m : ℕ}
variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- Passing a genuine term to numerical dyadic syntax preserves its ambient
value exactly. -/
theorem ofUnitBallTerm_eval (term : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    (ofUnitBallTerm term).eval (fun i => (assignment i).1) =
      (term.eval assignment).1 := by
  induction term with
  | «variable» i => rfl
  | zero => rfl
  | neg term induction => simp only [ofUnitBallTerm, eval, induction,
      UnitBallTerm.eval, ClosedUnitBall.neg_val]
  | midpoint left right leftInduction rightInduction =>
      simp only [ofUnitBallTerm, eval, leftInduction, rightInduction,
        UnitBallTerm.eval, ClosedUnitBall.midpoint_val,
        DyadicCoefficient.value]
      norm_num
  | latticeAbs term induction =>
      simp only [ofUnitBallTerm, eval, induction, UnitBallTerm.eval,
        ClosedUnitBall.latticeAbs_val]

/-- Simultaneously substitute numerical dyadic expressions for all variables
of another numerical dyadic expression. -/
@[simp]
def substitute (replacement : Fin n → NumericalDyadicLatticeTerm m) :
    NumericalDyadicLatticeTerm n → NumericalDyadicLatticeTerm m
  | .variable i => replacement i
  | .zero => .zero
  | .neg term => .neg (term.substitute replacement)
  | .add left right =>
      .add (left.substitute replacement) (right.substitute replacement)
  | .smul coefficient term =>
      .smul coefficient (term.substitute replacement)
  | .latticeSup left right =>
      .latticeSup (left.substitute replacement) (right.substitute replacement)
  | .latticeInf left right =>
      .latticeInf (left.substitute replacement) (right.substitute replacement)
  | .latticeAbs term => .latticeAbs (term.substitute replacement)

omit [RealBanachLattice E] in
/-- Ambient evaluation commutes with numerical dyadic substitution. -/
theorem eval_substitute (expression : NumericalDyadicLatticeTerm n)
    (replacement : Fin n → NumericalDyadicLatticeTerm m)
    (assignment : Fin m → E) :
    (expression.substitute replacement).eval assignment =
      expression.eval (fun i => (replacement i).eval assignment) := by
  induction expression with
  | «variable» i => rfl
  | zero => rfl
  | neg expression induction => simp only [substitute, eval, induction]
  | add left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]
  | smul coefficient expression induction =>
      simp only [substitute, eval, induction]
  | latticeSup left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]
  | latticeInf left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]
  | latticeAbs expression induction => simp only [substitute, eval, induction]

end NumericalDyadicLatticeTerm

namespace RationalQFFormula

/-- Pull a quantifier-free formula back by simultaneous substitution in all
of its norm-atom terms. -/
@[simp]
def substitute {n m : ℕ} (replacement : Fin n → UnitBallTerm m) :
    RationalQFFormula n → RationalQFFormula m
  | .norm term => .norm (term.substitute replacement)
  | .constant value => .constant value
  | .affine₂ bias first second left right =>
      .affine₂ bias first second
        (left.substitute replacement) (right.substitute replacement)
  | .min left right =>
      .min (left.substitute replacement) (right.substitute replacement)
  | .max left right =>
      .max (left.substitute replacement) (right.substitute replacement)

variable {n m : ℕ}
variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- Formula evaluation commutes exactly with substitution. -/
theorem eval_substitute (formula : RationalQFFormula n)
    (replacement : Fin n → UnitBallTerm m)
    (assignment : Fin m → ClosedUnitBall E) :
    (formula.substitute replacement).eval assignment =
      formula.eval (fun i => (replacement i).eval assignment) := by
  induction formula with
  | norm term =>
      apply Subtype.ext
      simp only [substitute, eval, normTruthValue_val,
        UnitBallTerm.eval_substitute]
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [substitute, eval, leftInduction, rightInduction]

/-- Real-valued formula semantics also commute with substitution. -/
theorem realEval_substitute (formula : RationalQFFormula n)
    (replacement : Fin n → UnitBallTerm m)
    (assignment : Fin m → ClosedUnitBall E) :
    (formula.substitute replacement).realEval assignment =
      formula.realEval (fun i => (replacement i).eval assignment) := by
  exact congrArg Subtype.val (formula.eval_substitute replacement assignment)

/-- Substitution by variables is the identity on formulas. -/
theorem substitute_variables (formula : RationalQFFormula n) :
    formula.substitute (fun i => .variable i) = formula := by
  induction formula <;> simp_all [UnitBallTerm.substitute_variables]

/-- Consecutive substitutions compose syntactically. -/
theorem substitute_substitute {k : ℕ} (formula : RationalQFFormula n)
    (first : Fin n → UnitBallTerm m) (second : Fin m → UnitBallTerm k) :
    (formula.substitute first).substitute second =
      formula.substitute (fun i => (first i).substitute second) := by
  induction formula <;>
    simp_all [UnitBallTerm.substitute_substitute]

/-- Pull back a finite formula inventory along a finite tuple of terms. -/
def pullbackFamily (replacement : Fin n → UnitBallTerm m)
    (formulas : Finset (RationalQFFormula n)) :
    Finset (RationalQFFormula m) :=
  formulas.image fun formula => formula.substitute replacement

theorem substitute_mem_pullbackFamily
    (replacement : Fin n → UnitBallTerm m)
    (formulas : Finset (RationalQFFormula n)) {formula}
    (formulaMem : formula ∈ formulas) :
    formula.substitute replacement ∈ pullbackFamily replacement formulas := by
  exact Finset.mem_image.mpr ⟨formula, formulaMem, rfl⟩

end RationalQFFormula

end

end GurarijBanachLattice
