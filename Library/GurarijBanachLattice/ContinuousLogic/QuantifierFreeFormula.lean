import GurarijBanachLattice.Foundations.UnitBallTerm
import Mathlib.Data.Rat.Encodable

/-!
# A countable quantifier-free fragment

This file begins the continuous-logic layer with formulas over the genuine
five-symbol unit-ball terms.  Atomic formulas apply the norm predicate to a
term.  Rational constants, rational clipped-affine binary gates, minimum,
and maximum form an explicitly encodable family of bounded connectives.

The connective choice is adapted from
`norm_formula/lean/NormFormula/ContinuousLogic/CountableSyntax.lean`; this
project keeps only the quantifier-free, single-sorted fragment needed at the
current milestone.
-/

namespace GurarijBanachLattice

noncomputable section

/-- The bounded truth-value interval of continuous logic. -/
abbrev TruthValue := Set.Icc (0 : ℝ) 1

/-- Clamp a real number to the bounded truth-value interval. -/
def clampTruthValue (value : ℝ) : TruthValue :=
  ⟨max 0 (min 1 value),
    le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

@[simp]
theorem clampTruthValue_val (value : ℝ) :
    (clampTruthValue value : ℝ) = max 0 (min 1 value) :=
  rfl

/-- Clamping does not enlarge absolute differences. -/
theorem abs_clampTruthValue_sub_le (left right : ℝ) :
    |(clampTruthValue left : ℝ) - (clampTruthValue right : ℝ)| ≤
      |left - right| := by
  calc
    |max 0 (min 1 left) - max 0 (min 1 right)| ≤
        max |(0 : ℝ) - 0| |min 1 left - min 1 right| :=
      abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 left - min 1 right| := by simp
    _ ≤ max |(1 : ℝ) - 1| |left - right| :=
      abs_min_sub_min_le_max _ _ _ _
    _ = |left - right| := by simp

/-- The minimum of two bounded truth values. -/
def minTruthValue (left right : TruthValue) : TruthValue :=
  ⟨min left.1 right.1,
    le_min left.2.1 right.2.1,
    (min_le_left _ _).trans left.2.2⟩

@[simp]
theorem minTruthValue_val (left right : TruthValue) :
    (minTruthValue left right : ℝ) = min left right :=
  rfl

/-- The maximum of two bounded truth values. -/
def maxTruthValue (left right : TruthValue) : TruthValue :=
  ⟨max left.1 right.1,
    left.2.1.trans (le_max_left _ _),
    max_le left.2.2 right.2.2⟩

@[simp]
theorem maxTruthValue_val (left right : TruthValue) :
    (maxTruthValue left right : ℝ) = max left right :=
  rfl

/-- The norm predicate, bundled with its unit-interval bounds. -/
def normTruthValue {E : Type*} [NormedAddCommGroup E]
    (point : ClosedUnitBall E) : TruthValue :=
  ⟨ClosedUnitBall.normPredicate point,
    ClosedUnitBall.normPredicate_nonneg point,
    ClosedUnitBall.normPredicate_le_one point⟩

@[simp]
theorem normTruthValue_val {E : Type*} [NormedAddCommGroup E]
    (point : ClosedUnitBall E) :
    (normTruthValue point : ℝ) = ‖point.1‖ :=
  rfl

/-- The nonnegative real magnitude of a rational coefficient, used in
formula Lipschitz bounds. -/
def rationalCoefficientBound (coefficient : ℚ) : NNReal :=
  ⟨|(coefficient : ℝ)|, abs_nonneg _⟩

@[simp]
theorem rationalCoefficientBound_coe (coefficient : ℚ) :
    (rationalCoefficientBound coefficient : ℝ) = |(coefficient : ℝ)| :=
  rfl

/-- An explicitly countable quantifier-free formula fragment over `n`
unit-ball variables. -/
inductive RationalQFFormula (n : ℕ) where
  | norm (term : UnitBallTerm n)
  | constant (value : ℚ)
  | affine₂ (bias first second : ℚ)
      (left right : RationalQFFormula n)
  | min (left right : RationalQFFormula n)
  | max (left right : RationalQFFormula n)
  deriving DecidableEq, Encodable

namespace RationalQFFormula

variable {n : ℕ}

/-- Evaluation in a real Banach lattice.  Clipping at every rational affine
gate keeps all formula values in the truth-value interval by construction. -/
@[simp]
def eval {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [Lattice E]
    [RealBanachLattice E]
    (assignment : Fin n → ClosedUnitBall E) :
    RationalQFFormula n → TruthValue
  | .norm term => normTruthValue (term.eval assignment)
  | .constant value => clampTruthValue value
  | .affine₂ bias first second left right =>
      clampTruthValue
        ((bias : ℝ) + (first : ℝ) * (left.eval assignment : ℝ) +
          (second : ℝ) * (right.eval assignment : ℝ))
  | .min left right =>
      minTruthValue (left.eval assignment) (right.eval assignment)
  | .max left right =>
      maxTruthValue (left.eval assignment) (right.eval assignment)

/-- Real-valued notation for formula evaluation. -/
def realEval {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [Lattice E]
    [RealBanachLattice E]
    (formula : RationalQFFormula n)
    (assignment : Fin n → ClosedUnitBall E) : ℝ :=
  formula.eval assignment

/-- A recursive product-metric Lipschitz bound for formula evaluation. -/
@[simp]
def lipschitzBound : RationalQFFormula n → NNReal
  | .norm term => 2 * term.lipschitzBound
  | .constant _ => 0
  | .affine₂ _ first second left right =>
      rationalCoefficientBound first * left.lipschitzBound +
        rationalCoefficientBound second * right.lipschitzBound
  | .min left right => left.lipschitzBound + right.lipschitzBound
  | .max left right => left.lipschitzBound + right.lipschitzBound

/-- Fixed-arity rational quantifier-free formulas form a countable type. -/
noncomputable instance (n : ℕ) : Countable (RationalQFFormula n) :=
  Encodable.countable

end RationalQFFormula

end

end GurarijBanachLattice
