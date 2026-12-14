import GurarijBanachLattice.Foundations.LatticeEmbedding
import Mathlib.Tactic.DeriveEncodable

/-!
# Terms in the five-symbol unit-ball language

The function symbols of the manuscript's bounded language are zero,
negation, midpoint, and lattice absolute value; the norm is a predicate, not
a term constructor.  This file gives the genuine term syntax, its evaluation
on scaled closed unit balls, a recursive Lipschitz constant, and naturality
under lattice-isometric linear embeddings.
-/

namespace GurarijBanachLattice

noncomputable section

/-- Terms in the functional part of the bounded Banach-lattice language. -/
inductive UnitBallTerm (n : ℕ) where
  | variable (i : Fin n)
  | zero
  | neg (term : UnitBallTerm n)
  | midpoint (left right : UnitBallTerm n)
  | latticeAbs (term : UnitBallTerm n)
  deriving DecidableEq, Encodable

namespace UnitBallTerm

variable {n : ℕ}

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- Evaluation of a genuine bounded-language term. -/
@[simp]
def eval (assignment : Fin n → ClosedUnitBall E) :
    UnitBallTerm n → ClosedUnitBall E
  | .variable i => assignment i
  | .zero => ClosedUnitBall.zero
  | .neg term => ClosedUnitBall.neg (term.eval assignment)
  | .midpoint left right =>
      ClosedUnitBall.midpoint (left.eval assignment) (right.eval assignment)
  | .latticeAbs term => ClosedUnitBall.latticeAbs (term.eval assignment)

/-- Genuine unit-ball terms cannot amplify a uniform norm bound on their
inputs.  This records a structural limitation of the zero/negation/midpoint/
absolute-value language, independently of the ambient unit-ball bound. -/
theorem norm_eval_val_le (term : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) {radius : ℝ}
    (radiusNonnegative : 0 ≤ radius)
    (assignmentBound : ∀ i, ‖(assignment i).1‖ ≤ radius) :
    ‖(term.eval assignment).1‖ ≤ radius := by
  induction term with
  | «variable» i => exact assignmentBound i
  | zero => simpa using radiusNonnegative
  | neg term induction =>
      simpa only [eval, ClosedUnitBall.neg_val, norm_neg] using induction
  | midpoint left right leftInduction rightInduction =>
      simp only [eval, ClosedUnitBall.midpoint_val, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        (1 / 2 : ℝ) *
            ‖(left.eval assignment).1 + (right.eval assignment).1‖ ≤
            (1 / 2 : ℝ) *
              (‖(left.eval assignment).1‖ +
                ‖(right.eval assignment).1‖) := by
          gcongr
          exact norm_add_le _ _
        _ ≤ radius := by linarith
  | latticeAbs term induction =>
      simpa only [eval, ClosedUnitBall.latticeAbs_val,
        norm_latticeAbs_eq] using induction

/-- Consequently, a target whose norm exceeds the input radius remains a
definite distance from every genuine unit-ball term value. -/
theorem norm_target_sub_eval_val_ge (term : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) {radius : ℝ}
    (radiusNonnegative : 0 ≤ radius)
    (assignmentBound : ∀ i, ‖(assignment i).1‖ ≤ radius)
    (target : E) :
    ‖target‖ - radius ≤ ‖target - (term.eval assignment).1‖ := by
  have termBound := term.norm_eval_val_le assignment radiusNonnegative
    assignmentBound
  have triangleBound :
      ‖target‖ ≤
        ‖target - (term.eval assignment).1‖ +
          ‖(term.eval assignment).1‖ := by
    calc
      ‖target‖ =
          ‖(target - (term.eval assignment).1) +
            (term.eval assignment).1‖ := by rw [sub_add_cancel]
      _ ≤ ‖target - (term.eval assignment).1‖ +
          ‖(term.eval assignment).1‖ := norm_add_le _ _
  linarith

/-- The product-metric Lipschitz constant computed from the primitive
moduli of the bounded language. -/
@[simp]
def lipschitzBound : UnitBallTerm n → NNReal
  | .variable _ => 1
  | .zero => 0
  | .neg term => term.lipschitzBound
  | .midpoint left right =>
      (left.lipschitzBound + right.lipschitzBound) / 2
  | .latticeAbs term => term.lipschitzBound

/-- The recursive constant gives an explicit product-metric estimate. -/
theorem eval_dist_le (term : UnitBallTerm n)
    (leftAssignment rightAssignment : Fin n → ClosedUnitBall E) :
    dist (term.eval leftAssignment) (term.eval rightAssignment) ≤
      term.lipschitzBound * dist leftAssignment rightAssignment := by
  induction term with
  | «variable» i =>
      simpa only [eval, lipschitzBound, NNReal.coe_one, one_mul] using
        dist_le_pi_dist leftAssignment rightAssignment i
  | zero => simp
  | neg term induction =>
      rw [eval, eval, ClosedUnitBall.neg_isometry.dist_eq]
      exact induction
  | midpoint left right leftInduction rightInduction =>
      calc
        dist (ClosedUnitBall.midpoint (left.eval leftAssignment)
              (right.eval leftAssignment))
            (ClosedUnitBall.midpoint (left.eval rightAssignment)
              (right.eval rightAssignment)) ≤
            (dist (left.eval leftAssignment) (left.eval rightAssignment) +
              dist (right.eval leftAssignment) (right.eval rightAssignment)) /
                2 :=
          ClosedUnitBall.midpoint_dist_le _ _ _ _
        _ ≤ (left.lipschitzBound * dist leftAssignment rightAssignment +
              right.lipschitzBound * dist leftAssignment rightAssignment) /
                2 := by
          gcongr
        _ = ((left.lipschitzBound + right.lipschitzBound) / 2 : NNReal) *
              dist leftAssignment rightAssignment := by
          push_cast
          ring
  | latticeAbs term induction =>
      calc
        dist (ClosedUnitBall.latticeAbs (term.eval leftAssignment))
            (ClosedUnitBall.latticeAbs (term.eval rightAssignment)) ≤
            dist (term.eval leftAssignment) (term.eval rightAssignment) := by
          simpa only [NNReal.coe_one, one_mul] using
            ClosedUnitBall.latticeAbs_lipschitz.dist_le_mul
              (term.eval leftAssignment) (term.eval rightAssignment)
        _ ≤ term.lipschitzBound * dist leftAssignment rightAssignment :=
          induction

theorem eval_lipschitz (term : UnitBallTerm n) :
    LipschitzWith term.lipschitzBound
      (term.eval :
        (Fin n → ClosedUnitBall E) → ClosedUnitBall E) :=
  LipschitzWith.of_dist_le_mul term.eval_dist_le

theorem eval_uniformContinuous (term : UnitBallTerm n) :
    UniformContinuous
      (term.eval :
        (Fin n → ClosedUnitBall E) → ClosedUnitBall E) :=
  term.eval_lipschitz.uniformContinuous

variable {F : Type*}
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [Lattice F]
  [RealBanachLattice F]

/-- Genuine unit-ball terms commute with any lattice-linear map equipped
with a restriction to the closed unit balls.  Norm preservation is not
needed for this algebraic naturality statement. -/
theorem eval_map_of_val (term : UnitBallTerm n) (f : LatticeLinearMap E F)
    (ballMap : ClosedUnitBall E → ClosedUnitBall F)
    (ballMap_val : ∀ point, (ballMap point).1 = f point.1)
    (assignment : Fin n → ClosedUnitBall E) :
    ballMap (term.eval assignment) =
      term.eval (fun i => ballMap (assignment i)) := by
  induction term with
  | «variable» i => rfl
  | zero =>
      apply Subtype.ext
      simp only [eval, ClosedUnitBall.zero_val, ballMap_val, f.map_zero]
  | neg term induction =>
      apply Subtype.ext
      have induction_val :
          f (term.eval assignment).1 =
            (term.eval (fun i => ballMap (assignment i))).1 := by
        rw [← ballMap_val]
        exact congrArg Subtype.val induction
      simp only [eval, ClosedUnitBall.neg_val, ballMap_val, f.map_neg]
      rw [induction_val]
  | midpoint left right leftInduction rightInduction =>
      apply Subtype.ext
      have leftInduction_val :
          f (left.eval assignment).1 =
            (left.eval (fun i => ballMap (assignment i))).1 := by
        rw [← ballMap_val]
        exact congrArg Subtype.val leftInduction
      have rightInduction_val :
          f (right.eval assignment).1 =
            (right.eval (fun i => ballMap (assignment i))).1 := by
        rw [← ballMap_val]
        exact congrArg Subtype.val rightInduction
      simp only [eval, ClosedUnitBall.midpoint_val, ballMap_val, f.map_smul,
        f.map_add]
      rw [leftInduction_val, rightInduction_val]
  | latticeAbs term induction =>
      apply Subtype.ext
      have induction_val :
          f (term.eval assignment).1 =
            (term.eval (fun i => ballMap (assignment i))).1 := by
        rw [← ballMap_val]
        exact congrArg Subtype.val induction
      simp only [eval, ClosedUnitBall.latticeAbs_val, ballMap_val,
        f.map_latticeAbs]
      rw [induction_val]

/-- Genuine unit-ball terms commute with the induced map of every
lattice-isometric linear embedding. -/
theorem eval_map (term : UnitBallTerm n) (f : LatticeLinearIsometry E F)
    (assignment : Fin n → ClosedUnitBall E) :
    f.unitBallMap (term.eval assignment) =
      term.eval (fun i => f.unitBallMap (assignment i)) := by
  induction term with
  | «variable» i => rfl
  | zero => exact f.unitBallMap_zero
  | neg term induction =>
      simp only [eval, f.unitBallMap_neg, induction]
  | midpoint left right leftInduction rightInduction =>
      simp only [eval, f.unitBallMap_midpoint, leftInduction, rightInduction]
  | latticeAbs term induction =>
      simp only [eval, f.unitBallMap_latticeAbs, induction]

end UnitBallTerm

end

end GurarijBanachLattice
