import Nakano.ContinuousLogic.BanachLatticeNorm

/-!
# Order and lattice structure on the separated closed-ball union

This file reconstructs positivity and order from the literal lattice schemes.
The logical absolute-value, infimum, and supremum operations are not treated as
an already existing lattice: their algebraic laws are first recovered on the
metric-separated rational normed space.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic
open BanachLatticeTheory

namespace BanachLatticeTheory.ClosedBallModel

universe u

/-- A descended scalar multiple can be computed in any certified output ball;
no comparison with the implementation's selected scalar radius is needed. -/
theorem separatedSmul_ballToSeparatedDirectedPoint_any
    (A : ClosedBallModel.{u}) (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    q • A.ballToSeparatedDirectedPoint n x =
      A.ballToSeparatedDirectedPoint m (A.ballSmul q n m h x) := by
  let selected := scalarRadius q n
  let target := selected + m
  let hselected : selected ≤ target := (PNat.lt_add_right selected m).le
  let hm : m ≤ target := (PNat.lt_add_left m selected).le
  have htarget : q.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((target : ℕ) : ℚ≥0) :=
    h.trans (by exact_mod_cast hm)
  change A.separatedSmul q (A.ballToSeparatedDirectedPoint n x) = _
  calc
    A.separatedSmul q (A.ballToSeparatedDirectedPoint n x) =
        A.ballToSeparatedDirectedPoint target
          (A.ballSmul q n target htarget x) :=
      A.separatedSmul_ballToSeparatedDirectedPoint q n target
        hselected htarget x
    _ = A.ballToSeparatedDirectedPoint target
          (A.inclusion hm (A.ballSmul q n m h x)) := by
      rw [A.inclusion_ballSmul q h hm]
    _ = A.ballToSeparatedDirectedPoint m (A.ballSmul q n m h x) :=
      A.ballToSeparatedDirectedPoint_inclusion hm _

@[simp]
theorem separatedAbs_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (n : BallRadius) (x : A.model.Carrier n) :
    A.separatedAbs (A.ballToSeparatedDirectedPoint n x) =
      A.ballToSeparatedDirectedPoint n (A.ballAbs n x) :=
  rfl

@[simp]
theorem separatedInf_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    A.separatedInf (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) =
      A.ballToSeparatedDirectedPoint (n + n) (A.ballInf n x y) := by
  let h : n ≤ n + n := (PNat.lt_add_right n n).le
  rw [ballToSeparatedDirectedPoint, ballToSeparatedDirectedPoint,
    A.separatedInf_toSeparatedDirectedPoint,
    A.toSeparatedDirectedPoint_directedInf_eq
      ⟨n, x⟩ ⟨n, y⟩ (n + n) le_rfl]
  change A.toSeparatedDirectedPoint
      ⟨(n + n) + (n + n),
        A.ballInf (n + n) (A.inclusion h x) (A.inclusion h y)⟩ =
    A.toSeparatedDirectedPoint ⟨n + n, A.ballInf n x y⟩
  rw [← A.inclusion_ballInf h]
  exact A.toSeparatedDirectedPoint_inclusion (add_le_add h h)
    (A.ballInf n x y)

@[simp]
theorem separatedSup_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    A.separatedSup (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) =
      A.ballToSeparatedDirectedPoint (n + n) (A.ballSup n x y) := by
  let h : n ≤ n + n := (PNat.lt_add_right n n).le
  rw [ballToSeparatedDirectedPoint, ballToSeparatedDirectedPoint,
    A.separatedSup_toSeparatedDirectedPoint,
    A.toSeparatedDirectedPoint_directedSup_eq
      ⟨n, x⟩ ⟨n, y⟩ (n + n) le_rfl]
  change A.toSeparatedDirectedPoint
      ⟨(n + n) + (n + n),
        A.ballSup (n + n) (A.inclusion h x) (A.inclusion h y)⟩ =
    A.toSeparatedDirectedPoint ⟨n + n, A.ballSup n x y⟩
  rw [← A.inclusion_ballSup h]
  exact A.toSeparatedDirectedPoint_inclusion (add_le_add h h)
    (A.ballSup n x y)

@[simp]
theorem separatedNeg_eq_neg (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : A.separatedNeg x = -x :=
  rfl

@[simp]
theorem realize_abs_eq_ballAbs (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.abs term).realize A.model.toPrestructure assignment =
      A.ballAbs n (term.realize A.model.toPrestructure assignment) := by
  rfl

@[simp]
theorem realize_inf_eq_ballInf (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.inf left right).realize
        A.model.toPrestructure assignment =
      A.ballInf n (left.realize A.model.toPrestructure assignment)
        (right.realize A.model.toPrestructure assignment) := by
  unfold ballInf BanachLatticeTerm.inf
  simp only [Term.realize]
  apply congrArg
  funext i
  fin_cases i <;> rfl

@[simp]
theorem realize_sup_eq_ballSup (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.sup left right).realize
        A.model.toPrestructure assignment =
      A.ballSup n (left.realize A.model.toPrestructure assignment)
        (right.realize A.model.toPrestructure assignment) := by
  unfold ballSup BanachLatticeTerm.sup
  simp only [Term.realize]
  apply congrArg
  funext i
  fin_cases i <;> rfl

/-- Embedding the realization of a scalar term agrees with the reconstructed
rational scalar operation. -/
@[simp]
theorem ballToSeparatedDirectedPoint_realize_smul
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    (q : ℚ) {n m : BallRadius}
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint m
        ((BanachLatticeTerm.smul q n m h term).realize
          A.model.toPrestructure assignment) =
      q • A.ballToSeparatedDirectedPoint n
        (term.realize A.model.toPrestructure assignment) := by
  rw [A.realize_smul_eq_ballSmul]
  exact (A.separatedSmul_ballToSeparatedDirectedPoint_any q n m h _).symm

@[simp]
theorem ballToSeparatedDirectedPoint_realize_add
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (n + n)
        ((BanachLatticeTerm.add left right).realize
          A.model.toPrestructure assignment) =
      A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment) +
        A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment) := by
  rw [A.realize_add_eq_ballAdd]
  exact (A.separatedAdd_ballToSeparatedDirectedPoint n _ _).symm

@[simp]
theorem ballToSeparatedDirectedPoint_realize_neg
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.neg term).realize
          A.model.toPrestructure assignment) =
      -A.ballToSeparatedDirectedPoint n
        (term.realize A.model.toPrestructure assignment) := by
  rfl

@[simp]
theorem ballToSeparatedDirectedPoint_realize_sub
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (n + n)
        ((BanachLatticeTerm.sub left right).realize
          A.model.toPrestructure assignment) =
      A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment) -
        A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment) := by
  rw [BanachLatticeTerm.sub,
    A.ballToSeparatedDirectedPoint_realize_add,
    A.ballToSeparatedDirectedPoint_realize_neg]
  rfl

@[simp]
theorem ballToSeparatedDirectedPoint_realize_abs
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.abs term).realize
          A.model.toPrestructure assignment) =
      A.separatedAbs (A.ballToSeparatedDirectedPoint n
        (term.realize A.model.toPrestructure assignment)) := by
  rw [A.realize_abs_eq_ballAbs]
  exact (A.separatedAbs_ballToSeparatedDirectedPoint n _).symm

@[simp]
theorem ballToSeparatedDirectedPoint_realize_inf
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (n + n)
        ((BanachLatticeTerm.inf left right).realize
          A.model.toPrestructure assignment) =
      A.separatedInf
        (A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment))
        (A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment)) := by
  rw [A.realize_inf_eq_ballInf]
  exact (A.separatedInf_ballToSeparatedDirectedPoint n _ _).symm

@[simp]
theorem ballToSeparatedDirectedPoint_realize_sup
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (n + n)
        ((BanachLatticeTerm.sup left right).realize
          A.model.toPrestructure assignment) =
      A.separatedSup
        (A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment))
        (A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment)) := by
  rw [A.realize_sup_eq_ballSup]
  exact (A.separatedSup_ballToSeparatedDirectedPoint n _ _).symm

@[simp]
theorem ballToSeparatedDirectedPoint_realize_inclusion
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n m : BallRadius} (h : n ≤ m)
    (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint m
        ((BanachLatticeTerm.inclusion h term).realize
          A.model.toPrestructure assignment) =
      A.ballToSeparatedDirectedPoint n
        (term.realize A.model.toPrestructure assignment) := by
  rw [A.realize_inclusion_eq_inclusion]
  exact A.ballToSeparatedDirectedPoint_inclusion h _

@[simp]
theorem ballToSeparatedDirectedPoint_realize_zero
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    (n : BallRadius) (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.zero n).realize
          A.model.toPrestructure assignment) = 0 := by
  rw [A.realize_zero_eq_ballZero]
  exact A.ballToSeparatedDirectedPoint_ballZero n

@[simp]
theorem ballToSeparatedDirectedPoint_realize_half
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term :
      Term banachLatticeSignature context (n + n))
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.half term).realize
          A.model.toPrestructure assignment) =
      (1 / 2 : ℚ) • A.ballToSeparatedDirectedPoint (n + n)
        (term.realize A.model.toPrestructure assignment) := by
  rw [BanachLatticeTerm.half,
    A.ballToSeparatedDirectedPoint_realize_smul]

@[simp]
theorem ballToSeparatedDirectedPoint_realize_halve
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.halve term).realize
          A.model.toPrestructure assignment) =
      (1 / 2 : ℚ) • A.ballToSeparatedDirectedPoint n
        (term.realize A.model.toPrestructure assignment) := by
  rw [BanachLatticeTerm.halve,
    A.ballToSeparatedDirectedPoint_realize_half,
    A.ballToSeparatedDirectedPoint_realize_inclusion]

/-- Embedding a literal iterated-sum term gives the corresponding finite sum
in the reconstructed additive group. -/
theorem ballToSeparatedDirectedPoint_realize_iteratedSum
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (k : ℕ)
    (terms : Fin (k + 1) → Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (BanachLatticeTerm.sumRadius k n)
        ((BanachLatticeTerm.iteratedSum k terms).realize
          A.model.toPrestructure assignment) =
      ∑ i, A.ballToSeparatedDirectedPoint n
        ((terms i).realize A.model.toPrestructure assignment) := by
  induction k with
  | zero => simp [BanachLatticeTerm.iteratedSum]
  | succ k induction =>
      change A.ballToSeparatedDirectedPoint
          (BanachLatticeTerm.sumRadius k n +
            BanachLatticeTerm.sumRadius k n)
          ((BanachLatticeTerm.add
            (BanachLatticeTerm.iteratedSum k
              (fun i ↦ terms i.castSucc))
            (BanachLatticeTerm.inclusion
              (BanachLatticeTerm.le_sumRadius k n)
              (terms (Fin.last (k + 1))))).realize
            A.model.toPrestructure assignment) = _
      rw [
        A.ballToSeparatedDirectedPoint_realize_add, induction,
        A.ballToSeparatedDirectedPoint_realize_inclusion]
      exact (Fin.sum_univ_castSucc
        (f := fun i : Fin (k + 2) ↦
          A.ballToSeparatedDirectedPoint n
            ((terms i).realize A.model.toPrestructure assignment))).symm

/-- Algebraic positive part formed from the descended absolute-value
operation before the order has been installed. -/
def separatedPositivePart (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : A.SeparatedDirectedPoint :=
  (1 / 2 : ℚ) • (A.separatedAbs x + x)

/-- Algebraic negative part formed from the descended absolute-value
operation before the order has been installed. -/
def separatedNegativePart (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : A.SeparatedDirectedPoint :=
  (1 / 2 : ℚ) • (A.separatedAbs x - x)

/-- Absolute-value presentation of binary supremum before the order has been
installed. -/
def separatedDerivedSup (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : A.SeparatedDirectedPoint :=
  (1 / 2 : ℚ) • ((x + y) + A.separatedAbs (y - x))

/-- Absolute-value presentation of binary infimum before the order has been
installed. -/
def separatedDerivedInf (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : A.SeparatedDirectedPoint :=
  (1 / 2 : ℚ) • ((x + y) - A.separatedAbs (y - x))

/-- The compensated upper-bound guard from `(BL5)`, interpreted in the
separated rational vector space. -/
def separatedLatticeGuard (A : ClosedBallModel.{u})
    (x y z : A.SeparatedDirectedPoint) : A.SeparatedDirectedPoint :=
  (1 / 2 : ℚ) • z - (1 / 2 : ℚ) • A.separatedDerivedSup x y +
    A.separatedNegativePart ((1 / 2 : ℚ) • (z - x)) +
    A.separatedNegativePart ((1 / 2 : ℚ) • (z - y))

@[simp]
theorem ballToSeparatedDirectedPoint_realize_positivePart
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.positivePart term).realize
          A.model.toPrestructure assignment) =
      A.separatedPositivePart
        (A.ballToSeparatedDirectedPoint n
          (term.realize A.model.toPrestructure assignment)) := by
  rw [BanachLatticeTerm.positivePart,
    A.ballToSeparatedDirectedPoint_realize_half,
    A.ballToSeparatedDirectedPoint_realize_add,
    A.ballToSeparatedDirectedPoint_realize_abs]
  rfl

@[simp]
theorem ballToSeparatedDirectedPoint_realize_negativePart
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.negativePart term).realize
          A.model.toPrestructure assignment) =
      A.separatedNegativePart
        (A.ballToSeparatedDirectedPoint n
          (term.realize A.model.toPrestructure assignment)) := by
  rw [BanachLatticeTerm.negativePart,
    A.ballToSeparatedDirectedPoint_realize_half,
    A.ballToSeparatedDirectedPoint_realize_sub,
    A.ballToSeparatedDirectedPoint_realize_abs]
  rfl

@[simp]
theorem ballToSeparatedDirectedPoint_realize_derivedSup
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (n + n)
        ((BanachLatticeTerm.derivedSup left right).realize
          A.model.toPrestructure assignment) =
      A.separatedDerivedSup
        (A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment))
        (A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment)) := by
  rw [BanachLatticeTerm.derivedSup,
    A.ballToSeparatedDirectedPoint_realize_half,
    A.ballToSeparatedDirectedPoint_realize_add,
    A.ballToSeparatedDirectedPoint_realize_add,
    A.ballToSeparatedDirectedPoint_realize_abs,
    A.ballToSeparatedDirectedPoint_realize_sub]
  rfl

@[simp]
theorem ballToSeparatedDirectedPoint_realize_derivedInf
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (n + n)
        ((BanachLatticeTerm.derivedInf left right).realize
          A.model.toPrestructure assignment) =
      A.separatedDerivedInf
        (A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment))
        (A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment)) := by
  rw [BanachLatticeTerm.derivedInf,
    A.ballToSeparatedDirectedPoint_realize_half,
    A.ballToSeparatedDirectedPoint_realize_sub,
    A.ballToSeparatedDirectedPoint_realize_add,
    A.ballToSeparatedDirectedPoint_realize_abs,
    A.ballToSeparatedDirectedPoint_realize_sub]
  rfl

@[simp]
theorem ballToSeparatedDirectedPoint_realize_latticeGuard
    (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right upper :
      Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    A.ballToSeparatedDirectedPoint (BanachLatticeTerm.sumRadius 3 n)
        ((BanachLatticeTerm.latticeGuard left right upper).realize
          A.model.toPrestructure assignment) =
      A.separatedLatticeGuard
        (A.ballToSeparatedDirectedPoint n
          (left.realize A.model.toPrestructure assignment))
        (A.ballToSeparatedDirectedPoint n
          (right.realize A.model.toPrestructure assignment))
        (A.ballToSeparatedDirectedPoint n
          (upper.realize A.model.toPrestructure assignment)) := by
  rw [BanachLatticeTerm.latticeGuard,
    A.ballToSeparatedDirectedPoint_realize_iteratedSum]
  simp [Fin.sum_univ_succ, separatedLatticeGuard]
  rw [← A.separatedNeg_ballToSeparatedDirectedPoint,
    A.ballToSeparatedDirectedPoint_realize_half,
    A.ballToSeparatedDirectedPoint_realize_derivedSup]
  simp only [A.separatedNeg_eq_neg]
  module

/-- The literal absolute-value scalar law on representatives of one ball. -/
theorem separatedAbs_smul_ball (A : ClosedBallModel.{u}) (q : ℚ)
    {n m : BallRadius}
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.separatedAbs (q • A.ballToSeparatedDirectedPoint n x) =
      |q| • A.separatedAbs (A.ballToSeparatedDirectedPoint n x) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.absScalar q n m h)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := A.model.eq_of_nndist_eq_zero
    (hsatisfied (fun _ ↦ x))
  have hembed := congrArg (A.ballToSeparatedDirectedPoint m) heq
  let habs : (|q| : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0) := by simpa [nnabs_abs] using h
  rw [A.separatedSmul_ballToSeparatedDirectedPoint_any q n m h,
    A.separatedAbs_ballToSeparatedDirectedPoint,
    A.separatedAbs_ballToSeparatedDirectedPoint,
    A.separatedSmul_ballToSeparatedDirectedPoint_any |q| n m habs]
  simpa using hembed

/-- `(BL2)` on representatives of one ball. -/
theorem separatedAbs_sum_abs_half_ball (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.separatedAbs
        ((1 / 2 : ℚ) •
          (A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
            A.separatedAbs (A.ballToSeparatedDirectedPoint n y))) =
      (1 / 2 : ℚ) •
        (A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
          A.separatedAbs (A.ballToSeparatedDirectedPoint n y)) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.absSumPositive n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := A.model.eq_of_nndist_eq_zero (hsatisfied ![x, y])
  have hembed := congrArg (A.ballToSeparatedDirectedPoint n) heq
  let left : Term banachLatticeSignature (binaryContext n) n :=
    .variable (.ofIndex 0)
  let right : Term banachLatticeSignature (binaryContext n) n :=
    .variable (.ofIndex 1)
  let term := BanachLatticeTerm.half
    (BanachLatticeTerm.add (BanachLatticeTerm.abs left)
      (BanachLatticeTerm.abs right))
  have hrealize :
      A.ballToSeparatedDirectedPoint n
          (term.realize A.model.toPrestructure ![x, y]) =
        (1 / 2 : ℚ) •
          (A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
            A.separatedAbs (A.ballToSeparatedDirectedPoint n y)) := by
    dsimp only [term]
    rw [A.ballToSeparatedDirectedPoint_realize_half,
      A.ballToSeparatedDirectedPoint_realize_add,
      A.ballToSeparatedDirectedPoint_realize_abs,
      A.ballToSeparatedDirectedPoint_realize_abs]
    rfl
  rw [← hrealize, A.separatedAbs_ballToSeparatedDirectedPoint]
  simpa [term, left, right] using hembed

/-- Undoing normalization in the literal norm-absolute-value identity. -/
@[simp]
theorem ballNorm_abs (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) :
    A.ballNorm n (A.ballAbs n x) = A.ballNorm n x := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.normAbs n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalFormulaEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := congrArg (fun value : TruthValue ↦ (value : ℝ))
    (hsatisfied (fun _ ↦ x))
  simp only [BanachLatticeFormula.norm, Formula.realize,
    A.realize_abs_eq_ballAbs] at heq
  change (A.normalizedNorm n x : ℝ) =
    (A.normalizedNorm n (A.ballAbs n x) : ℝ) at heq
  unfold ballNorm
  rw [heq]

/-- Undoing the factor `1/2` in the literal norm-monotonicity clause. -/
theorem ballNorm_abs_le_add_abs (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.ballNorm n (A.ballAbs n x) ≤
      A.ballNorm (n + n)
        (A.ballAdd n (A.ballAbs n x) (A.ballAbs n y)) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.normAbsLeSum n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalFormulaLeCondition_satisfiedBy_iff] at hsatisfied
  have h := hsatisfied ![x, y]
  simp only [Formula.realize_scale, BanachLatticeFormula.norm,
    Formula.realize, A.realize_abs_eq_ballAbs,
    A.realize_add_eq_ballAdd] at h
  change TruthValue.product halfTruthValue
      (A.normalizedNorm n (A.ballAbs n x)) ≤
    A.normalizedNorm (n + n)
      (A.ballAdd n (A.ballAbs n x) (A.ballAbs n y)) at h
  change (TruthValue.product halfTruthValue
      (A.normalizedNorm n (A.ballAbs n x)) : ℝ) ≤
    (A.normalizedNorm (n + n)
      (A.ballAdd n (A.ballAbs n x) (A.ballAbs n y)) : ℝ) at h
  simp only [TruthValue.coe_product, halfTruthValue_coe] at h
  change (1 / 2 : ℝ) *
      (A.normalizedNorm n (A.ballAbs n x) : ℝ) ≤
    (A.normalizedNorm (n + n)
      (A.ballAdd n (A.ballAbs n x) (A.ballAbs n y)) : ℝ) at h
  unfold ballNorm
  simp only [PNat.add_coe, Nat.cast_add]
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  nlinarith

/-- `(BL4)` on representatives of one ball. -/
theorem norm_separatedAbs_le_add_abs_ball (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    ‖A.separatedAbs (A.ballToSeparatedDirectedPoint n x)‖ ≤
      ‖A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
        A.separatedAbs (A.ballToSeparatedDirectedPoint n y)‖ := by
  rw [A.separatedAbs_ballToSeparatedDirectedPoint,
    A.separatedAbs_ballToSeparatedDirectedPoint]
  change ‖A.ballToSeparatedDirectedPoint n (A.ballAbs n x)‖ ≤
    ‖A.separatedAdd
      (A.ballToSeparatedDirectedPoint n (A.ballAbs n x))
      (A.ballToSeparatedDirectedPoint n (A.ballAbs n y))‖
  rw [A.separatedAdd_ballToSeparatedDirectedPoint,
    A.norm_ballToSeparatedDirectedPoint,
    A.norm_ballToSeparatedDirectedPoint]
  exact A.ballNorm_abs_le_add_abs n x y

/-- The literal positive-part clause on one ball. -/
theorem separatedAbs_positivePart_ball (A : ClosedBallModel.{u})
    (n : BallRadius) (x : A.model.Carrier n) :
    A.separatedAbs
        (A.separatedPositivePart (A.ballToSeparatedDirectedPoint n x)) =
      A.separatedPositivePart (A.ballToSeparatedDirectedPoint n x) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.positivePartAbs n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := A.model.eq_of_nndist_eq_zero (hsatisfied (fun _ ↦ x))
  have hembed := congrArg (A.ballToSeparatedDirectedPoint n) heq
  let term : Term banachLatticeSignature (unaryContext n) n :=
    .variable (.ofIndex 0)
  have hrealize : A.ballToSeparatedDirectedPoint n
        ((BanachLatticeTerm.positivePart term).realize
          A.model.toPrestructure (fun _ ↦ x)) =
      A.separatedPositivePart (A.ballToSeparatedDirectedPoint n x) := by
    simp [term]
  rw [← hrealize,
    A.separatedAbs_ballToSeparatedDirectedPoint]
  simpa [term] using hembed

/-- The literal compensated upper-bound guard on one ball. -/
theorem separatedAbs_latticeGuard_ball (A : ClosedBallModel.{u})
    (n : BallRadius) (x y z : A.model.Carrier n) :
    A.separatedAbs (A.separatedLatticeGuard
        (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y)
        (A.ballToSeparatedDirectedPoint n z)) =
      A.separatedLatticeGuard
        (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y)
        (A.ballToSeparatedDirectedPoint n z) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.guardPositive n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := A.model.eq_of_nndist_eq_zero (hsatisfied ![x, y, z])
  have hembed := congrArg
    (A.ballToSeparatedDirectedPoint (BanachLatticeTerm.sumRadius 3 n)) heq
  let left : Term banachLatticeSignature (ternaryContext n) n :=
    .variable (.ofIndex 0)
  let right : Term banachLatticeSignature (ternaryContext n) n :=
    .variable (.ofIndex 1)
  let upper : Term banachLatticeSignature (ternaryContext n) n :=
    .variable (.ofIndex 2)
  have hrealize :
      A.ballToSeparatedDirectedPoint (BanachLatticeTerm.sumRadius 3 n)
          ((BanachLatticeTerm.latticeGuard left right upper).realize
            A.model.toPrestructure ![x, y, z]) =
        A.separatedLatticeGuard
          (A.ballToSeparatedDirectedPoint n x)
          (A.ballToSeparatedDirectedPoint n y)
          (A.ballToSeparatedDirectedPoint n z) := by
    simpa [left, right, upper] using
      A.ballToSeparatedDirectedPoint_realize_latticeGuard
        left right upper ![x, y, z]
  rw [← hrealize,
    A.separatedAbs_ballToSeparatedDirectedPoint]
  simpa [left, right, upper] using hembed

/-- The primitive supremum agrees with its absolute-value presentation on
representatives of one ball. -/
theorem separatedSup_eq_derivedSup_ball (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.separatedSup (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) =
      A.separatedDerivedSup (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.supDefinition n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := A.model.eq_of_nndist_eq_zero (hsatisfied ![x, y])
  have hembed := congrArg (A.ballToSeparatedDirectedPoint (n + n)) heq
  simpa using hembed

/-- The primitive infimum agrees with its absolute-value presentation on
representatives of one ball. -/
theorem separatedInf_eq_derivedInf_ball (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.separatedInf (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) =
      A.separatedDerivedInf (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) := by
  have hsatisfied := A.models
    (LatticeAxiom.condition (.infDefinition n)) (by
      simp [closedBallCoreTheory, latticeTheory])
  rw [LatticeAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := A.model.eq_of_nndist_eq_zero (hsatisfied ![x, y])
  have hembed := congrArg (A.ballToSeparatedDirectedPoint (n + n)) heq
  simpa using hembed

/-- The descended absolute-value operation is homogeneous for every rational
scalar. -/
theorem separatedAbs_smul (A : ClosedBallModel.{u}) (q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    A.separatedAbs (q • x) = |q| • A.separatedAbs x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  exact A.separatedAbs_smul_ball q (scalarRadius_bound q n) x

/-- The average of two descended absolute values is positive in the
algebraic sense `abs x = x`. -/
theorem separatedAbs_sum_abs_half (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedAbs
        ((1 / 2 : ℚ) • (A.separatedAbs x + A.separatedAbs y)) =
      (1 / 2 : ℚ) • (A.separatedAbs x + A.separatedAbs y) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  change A.separatedAbs
      ((1 / 2 : ℚ) •
        (A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
          A.separatedAbs (A.ballToSeparatedDirectedPoint m y))) =
    (1 / 2 : ℚ) •
      (A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
        A.separatedAbs (A.ballToSeparatedDirectedPoint m y))
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y]
  exact A.separatedAbs_sum_abs_half_ball target
    (A.inclusion hx x) (A.inclusion hy y)

/-- The descended logical absolute value preserves the reconstructed norm. -/
@[simp]
theorem norm_separatedAbs (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : ‖A.separatedAbs x‖ = ‖x‖ := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  change ‖A.separatedAbs (A.ballToSeparatedDirectedPoint n x)‖ =
    ‖A.ballToSeparatedDirectedPoint n x‖
  rw [A.separatedAbs_ballToSeparatedDirectedPoint,
    A.norm_ballToSeparatedDirectedPoint,
    A.norm_ballToSeparatedDirectedPoint]
  exact A.ballNorm_abs n x

/-- The descended form of `(BL4)`. -/
theorem norm_separatedAbs_le_add_abs (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    ‖A.separatedAbs x‖ ≤ ‖A.separatedAbs x + A.separatedAbs y‖ := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  change ‖A.separatedAbs (A.ballToSeparatedDirectedPoint n x)‖ ≤
    ‖A.separatedAbs (A.ballToSeparatedDirectedPoint n x) +
      A.separatedAbs (A.ballToSeparatedDirectedPoint m y)‖
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y]
  exact A.norm_separatedAbs_le_add_abs_ball target
    (A.inclusion hx x) (A.inclusion hy y)

/-- Every algebraic positive part is fixed by descended absolute value. -/
theorem separatedAbs_positivePart (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAbs (A.separatedPositivePart x) =
      A.separatedPositivePart x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  exact A.separatedAbs_positivePart_ball n x

/-- The compensated `(BL5)` guard is fixed by descended absolute value. -/
theorem separatedAbs_latticeGuard (A : ClosedBallModel.{u})
    (x y z : A.SeparatedDirectedPoint) :
    A.separatedAbs (A.separatedLatticeGuard x y z) =
      A.separatedLatticeGuard x y z := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  refine Quotient.inductionOn' z ?_
  rintro ⟨k, z⟩
  change A.separatedAbs
      (A.separatedLatticeGuard
        (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint m y)
        (A.ballToSeparatedDirectedPoint k z)) =
    A.separatedLatticeGuard
      (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y)
      (A.ballToSeparatedDirectedPoint k z)
  let target := n + (m + k)
  let hx : n ≤ target := (PNat.lt_add_right n (m + k)).le
  let hy : m ≤ target :=
    (PNat.lt_add_right m k).le.trans (PNat.lt_add_left (m + k) n).le
  let hz : k ≤ target :=
    (PNat.lt_add_left k m).le.trans (PNat.lt_add_left (m + k) n).le
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y,
    ← A.ballToSeparatedDirectedPoint_inclusion hz z]
  exact A.separatedAbs_latticeGuard_ball target
    (A.inclusion hx x) (A.inclusion hy y) (A.inclusion hz z)

/-- The descended primitive supremum is exactly its absolute-value
presentation. -/
theorem separatedSup_eq_derivedSup (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedSup x y = A.separatedDerivedSup x y := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  change A.separatedSup (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y) =
    A.separatedDerivedSup (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y)
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y]
  exact A.separatedSup_eq_derivedSup_ball target
    (A.inclusion hx x) (A.inclusion hy y)

/-- The descended primitive infimum is exactly its absolute-value
presentation. -/
theorem separatedInf_eq_derivedInf (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedInf x y = A.separatedDerivedInf x y := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  change A.separatedInf (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y) =
    A.separatedDerivedInf (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y)
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y]
  exact A.separatedInf_eq_derivedInf_ball target
    (A.inclusion hx x) (A.inclusion hy y)

/-- Positivity reconstructed from the logical absolute-value operation. -/
def SeparatedPositive (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : Prop :=
  A.separatedAbs x = x

theorem separatedPositive_zero (A : ClosedBallModel.{u}) :
    A.SeparatedPositive 0 := by
  simpa [SeparatedPositive] using
    A.separatedAbs_smul 0 (0 : A.SeparatedDirectedPoint)

/-- The cone specified by `abs x = x` is closed under addition. -/
theorem SeparatedPositive.add (A : ClosedBallModel.{u})
    {x y : A.SeparatedDirectedPoint}
    (hx : A.SeparatedPositive x) (hy : A.SeparatedPositive y) :
    A.SeparatedPositive (x + y) := by
  have hhalf := A.separatedAbs_sum_abs_half x y
  rw [hx, hy] at hhalf
  calc
    A.separatedAbs (x + y) =
        A.separatedAbs ((2 : ℚ) • ((1 / 2 : ℚ) • (x + y))) := by
      congr 1
      module
    _ = |(2 : ℚ)| •
        A.separatedAbs ((1 / 2 : ℚ) • (x + y)) :=
      A.separatedAbs_smul 2 _
    _ = |(2 : ℚ)| • ((1 / 2 : ℚ) • (x + y)) := by rw [hhalf]
    _ = x + y := by norm_num; module

/-- The reconstructed cone is closed under nonnegative rational scalars. -/
theorem SeparatedPositive.smul (A : ClosedBallModel.{u})
    {x : A.SeparatedDirectedPoint} (hx : A.SeparatedPositive x)
    (q : ℚ) (hq : 0 ≤ q) : A.SeparatedPositive (q • x) := by
  rw [SeparatedPositive, A.separatedAbs_smul, hx, abs_of_nonneg hq]

/-- Descended absolute value is even. -/
@[simp]
theorem separatedAbs_neg (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAbs (-x) = A.separatedAbs x := by
  simpa using A.separatedAbs_smul (-1) x

/-- Descended absolute values themselves lie in the reconstructed cone. -/
theorem separatedPositive_abs (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.SeparatedPositive (A.separatedAbs x) := by
  have h := A.separatedAbs_sum_abs_half x x
  have hhalf : (1 / 2 : ℚ) •
      (A.separatedAbs x + A.separatedAbs x) = A.separatedAbs x := by
    module
  simpa only [SeparatedPositive, hhalf] using h

/-- The literal norm-monotonicity clause makes the reconstructed cone
pointed. -/
theorem eq_zero_of_separatedPositive_of_neg (A : ClosedBallModel.{u})
    {x : A.SeparatedDirectedPoint}
    (hx : A.SeparatedPositive x) (hneg : A.SeparatedPositive (-x)) :
    x = 0 := by
  have hnorm := A.norm_separatedAbs_le_add_abs x (-x)
  rw [hx, hneg, add_neg_cancel, norm_zero] at hnorm
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x))

/-- Translation-invariant order relation induced by the reconstructed cone. -/
def separatedLE (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : Prop :=
  A.SeparatedPositive (y - x)

/-- The separated directed union carries the cone order forced by the literal
lattice schemes. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    PartialOrder A.SeparatedDirectedPoint where
  le := A.separatedLE
  le_refl x := by
    change A.SeparatedPositive (x - x)
    simpa using A.separatedPositive_zero
  le_trans x y z hxy hyz := by
    change A.SeparatedPositive (z - x)
    rw [show z - x = (y - x) + (z - y) by abel]
    exact SeparatedPositive.add A hxy hyz
  le_antisymm x y hxy hyx := by
    have hzero : y - x = 0 :=
      A.eq_zero_of_separatedPositive_of_neg hxy (by
        simpa [show -(y - x) = x - y by abel] using hyx)
    exact (sub_eq_zero.mp hzero).symm

theorem separatedLE_iff (A : ClosedBallModel.{u})
    {x y : A.SeparatedDirectedPoint} :
    x ≤ y ↔ A.SeparatedPositive (y - x) :=
  Iff.rfl

/-- Addition is monotone for the reconstructed cone order. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    IsOrderedAddMonoid A.SeparatedDirectedPoint where
  add_le_add_left a b hab c := by
    change A.SeparatedPositive ((b + c) - (a + c))
    simpa [show (b + c) - (a + c) = b - a by abel] using hab

/-- Rational scalar multiplication is monotone in both nonnegative
arguments for the reconstructed cone order. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    IsOrderedModule ℚ A.SeparatedDirectedPoint where
  smul_le_smul_of_nonneg_left := by
    intro q hq x y hxy
    change A.SeparatedPositive (_ - _)
    rw [← smul_sub]
    exact SeparatedPositive.smul A hxy _ hq
  smul_le_smul_of_nonneg_right := by
    intro x hx p q hpq
    have hx' : A.SeparatedPositive x := by
      change A.SeparatedPositive (x - 0) at hx
      simpa using hx
    change A.SeparatedPositive (_ - _)
    rw [← sub_smul]
    exact SeparatedPositive.smul A hx' _ (sub_nonneg.mpr hpq)

theorem separatedNegativePart_eq_zero_of_positive
    (A : ClosedBallModel.{u}) {x : A.SeparatedDirectedPoint}
    (hx : A.SeparatedPositive x) : A.separatedNegativePart x = 0 := by
  unfold separatedNegativePart
  rw [hx]
  module

theorem le_separatedDerivedSup_left (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : x ≤ A.separatedDerivedSup x y := by
  rw [A.separatedLE_iff]
  rw [show A.separatedDerivedSup x y - x =
      A.separatedPositivePart (y - x) by
    unfold separatedDerivedSup separatedPositivePart
    module]
  exact A.separatedAbs_positivePart (y - x)

theorem separatedAbs_sub_comm (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedAbs (x - y) = A.separatedAbs (y - x) := by
  rw [show x - y = -(y - x) by abel, A.separatedAbs_neg]

theorem le_separatedDerivedSup_right (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : y ≤ A.separatedDerivedSup x y := by
  rw [A.separatedLE_iff]
  rw [show A.separatedDerivedSup x y - y =
      A.separatedPositivePart (x - y) by
    unfold separatedDerivedSup separatedPositivePart
    rw [A.separatedAbs_sub_comm y x]
    module]
  exact A.separatedAbs_positivePart (x - y)

/-- The compensated `(BL5)` clause gives the upper-bound universal property
of the absolute-value presentation of supremum. -/
theorem separatedDerivedSup_le (A : ClosedBallModel.{u})
    {x y z : A.SeparatedDirectedPoint} (hx : x ≤ z) (hy : y ≤ z) :
    A.separatedDerivedSup x y ≤ z := by
  have hxpos : A.SeparatedPositive (z - x) := by exact hx
  have hypos : A.SeparatedPositive (z - y) := by exact hy
  have hxhalf : A.SeparatedPositive ((1 / 2 : ℚ) • (z - x)) :=
    SeparatedPositive.smul A hxpos _ (by norm_num)
  have hyhalf : A.SeparatedPositive ((1 / 2 : ℚ) • (z - y)) :=
    SeparatedPositive.smul A hypos _ (by norm_num)
  have hnegx := A.separatedNegativePart_eq_zero_of_positive hxhalf
  have hnegy := A.separatedNegativePart_eq_zero_of_positive hyhalf
  have hguard : A.SeparatedPositive (A.separatedLatticeGuard x y z) :=
    A.separatedAbs_latticeGuard x y z
  have hhalf : A.SeparatedPositive
      ((1 / 2 : ℚ) • (z - A.separatedDerivedSup x y)) := by
    rw [show (1 / 2 : ℚ) • (z - A.separatedDerivedSup x y) =
        A.separatedLatticeGuard x y z by
      unfold separatedLatticeGuard
      rw [hnegx, hnegy]
      module]
    exact hguard
  rw [A.separatedLE_iff]
  have hscaled := SeparatedPositive.smul A hhalf 2 (by norm_num)
  simpa only [show (2 : ℚ) •
      ((1 / 2 : ℚ) • (z - A.separatedDerivedSup x y)) =
        z - A.separatedDerivedSup x y by module] using hscaled

theorem isLUB_separatedDerivedSup (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    IsLUB {x, y} (A.separatedDerivedSup x y) := by
  constructor
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha
    · subst a
      exact A.le_separatedDerivedSup_left x y
    · subst a
      exact A.le_separatedDerivedSup_right x y
  · intro z hz
    exact A.separatedDerivedSup_le
      (hz (by simp)) (hz (by simp))

theorem isLUB_separatedSup (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    IsLUB {x, y} (A.separatedSup x y) := by
  rw [A.separatedSup_eq_derivedSup]
  exact A.isLUB_separatedDerivedSup x y

theorem separatedDerivedInf_eq_neg_derivedSup_neg
    (A : ClosedBallModel.{u}) (x y : A.SeparatedDirectedPoint) :
    A.separatedDerivedInf x y =
      -A.separatedDerivedSup (-x) (-y) := by
  unfold separatedDerivedInf separatedDerivedSup
  rw [show -y - -x = x - y by abel,
    A.separatedAbs_sub_comm y x]
  module

theorem separatedInf_eq_neg_sup_neg (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedInf x y = -A.separatedSup (-x) (-y) := by
  rw [A.separatedInf_eq_derivedInf,
    A.separatedDerivedInf_eq_neg_derivedSup_neg,
    A.separatedSup_eq_derivedSup]

theorem neg_le_neg_iff_separated (A : ClosedBallModel.{u})
    {x y : A.SeparatedDirectedPoint} : -y ≤ -x ↔ x ≤ y := by
  rw [A.separatedLE_iff, A.separatedLE_iff]
  rw [show -x - -y = y - x by abel]

theorem isGLB_separatedInf (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    IsGLB {x, y} (A.separatedInf x y) := by
  rw [A.separatedInf_eq_neg_sup_neg]
  have hs := A.isLUB_separatedSup (-x) (-y)
  constructor
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha
    · subst a
      have hx : -x ≤ A.separatedSup (-x) (-y) := hs.1 (by simp)
      simpa using
        (A.neg_le_neg_iff_separated
          (x := -x) (y := A.separatedSup (-x) (-y))).mpr hx
    · subst a
      have hy : -y ≤ A.separatedSup (-x) (-y) := hs.1 (by simp)
      simpa using
        (A.neg_le_neg_iff_separated
          (x := -y) (y := A.separatedSup (-x) (-y))).mpr hy
  · intro z hz
    have hsup : A.separatedSup (-x) (-y) ≤ -z := by
      apply hs.2
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with ha | ha
      · subst a
        exact (A.neg_le_neg_iff_separated (x := z) (y := x)).mpr
          (hz (by simp))
      · subst a
        exact (A.neg_le_neg_iff_separated (x := z) (y := y)).mpr
          (hz (by simp))
    simpa using
      (A.neg_le_neg_iff_separated
        (x := A.separatedSup (-x) (-y)) (y := -z)).mpr hsup

/-- The primitive descended operations form the lattice reconstructed from
the literal cone axioms. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    Lattice A.SeparatedDirectedPoint :=
  Lattice.ofIsLUBofIsGLB A.separatedSup A.separatedInf
    A.isLUB_separatedSup A.isGLB_separatedInf

@[simp]
theorem sup_eq_separatedSup (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : x ⊔ y = A.separatedSup x y :=
  rfl

@[simp]
theorem inf_eq_separatedInf (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) : x ⊓ y = A.separatedInf x y :=
  rfl

/-- The lattice absolute value induced by the reconstructed order is exactly
the language's descended absolute-value operation. -/
@[simp]
theorem abs_eq_separatedAbs (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : |x| = A.separatedAbs x := by
  rw [abs, A.sup_eq_separatedSup, A.separatedSup_eq_derivedSup]
  unfold separatedDerivedSup
  rw [show -x - x = (-2 : ℚ) • x by module,
    A.separatedAbs_smul]
  norm_num
  module

theorem nonneg_iff_separatedPositive (A : ClosedBallModel.{u})
    {x : A.SeparatedDirectedPoint} :
    0 ≤ x ↔ A.SeparatedPositive x := by
  rw [A.separatedLE_iff]
  simp

/-- `(BL4)` is precisely solidity once the logical absolute value has been
identified with the reconstructed lattice absolute value. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    HasSolidNorm A.SeparatedDirectedPoint where
  solid {x y} hxy := by
    rw [A.abs_eq_separatedAbs, A.abs_eq_separatedAbs] at hxy
    have hpositive :
        A.SeparatedPositive (A.separatedAbs y - A.separatedAbs x) := by
      exact hxy
    have hnorm := A.norm_separatedAbs_le_add_abs x
      (A.separatedAbs y - A.separatedAbs x)
    rw [hpositive] at hnorm
    have hsum : A.separatedAbs x +
        (A.separatedAbs y - A.separatedAbs x) = A.separatedAbs y := by
      abel
    rw [hsum, A.norm_separatedAbs, A.norm_separatedAbs] at hnorm
    exact hnorm

end BanachLatticeTheory.ClosedBallModel

end

end Nakano.ContinuousLogic
