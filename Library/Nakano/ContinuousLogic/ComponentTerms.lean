import Nakano.ContinuousLogic.ManyBall
import ContinuousLogic.Syntax.Formula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Tactic.Module

/-!
# Component and positivity terms

This file supplies the exact ambient-ball bookkeeping needed for the component
formulas in `axioms/axioms.tex`, together with their canonical semantics.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace BanachLatticeTerm

variable {arity : ℕ}
variable {Γ : Context banachLatticeSignature arity}

/-- The zero term in the requested ball. -/
def zero (n : BallRadius) : Term banachLatticeSignature Γ n :=
  .func (.zero n) (fun i ↦ Fin.elim0 i)

/-- Regard a term in a smaller ball as a term in a larger ball. -/
def inclusion {n m : BallRadius} (h : n ≤ m)
    (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ m :=
  .func (.inclusion h) (fun _ ↦ term)

/-- Rational scalar multiplication with its literal codomain bound. -/
def smul (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ m :=
  .func (.smul q n m h) (fun _ ↦ term)

/-- Negation preserves the ambient ball. -/
def neg {n : BallRadius} (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ n :=
  smul (-1) n n (by
    have h : (-1 : ℚ).nnabs = 1 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    simp [h]) term

/-- The dependent pair of arguments required by a binary same-ball symbol. -/
def binaryArguments {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ∀ i, Term banachLatticeSignature Γ (![n, n] i) :=
  fun i ↦ Fin.cases left
    (fun j ↦ Fin.cases right (fun k ↦ Fin.elim0 k) j) i

@[simp]
theorem binaryArguments_zero {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    binaryArguments left right 0 = left :=
  rfl

@[simp]
theorem binaryArguments_one {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    binaryArguments left right 1 = right :=
  rfl

/-- The ball radius produced by the manuscript's left-associated addition
term for `k + 1` inputs from `B_n`. -/
def sumRadius : ℕ → BallRadius → BallRadius
  | 0, n => n
  | k + 1, n => sumRadius k n + sumRadius k n

@[simp]
theorem sumRadius_zero (n : BallRadius) : sumRadius 0 n = n :=
  rfl

@[simp]
theorem sumRadius_succ (k : ℕ) (n : BallRadius) :
    sumRadius (k + 1) n = sumRadius k n + sumRadius k n :=
  rfl

/-- The literal radius calculation `S_{k+1,n} = 2^k n`. -/
theorem sumRadius_coe (k : ℕ) (n : BallRadius) :
    ((sumRadius k n : BallRadius) : ℕ) = 2 ^ k * (n : ℕ) := by
  induction k with
  | zero => simp
  | succ k induction =>
      simp only [sumRadius_succ, PNat.add_coe, induction, pow_succ]
      ring

/-- Every input ball embeds into the output ball of an iterated sum. -/
theorem le_sumRadius (k : ℕ) (n : BallRadius) : n ≤ sumRadius k n := by
  induction k with
  | zero => exact le_rfl
  | succ k induction =>
      exact induction.trans (PNat.lt_add_right (sumRadius k n) (sumRadius k n)).le

/-- Addition of two terms from the same ball, landing in the doubled ball. -/
def add {n : BallRadius} (left right : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  .func (.add n) (binaryArguments left right)

/-- The manuscript's left-associated addition term on `k + 1` inputs.  At
each stage the final input is included into the current ambient ball before
using the binary addition symbol, so the output sort is exactly
`B_{2^k n}`. -/
def iteratedSum {n : BallRadius} :
    (k : ℕ) → (Fin (k + 1) → Term banachLatticeSignature Γ n) →
      Term banachLatticeSignature Γ (sumRadius k n)
  | 0, terms => terms 0
  | k + 1, terms =>
      add (iteratedSum k (fun i ↦ terms i.castSucc))
        (inclusion (le_sumRadius k n) (terms (Fin.last (k + 1))))

/-- Lattice infimum of two terms from the same ball. -/
def inf {n : BallRadius} (left right : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  .func (.inf n) (binaryArguments left right)

/-- Lattice supremum of two terms from the same ball. -/
def sup {n : BallRadius} (left right : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  .func (.sup n) (binaryArguments left right)

/-- Lattice absolute value preserves the ambient ball. -/
def abs {n : BallRadius} (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ n :=
  .func (.abs n) (fun _ ↦ term)

/-- Subtraction of two terms from the same ball, landing in the doubled ball. -/
def sub {n : BallRadius} (left right : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  add left (neg right)

/-- Multiplication by one half brings a term from `B_(2n)` back to `B_n`.
This is the basic common-ball operation behind the source's positive and
negative parts. -/
def half {n : BallRadius}
    (term : Term banachLatticeSignature Γ (n + n)) :
    Term banachLatticeSignature Γ n :=
  smul (1 / 2) (n + n) n (by
    have hhalf : ((1 / 2 : ℚ).nnabs : ℚ≥0) = 1 / 2 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    rw [hhalf]
    apply le_of_eq
    apply Subtype.ext
    norm_num [PNat.add_coe]
    ring) term

/-- Scalar multiplication by one half while retaining the same ambient ball. -/
def halve {n : BallRadius} (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ n :=
  half (inclusion (PNat.lt_add_right n n).le term)

/-- The positive part `(|x| + x) / 2`, retained in the input ball. -/
def positivePart {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ n :=
  half (add (abs term) term)

/-- The negative part `(|x| - x) / 2`, retained in the input ball. -/
def negativePart {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ n :=
  half (sub (abs term) term)

/-- The absolute-value presentation
`(x + y + |y - x|) / 2` of the supremum, in `B_(2n)`. -/
def derivedSup {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  half (add (add left right) (abs (sub right left)))

/-- The absolute-value presentation
`(x + y - |y - x|) / 2` of the infimum, in `B_(2n)`. -/
def derivedInf {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  half (sub (add left right) (abs (sub right left)))

/-- The typed four-term expression in `(BL5)`:
`z/2 - (x ∨ y)/2 + ((z-x)/2)⁻ + ((z-y)/2)⁻`.
All four summands lie in `B_n`; the left-associated sum lies in `B_(8n)`. -/
def latticeGuard {n : BallRadius}
    (left right upper : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (sumRadius 3 n) :=
  iteratedSum 3 ![
    halve upper,
    neg (half (derivedSup left right)),
    negativePart (half (sub upper left)),
    negativePart (half (sub upper right))]

/-- The term `|x| - x` whose zero locus is positivity. -/
def positivityDifference {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (n + n) :=
  sub (abs term) term

/-- The first component defect term, `e - (e ⊓ x)`. -/
def componentOrderDifference {n : BallRadius}
    (component whole : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ ((n + n) + (n + n)) :=
  sub (inclusion (PNat.lt_add_right n n).le component) (inf component whole)

/-- The second component defect term, `e ⊓ (x - e)`. -/
def componentDisjointness {n : BallRadius}
    (component whole : Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ ((n + n) + (n + n)) :=
  inf (inclusion (PNat.lt_add_right n n).le component) (sub whole component)

/-- The reconstruction defect term `e - Σᵢ eᵢ`, with the iterated sum
included into the chosen ambient ball `B_N`. -/
def reconstructionDifference {n N : BallRadius} {k : ℕ}
    (h : sumRadius k n ≤ N)
    (whole : Term banachLatticeSignature Γ N)
    (pieces : Fin (k + 1) → Term banachLatticeSignature Γ n) :
    Term banachLatticeSignature Γ (N + N) :=
  sub whole (inclusion h (iteratedSum k pieces))

section Semantics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
variable [IsOrderedModule ℝ E] [HasSolidNorm E]
variable (assignment :
  (standardBanachLatticeStructure (E := E)).toPrestructure.Assignment Γ)

@[simp]
theorem realize_zero (n : BallRadius) :
    ((zero (Γ := Γ) n).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 = 0 :=
  rfl

@[simp]
theorem realize_inclusion {n m : BallRadius} (h : n ≤ m)
    (term : Term banachLatticeSignature Γ n) :
    ((inclusion h term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (term.realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 :=
  rfl

@[simp]
theorem realize_smul (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (term : Term banachLatticeSignature Γ n) :
    ((smul q n m h term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (q : ℝ) •
        (term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 :=
  rfl

@[simp]
theorem realize_neg {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((neg term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      -(term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [neg, smul, standardBanachLatticeStructure,
    standardFunctionInterpretation]

@[simp]
theorem realize_add {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ((add left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 +
        (right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [add, standardBanachLatticeStructure, standardFunctionInterpretation]

@[simp]
theorem realize_iteratedSum {n : BallRadius} (k : ℕ)
    (terms : Fin (k + 1) → Term banachLatticeSignature Γ n) :
    ((iteratedSum k terms).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      ∑ i, ((terms i).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  induction k with
  | zero => simp [iteratedSum]
  | succ k induction =>
      rw [iteratedSum]
      calc
        _ = ((iteratedSum k (fun i ↦ terms i.castSucc)).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 +
            ((inclusion (le_sumRadius k n) (terms (Fin.last (k + 1)))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 :=
          realize_add assignment _ _
        _ = (∑ i : Fin (k + 1), ((terms i.castSucc).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1) +
            ((terms (Fin.last (k + 1))).realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
          rw [induction, realize_inclusion]
        _ = _ := (Fin.sum_univ_castSucc
          (f := fun i : Fin (k + 2) ↦ ((terms i).realize
            (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1)).symm

@[simp]
theorem realize_inf {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ((inf left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊓
        (right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [inf, standardBanachLatticeStructure, standardFunctionInterpretation]

@[simp]
theorem realize_sup {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ((sup left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊔
        (right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [sup, standardBanachLatticeStructure, standardFunctionInterpretation]

@[simp]
theorem realize_abs {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((abs term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      |(term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1| :=
  rfl

@[simp]
theorem realize_sub {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ((sub left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
        (right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem realize_half {n : BallRadius}
    (term : Term banachLatticeSignature Γ (n + n)) :
    ((half term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (2 : ℝ)⁻¹ •
        (term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [half]

@[simp]
theorem realize_halve {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((halve term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (2 : ℝ)⁻¹ •
        (term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [halve]

@[simp]
theorem realize_positivePart {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((positivePart term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      ((term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1)⁺ := by
  simp only [positivePart, realize_half, realize_add, realize_abs]
  rw [add_comm, add_abs_eq_two_nsmul_posPart]
  module

@[simp]
theorem realize_negativePart {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((negativePart term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      ((term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1)⁻ := by
  simp only [negativePart, realize_half, realize_sub, realize_abs]
  rw [abs_sub_eq_two_nsmul_negPart]
  module

@[simp]
theorem realize_derivedSup {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ((derivedSup left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊔
        (right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp only [derivedSup, realize_half, realize_add, realize_abs, realize_sub]
  rw [sup_eq_half_smul_add_add_abs_sub' ℝ]

@[simp]
theorem realize_derivedInf {n : BallRadius}
    (left right : Term banachLatticeSignature Γ n) :
    ((derivedInf left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊓
        (right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp only [derivedInf, realize_half, realize_sub, realize_add, realize_abs]
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]

@[simp]
theorem realize_latticeGuard {n : BallRadius}
    (left right upper : Term banachLatticeSignature Γ n) :
    ((latticeGuard left right upper).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (2 : ℝ)⁻¹ •
          (upper.realize
            (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
        (2 : ℝ)⁻¹ •
          ((left.realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊔
            (right.realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1) +
        (((2 : ℝ)⁻¹ •
          ((upper.realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
            (left.realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1))⁻) +
        (((2 : ℝ)⁻¹ •
          ((upper.realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
            (right.realize
              (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1))⁻) := by
  rw [latticeGuard, realize_iteratedSum]
  simp [Fin.sum_univ_succ, sub_eq_add_neg]
  abel

@[simp]
theorem realize_positivityDifference {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((positivityDifference term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      |(term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1| -
        (term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [positivityDifference]

@[simp]
theorem realize_componentOrderDifference {n : BallRadius}
    (component whole : Term banachLatticeSignature Γ n) :
    ((componentOrderDifference component whole).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (component.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
        ((component.realize
            (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊓
          (whole.realize
            (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1) := by
  simp [componentOrderDifference]

@[simp]
theorem realize_componentDisjointness {n : BallRadius}
    (component whole : Term banachLatticeSignature Γ n) :
    ((componentDisjointness component whole).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (component.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 ⊓
        ((whole.realize
            (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
          (component.realize
            (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1) := by
  simp [componentDisjointness]

@[simp]
theorem realize_reconstructionDifference {n N : BallRadius} {k : ℕ}
    (h : sumRadius k n ≤ N)
    (whole : Term banachLatticeSignature Γ N)
    (pieces : Fin (k + 1) → Term banachLatticeSignature Γ n) :
    ((reconstructionDifference h whole pieces).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 =
      (whole.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 -
        ∑ i, ((pieces i).realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  simp [reconstructionDifference]

end Semantics

end BanachLatticeTerm

namespace BanachLatticeFormula

variable {arity : ℕ}
variable {Γ : Context banachLatticeSignature arity}

/-- Apply the normalized norm predicate to a term. -/
def norm {n : BallRadius} (term : Term banachLatticeSignature Γ n) :
    Formula banachLatticeSignature Γ :=
  .predicate (.norm n) (fun _ ↦ term)

/-- The maximum of two defect formulas.  Since truth is zero, its zero locus
is the intersection of their zero loci. -/
def sup₂ (left right : Formula banachLatticeSignature Γ) :
    Formula banachLatticeSignature Γ :=
  .connective (Connective.finiteSup 2) ![left, right]

/-- The finite maximum of a family of formulas. -/
def finiteSup {count : ℕ}
    (formulas : Fin count → Formula banachLatticeSignature Γ) :
    Formula banachLatticeSignature Γ :=
  .connective (Connective.finiteSup count) formulas

/-- The normalized positivity defect `‖|x| - x‖/(2n)`. -/
def positivity {n : BallRadius} (term : Term banachLatticeSignature Γ n) :
    Formula banachLatticeSignature Γ :=
  norm (BanachLatticeTerm.positivityDifference term)

/-- A zero-equivalent normalization of the manuscript's component defect.
The manuscript adds the two raw norms; taking their normalized maximum has
the same zero locus and stays directly in the kernel's truth-value interval. -/
def component {n : BallRadius}
    (candidate whole : Term banachLatticeSignature Γ n) :
    Formula banachLatticeSignature Γ :=
  sup₂ (norm (BanachLatticeTerm.componentOrderDifference candidate whole))
    (norm (BanachLatticeTerm.componentDisjointness candidate whole))

/-- A zero-equivalent normalization of `pcomp(e,x)`: positivity of both
arguments together with the two component equations. -/
def positiveComponent {n : BallRadius}
    (candidate whole : Term banachLatticeSignature Γ n) :
    Formula banachLatticeSignature Γ :=
  sup₂ (sup₂ (positivity whole) (positivity candidate))
    (component candidate whole)

/-- Strictly ordered pairs of indices, used to state pairwise disjointness
without duplicating equations. -/
abbrev StrictPair (count : ℕ) :=
  {pair : Fin count × Fin count // pair.1 < pair.2}

/-- A fixed enumeration of the finite type of strictly ordered pairs. -/
noncomputable def strictPairEquivFin (count : ℕ) :
    Fin (Fintype.card (StrictPair count)) ≃ StrictPair count :=
  (Fintype.equivFin (StrictPair count)).symm

/-- The zero-equivalent decomposition defect used by the Nakano saturation
argument: reconstruction, positive-component conditions, and pairwise
disjointness.  Its ambient hypothesis is exactly the manuscript condition
`N ≥ S_{k+1,n}`. -/
def decomposition {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (whole : Term banachLatticeSignature Γ N)
    (pieces : Fin (k + 1) → Term banachLatticeSignature Γ n) :
    Formula banachLatticeSignature Γ :=
  let piecesInN : Fin (k + 1) → Term banachLatticeSignature Γ N :=
    fun i ↦ BanachLatticeTerm.inclusion
      ((BanachLatticeTerm.le_sumRadius k n).trans h) (pieces i)
  let pairFormula :
      Fin (Fintype.card (StrictPair (k + 1))) →
        Formula banachLatticeSignature Γ := fun index ↦
    let pair := strictPairEquivFin (k + 1) index
    norm (BanachLatticeTerm.inf (piecesInN pair.1.1) (piecesInN pair.1.2))
  sup₂ (norm (BanachLatticeTerm.reconstructionDifference h whole pieces))
    (sup₂ (finiteSup (fun i ↦ positiveComponent (piecesInN i) whole))
      (finiteSup pairFormula))

/-- The order/disjointness characterization encoded by the manuscript's
component defect, before positivity is imposed. -/
def IsComponentOf {E : Type*} [AddCommGroup E] [Lattice E]
    (candidate whole : E) : Prop :=
  candidate ≤ whole ∧ candidate ⊓ (whole - candidate) = 0

/-- A positive component of a positive element. -/
def IsPositiveComponentOf {E : Type*} [AddCommGroup E] [Lattice E]
    (candidate whole : E) : Prop :=
  0 ≤ whole ∧ 0 ≤ candidate ∧ IsComponentOf candidate whole

/-- The semantic zero locus of `decomposition`: a sum decomposition into
pairwise-disjoint positive components. -/
def IsPositiveDisjointDecomposition {E : Type*}
    [AddCommGroup E] [Lattice E] {count : ℕ}
    (whole : E) (pieces : Fin count → E) : Prop :=
  whole = ∑ i, pieces i ∧
    (∀ i, IsPositiveComponentOf (pieces i) whole) ∧
    ∀ i j, i < j → pieces i ⊓ pieces j = 0

section Semantics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
variable [IsOrderedModule ℝ E] [HasSolidNorm E]
variable (assignment :
  (standardBanachLatticeStructure (E := E)).toPrestructure.Assignment Γ)

@[simp]
theorem norm_realize {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    ((norm term).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment : ℝ) =
      ‖(term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1‖ /
        (n : ℕ) :=
  rfl

theorem norm_realize_eq_trueValue_iff {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    (norm term).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      (term.realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 = 0 := by
  constructor
  · intro h
    have hreal := congrArg (fun value : TruthValue ↦ (value : ℝ)) h
    have hreal' :
        ((norm term).realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment : ℝ) = 0 := by
      simpa using hreal
    rw [norm_realize] at hreal'
    have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hnorm : ‖(term.realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1‖ = 0 := by
      exact (div_eq_zero_iff).mp hreal' |>.resolve_right hn
    exact norm_eq_zero.mp hnorm
  · intro h
    apply Subtype.ext
    simp [norm_realize, h]

theorem sup₂_realize_eq_trueValue_iff
    (left right : Formula banachLatticeSignature Γ) :
    (sup₂ left right).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
          trueValue ∧
        right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
          trueValue := by
  rw [show (sup₂ left right).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
      Connective.finiteSup 2 ![
        left.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment,
        right.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment] by rfl]
  rw [Connective.finiteSup_eq_trueValue_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hleft, hright⟩ i
    fin_cases i
    · exact hleft
    · exact hright

theorem finiteSup_realize_eq_trueValue_iff {count : ℕ}
    (formulas : Fin count → Formula banachLatticeSignature Γ) :
    (finiteSup formulas).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      ∀ i, (formulas i).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue := by
  change Connective.finiteSup count (fun i ↦ (formulas i).realize
      (standardBanachLatticeStructure (E := E)).toPrestructure assignment) =
      trueValue ↔ _
  exact Connective.finiteSup_eq_trueValue_iff _

theorem positivity_realize_eq_trueValue_iff {n : BallRadius}
    (term : Term banachLatticeSignature Γ n) :
    (positivity term).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      0 ≤ (term.realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  rw [positivity, norm_realize_eq_trueValue_iff,
    BanachLatticeTerm.realize_positivityDifference]
  constructor
  · intro h
    have habs := sub_eq_zero.mp h
    calc
      0 ≤ |(term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1| :=
        abs_nonneg _
      _ = (term.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := habs
  · intro h
    rw [abs_of_nonneg h, sub_self]

theorem component_realize_eq_trueValue_iff {n : BallRadius}
    (candidate whole : Term banachLatticeSignature Γ n) :
    (component candidate whole).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      IsComponentOf
        (candidate.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1
        (whole.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  rw [component, sup₂_realize_eq_trueValue_iff,
    norm_realize_eq_trueValue_iff, norm_realize_eq_trueValue_iff,
    BanachLatticeTerm.realize_componentOrderDifference,
    BanachLatticeTerm.realize_componentDisjointness]
  constructor
  · rintro ⟨horder, hdisjoint⟩
    exact ⟨inf_eq_left.mp (sub_eq_zero.mp horder).symm, hdisjoint⟩
  · rintro ⟨horder, hdisjoint⟩
    exact ⟨sub_eq_zero.mpr (inf_eq_left.mpr horder).symm, hdisjoint⟩

theorem positiveComponent_realize_eq_trueValue_iff {n : BallRadius}
    (candidate whole : Term banachLatticeSignature Γ n) :
    (positiveComponent candidate whole).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      IsPositiveComponentOf
        (candidate.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1
        (whole.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1 := by
  rw [positiveComponent, sup₂_realize_eq_trueValue_iff,
    sup₂_realize_eq_trueValue_iff, positivity_realize_eq_trueValue_iff,
    positivity_realize_eq_trueValue_iff, component_realize_eq_trueValue_iff]
  simp [IsPositiveComponentOf, and_assoc]

theorem decomposition_realize_eq_trueValue_iff
    {n N : BallRadius} {k : ℕ}
    (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (whole : Term banachLatticeSignature Γ N)
    (pieces : Fin (k + 1) → Term banachLatticeSignature Γ n) :
    (decomposition h whole pieces).realize
        (standardBanachLatticeStructure (E := E)).toPrestructure assignment =
        trueValue ↔
      IsPositiveDisjointDecomposition
        (whole.realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1
        (fun i ↦ ((pieces i).realize
          (standardBanachLatticeStructure (E := E)).toPrestructure assignment).1) := by
  let piecesInN : Fin (k + 1) → Term banachLatticeSignature Γ N :=
    fun i ↦ BanachLatticeTerm.inclusion
      ((BanachLatticeTerm.le_sumRadius k n).trans h) (pieces i)
  let pairFormula :
      Fin (Fintype.card (StrictPair (k + 1))) →
        Formula banachLatticeSignature Γ := fun index ↦
    let pair := strictPairEquivFin (k + 1) index
    norm (BanachLatticeTerm.inf (piecesInN pair.1.1) (piecesInN pair.1.2))
  rw [show decomposition h whole pieces =
      sup₂ (norm (BanachLatticeTerm.reconstructionDifference h whole pieces))
        (sup₂ (finiteSup (fun i ↦ positiveComponent (piecesInN i) whole))
          (finiteSup pairFormula)) by
        rfl,
    sup₂_realize_eq_trueValue_iff, norm_realize_eq_trueValue_iff,
    BanachLatticeTerm.realize_reconstructionDifference,
    sup₂_realize_eq_trueValue_iff,
    finiteSup_realize_eq_trueValue_iff,
    finiteSup_realize_eq_trueValue_iff]
  constructor
  · rintro ⟨hreconstruction, hcomponents, hpairs⟩
    refine ⟨sub_eq_zero.mp hreconstruction, ?_, ?_⟩
    · intro i
      have hi := (positiveComponent_realize_eq_trueValue_iff assignment
        (piecesInN i) whole).mp (hcomponents i)
      simpa [piecesInN] using hi
    · intro i j hij
      let pair : StrictPair (k + 1) := ⟨(i, j), hij⟩
      let index := (strictPairEquivFin (k + 1)).symm pair
      have hpair := hpairs index
      have hzero := (norm_realize_eq_trueValue_iff assignment _).mp hpair
      simpa [pairFormula, pair, index, piecesInN] using hzero
  · rintro ⟨hreconstruction, hcomponents, hpairs⟩
    refine ⟨sub_eq_zero.mpr hreconstruction, ?_, ?_⟩
    · intro i
      apply (positiveComponent_realize_eq_trueValue_iff assignment
        (piecesInN i) whole).mpr
      simpa [piecesInN] using hcomponents i
    · intro index
      apply (norm_realize_eq_trueValue_iff assignment _).mpr
      let pair := strictPairEquivFin (k + 1) index
      simpa [pairFormula, pair, piecesInN] using
        hpairs pair.1.1 pair.1.2 pair.2

end Semantics

end BanachLatticeFormula

end

end Nakano.ContinuousLogic
