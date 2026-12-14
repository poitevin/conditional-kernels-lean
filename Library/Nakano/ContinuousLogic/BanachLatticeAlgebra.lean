import Nakano.ContinuousLogic.BanachLatticeOperations
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Algebra on the separated closed-ball directed union

This file derives ordinary algebraic laws from the literal many-ball
sentences in `closedBallCoreTheory`.  The proofs first expose exact typed
equalities in an arbitrary separated closed-ball model and then transport
them through the metric separation quotient.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic
open BanachLatticeTheory

namespace BanachLatticeTheory.ClosedBallModel

universe u

@[simp]
theorem realize_zero_eq_ballZero (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    (n : BallRadius) (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.zero (Γ := context) n).realize
        A.model.toPrestructure assignment = A.ballZero n := by
  unfold ballZero BanachLatticeTerm.zero
  simp only [Term.realize]
  apply congrArg
  funext i
  exact Fin.elim0 i

@[simp]
theorem realize_inclusion_eq_inclusion (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n m : BallRadius} (h : n ≤ m)
    (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.inclusion h term).realize
        A.model.toPrestructure assignment =
      A.inclusion h (term.realize A.model.toPrestructure assignment) := by
  rfl

@[simp]
theorem realize_add_eq_ballAdd (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (left right : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.add left right).realize
        A.model.toPrestructure assignment =
      A.ballAdd n (left.realize A.model.toPrestructure assignment)
        (right.realize A.model.toPrestructure assignment) := by
  unfold ballAdd BanachLatticeTerm.add
  simp only [Term.realize]
  apply congrArg
  funext i
  fin_cases i <;> rfl

@[simp]
theorem realize_neg_eq_ballNeg (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    {n : BallRadius} (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.neg term).realize A.model.toPrestructure assignment =
      A.ballNeg n (term.realize A.model.toPrestructure assignment) := by
  unfold ballNeg BanachLatticeTerm.neg BanachLatticeTerm.smul
  simp only [Term.realize]

@[simp]
theorem realize_smul_eq_ballSmul (A : ClosedBallModel.{u})
    {arity : ℕ} {context : Context banachLatticeSignature arity}
    (q : ℚ) {n m : BallRadius}
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (term : Term banachLatticeSignature context n)
    (assignment : A.model.Assignment context) :
    (BanachLatticeTerm.smul q n m h term).realize
        A.model.toPrestructure assignment =
      A.ballSmul q n m h
        (term.realize A.model.toPrestructure assignment) := by
  rfl

/-- The literal left-zero sentence, read as an exact equality in a separated
closed-ball model. -/
@[simp]
theorem ballAdd_zero_left (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) :
    A.ballAdd n (A.ballZero n) x =
      A.inclusion (PNat.lt_add_right n n).le x := by
  have hsatisfied := A.models
    (AdditiveAxiom.condition (.leftZero n)) (by
      simp [closedBallCoreTheory, additiveTheory])
  rw [AdditiveAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied (fun _ ↦ x)

/-- The literal commutativity sentence, read as an exact equality in a
separated closed-ball model. -/
@[simp]
theorem ballAdd_comm (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    A.ballAdd n x y = A.ballAdd n y x := by
  have hsatisfied := A.models
    (AdditiveAxiom.condition (.commutativity n)) (by
      simp [closedBallCoreTheory, additiveTheory])
  rw [AdditiveAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied ![x, y]

/-- The literal associativity sentence, with all terms placed in its common
typed output ball. -/
@[simp]
theorem ballAdd_assoc (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y z : A.model.Carrier n) :
    A.ballAdd (n + n) (A.ballAdd n x y)
        (A.inclusion (PNat.lt_add_right n n).le z) =
      A.ballAdd (n + n)
        (A.inclusion (PNat.lt_add_right n n).le x)
        (A.ballAdd n y z) := by
  have hsatisfied := A.models
    (AdditiveAxiom.condition (.associativity n)) (by
      simp [closedBallCoreTheory, additiveTheory])
  rw [AdditiveAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied ![x, y, z]

/-- The literal additive-inverse sentence, read as an exact equality in a
separated closed-ball model. -/
@[simp]
theorem ballAdd_neg_right (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) :
    A.ballAdd n x (A.ballNeg n x) = A.ballZero (n + n) := by
  have hsatisfied := A.models
    (AdditiveAxiom.condition (.inverse n)) (by
      simp [closedBallCoreTheory, additiveTheory])
  rw [AdditiveAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied (fun _ ↦ x)

/-- The literal scalar-zero sentence as an exact typed equality. -/
@[simp]
theorem ballSmul_zero (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) :
    A.ballSmul 0 n n (by
      have hzero : (0 : ℚ).nnabs = 0 := by
        apply Subtype.ext
        norm_num [Rat.coe_nnabs]
      simp [hzero]) x = A.ballZero n := by
  have hsatisfied := A.models
    (ScalarCoherenceAxiom.condition (.zero n)) (by
      simp [closedBallCoreTheory, scalarCoherenceTheory])
  rw [ScalarCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied (fun _ ↦ x)

/-- The literal scalar-identity sentence as an exact typed equality. -/
@[simp]
theorem ballSmul_one (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) :
    A.ballSmul 1 n n (by
      have hone : (1 : ℚ).nnabs = 1 := by
        apply Subtype.ext
        norm_num [Rat.coe_nnabs]
      simp [hone]) x = x := by
  have hsatisfied := A.models
    (ScalarCoherenceAxiom.condition (.one n)) (by
      simp [closedBallCoreTheory, scalarCoherenceTheory])
  rw [ScalarCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied (fun _ ↦ x)

/-- Literal composition of two rational scalar symbols. -/
@[simp]
theorem ballSmul_comp (A : ClosedBallModel.{u}) (q p : ℚ)
    {n m k : BallRadius}
    (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (hp : p.nnabs * ((m : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
    (hproduct : (p * q).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((k : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.ballSmul p m k hp (A.ballSmul q n m hq x) =
      A.ballSmul (p * q) n k hproduct x := by
  have hsatisfied := A.models
    (ScalarCoherenceAxiom.condition
      (.composition q p hq hp hproduct)) (by
        simp [closedBallCoreTheory, scalarCoherenceTheory])
  rw [ScalarCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied (fun _ ↦ x)

/-- Literal distributivity of one rational scalar over addition. -/
@[simp]
theorem ballSmul_add (A : ClosedBallModel.{u}) (q : ℚ)
    {n m : BallRadius}
    (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (hsum : q.nnabs * (((n + n : BallRadius) : ℕ) : ℚ≥0) ≤
      (((m + m : BallRadius) : ℕ) : ℚ≥0))
    (x y : A.model.Carrier n) :
    A.ballAdd m (A.ballSmul q n m hq x) (A.ballSmul q n m hq y) =
      A.ballSmul q (n + n) (m + m) hsum (A.ballAdd n x y) := by
  have hsatisfied := A.models
    (ScalarCoherenceAxiom.condition (.distributesAdd q hq hsum)) (by
      simp [closedBallCoreTheory, scalarCoherenceTheory])
  rw [ScalarCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied ![x, y]

/-- Literal distributivity of scalar addition on one vector. -/
@[simp]
theorem ballAdd_smul (A : ClosedBallModel.{u}) (p q : ℚ)
    {n m : BallRadius}
    (hp : p.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (hsum : (p + q).nnabs * ((n : ℕ) : ℚ≥0) ≤
      (((m + m : BallRadius) : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.ballAdd m (A.ballSmul p n m hp x) (A.ballSmul q n m hq x) =
      A.ballSmul (p + q) n (m + m) hsum x := by
  have hsatisfied := A.models
    (ScalarCoherenceAxiom.condition (.addScalars p q hp hq hsum)) (by
      simp [closedBallCoreTheory, scalarCoherenceTheory])
  rw [ScalarCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa using hsatisfied (fun _ ↦ x)

/-- Descended addition of two points represented in one ball is represented
by their literal sum in the doubled ball. -/
@[simp]
theorem separatedAdd_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint n y) =
      A.ballToSeparatedDirectedPoint (n + n) (A.ballAdd n x y) := by
  let h : n ≤ n + n := (PNat.lt_add_right n n).le
  rw [ballToSeparatedDirectedPoint, ballToSeparatedDirectedPoint,
    A.separatedAdd_toSeparatedDirectedPoint,
    A.toSeparatedDirectedPoint_directedAdd_eq
      ⟨n, x⟩ ⟨n, y⟩ (n + n) le_rfl]
  change A.toSeparatedDirectedPoint
      ⟨(n + n) + (n + n),
        A.ballAdd (n + n) (A.inclusion h x) (A.inclusion h y)⟩ =
    A.toSeparatedDirectedPoint ⟨n + n, A.ballAdd n x y⟩
  rw [← A.inclusion_ballAdd h]
  exact A.toSeparatedDirectedPoint_inclusion (add_le_add h h)
    (A.ballAdd n x y)

/-- Ball notation for the fact that a named inclusion does not change a
point of the separated directed union. -/
@[simp]
theorem ballToSeparatedDirectedPoint_inclusion (A : ClosedBallModel.{u})
    {n m : BallRadius} (h : n ≤ m) (x : A.model.Carrier n) :
    A.ballToSeparatedDirectedPoint m (A.inclusion h x) =
      A.ballToSeparatedDirectedPoint n x := by
  simpa [ballToSeparatedDirectedPoint] using
    A.toSeparatedDirectedPoint_inclusion h x

/-- Ball notation for the fact that every literal zero represents the
descended zero. -/
@[simp]
theorem ballToSeparatedDirectedPoint_ballZero
    (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.ballToSeparatedDirectedPoint n (A.ballZero n) = A.separatedZero := by
  simp [ballToSeparatedDirectedPoint]

/-- A descended rational scalar operation may be computed in any certified
output ball lying above the stable selected radius. -/
theorem separatedSmul_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (q : ℚ) (n output : BallRadius)
    (houtput : scalarRadius q n ≤ output)
    (hbound : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((output : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.separatedSmul q (A.ballToSeparatedDirectedPoint n x) =
      A.ballToSeparatedDirectedPoint output
        (A.ballSmul q n output hbound x) := by
  change A.separatedSmul q (A.toSeparatedDirectedPoint ⟨n, x⟩) =
    A.toSeparatedDirectedPoint ⟨output, A.ballSmul q n output hbound x⟩
  rw [A.separatedSmul_toSeparatedDirectedPoint]
  exact A.toSeparatedDirectedPoint_directedSmul_eq q ⟨n, x⟩
    output houtput hbound

/-- Scalar zero sends every descended point to the descended additive zero. -/
theorem separatedSmul_zero (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedSmul 0 x = A.separatedZero := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  let output := n + scalarRadius 0 n
  let hn : n ≤ output := (PNat.lt_add_right n (scalarRadius 0 n)).le
  let hs : scalarRadius 0 n ≤ output :=
    (PNat.lt_add_left (scalarRadius 0 n) n).le
  have hzero : (0 : ℚ).nnabs = 0 := by
    apply Subtype.ext
    norm_num [Rat.coe_nnabs]
  have hnBound : (0 : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((n : ℕ) : ℚ≥0) := by simp [hzero]
  have houtputBound : (0 : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) := by simp [hzero]
  change A.separatedSmul 0 (A.ballToSeparatedDirectedPoint n x) =
    A.separatedZero
  rw [A.separatedSmul_ballToSeparatedDirectedPoint
      0 n output hs houtputBound x,
    ← A.inclusion_ballSmul 0 hnBound hn x,
    A.ballSmul_zero,
    A.ballToSeparatedDirectedPoint_inclusion,
    A.ballToSeparatedDirectedPoint_ballZero]

/-- Scalar one fixes every descended point. -/
theorem separatedSmul_one (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedSmul 1 x = x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  let output := n + scalarRadius 1 n
  let hn : n ≤ output := (PNat.lt_add_right n (scalarRadius 1 n)).le
  let hs : scalarRadius 1 n ≤ output :=
    (PNat.lt_add_left (scalarRadius 1 n) n).le
  have hone : (1 : ℚ).nnabs = 1 := by
    apply Subtype.ext
    norm_num [Rat.coe_nnabs]
  have hnBound : (1 : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((n : ℕ) : ℚ≥0) := by simp [hone]
  have houtputBound : (1 : ℚ).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) :=
    hnBound.trans (by exact_mod_cast hn)
  change A.separatedSmul 1 (A.ballToSeparatedDirectedPoint n x) =
    A.ballToSeparatedDirectedPoint n x
  rw [A.separatedSmul_ballToSeparatedDirectedPoint
      1 n output hs houtputBound x,
    ← A.inclusion_ballSmul 1 hnBound hn x,
    A.ballSmul_one,
    A.ballToSeparatedDirectedPoint_inclusion]

/-- Descended rational scalar operations compose in the ordinary order. -/
theorem separatedSmul_comp (A : ClosedBallModel.{u}) (p q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    A.separatedSmul p (A.separatedSmul q x) =
      A.separatedSmul (p * q) x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  let middle := scalarRadius q n
  let leftRadius := scalarRadius p middle
  let rightRadius := scalarRadius (p * q) n
  let output := leftRadius + rightRadius
  let hleft : leftRadius ≤ output :=
    (PNat.lt_add_right leftRadius rightRadius).le
  let hright : rightRadius ≤ output :=
    (PNat.lt_add_left rightRadius leftRadius).le
  have hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((middle : ℕ) : ℚ≥0) := scalarRadius_bound q n
  have hp : p.nnabs * ((middle : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) :=
    (scalarRadius_bound p middle).trans (by exact_mod_cast hleft)
  have hproduct : (p * q).nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) :=
    (scalarRadius_bound (p * q) n).trans (by exact_mod_cast hright)
  change A.separatedSmul p
      (A.separatedSmul q (A.ballToSeparatedDirectedPoint n x)) =
    A.separatedSmul (p * q) (A.ballToSeparatedDirectedPoint n x)
  rw [A.separatedSmul_ballToSeparatedDirectedPoint
      q n middle le_rfl hq x,
    A.separatedSmul_ballToSeparatedDirectedPoint
      p middle output hleft hp (A.ballSmul q n middle hq x),
    A.separatedSmul_ballToSeparatedDirectedPoint
      (p * q) n output hright hproduct x,
    A.ballSmul_comp]

/-- Scalar multiplication distributes over addition for two points already
represented in one common source ball. -/
theorem separatedSmul_add_sameRadius (A : ClosedBallModel.{u}) (q : ℚ)
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.separatedSmul q
        (A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
          (A.ballToSeparatedDirectedPoint n y)) =
      A.separatedAdd
        (A.separatedSmul q (A.ballToSeparatedDirectedPoint n x))
        (A.separatedSmul q (A.ballToSeparatedDirectedPoint n y)) := by
  let pointRadius := scalarRadius q n
  let sumRadius := scalarRadius q (n + n)
  let output := pointRadius + sumRadius
  let hpoint : pointRadius ≤ output :=
    (PNat.lt_add_right pointRadius sumRadius).le
  let hsumOutput : sumRadius ≤ output + output :=
    (PNat.lt_add_left sumRadius pointRadius).le.trans
      (PNat.lt_add_right output output).le
  have hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) :=
    (scalarRadius_bound q n).trans (by exact_mod_cast hpoint)
  have hsum : q.nnabs * (((n + n : BallRadius) : ℕ) : ℚ≥0) ≤
      (((output + output : BallRadius) : ℕ) : ℚ≥0) :=
    (scalarRadius_bound q (n + n)).trans (by exact_mod_cast hsumOutput)
  rw [A.separatedAdd_ballToSeparatedDirectedPoint,
    A.separatedSmul_ballToSeparatedDirectedPoint
      q (n + n) (output + output) hsumOutput hsum (A.ballAdd n x y),
    A.separatedSmul_ballToSeparatedDirectedPoint
      q n output hpoint hq x,
    A.separatedSmul_ballToSeparatedDirectedPoint
      q n output hpoint hq y,
    A.separatedAdd_ballToSeparatedDirectedPoint,
    A.ballSmul_add]

/-- Descended rational scalar multiplication distributes over descended
addition. -/
theorem separatedSmul_add (A : ClosedBallModel.{u}) (q : ℚ)
    (x y : A.SeparatedDirectedPoint) :
    A.separatedSmul q (A.separatedAdd x y) =
      A.separatedAdd (A.separatedSmul q x) (A.separatedSmul q y) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  change A.separatedSmul q
      (A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint m y)) =
    A.separatedAdd
      (A.separatedSmul q (A.ballToSeparatedDirectedPoint n x))
      (A.separatedSmul q (A.ballToSeparatedDirectedPoint m y))
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y]
  exact A.separatedSmul_add_sameRadius q target
    (A.inclusion hx x) (A.inclusion hy y)

/-- Addition of rational scalars distributes on every descended point. -/
theorem separatedAdd_smul (A : ClosedBallModel.{u}) (p q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    A.separatedSmul (p + q) x =
      A.separatedAdd (A.separatedSmul p x) (A.separatedSmul q x) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  let pRadius := scalarRadius p n
  let qRadius := scalarRadius q n
  let sumRadius := scalarRadius (p + q) n
  let output := pRadius + (qRadius + sumRadius)
  let hpOutput : pRadius ≤ output :=
    (PNat.lt_add_right pRadius (qRadius + sumRadius)).le
  let hqOutput : qRadius ≤ output :=
    (PNat.lt_add_right qRadius sumRadius).le.trans
      (PNat.lt_add_left (qRadius + sumRadius) pRadius).le
  let hsumOutput : sumRadius ≤ output + output :=
    (PNat.lt_add_left sumRadius qRadius).le.trans
      ((PNat.lt_add_left (qRadius + sumRadius) pRadius).le.trans
        (PNat.lt_add_right output output).le)
  have hp : p.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) :=
    (scalarRadius_bound p n).trans (by exact_mod_cast hpOutput)
  have hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((output : ℕ) : ℚ≥0) :=
    (scalarRadius_bound q n).trans (by exact_mod_cast hqOutput)
  have hsum : (p + q).nnabs * ((n : ℕ) : ℚ≥0) ≤
      (((output + output : BallRadius) : ℕ) : ℚ≥0) :=
    (scalarRadius_bound (p + q) n).trans
      (by exact_mod_cast hsumOutput)
  change A.separatedSmul (p + q)
      (A.ballToSeparatedDirectedPoint n x) =
    A.separatedAdd
      (A.separatedSmul p (A.ballToSeparatedDirectedPoint n x))
      (A.separatedSmul q (A.ballToSeparatedDirectedPoint n x))
  rw [A.separatedSmul_ballToSeparatedDirectedPoint
      (p + q) n (output + output) hsumOutput hsum x,
    A.separatedSmul_ballToSeparatedDirectedPoint
      p n output hpOutput hp x,
    A.separatedSmul_ballToSeparatedDirectedPoint
      q n output hqOutput hq x,
    A.separatedAdd_ballToSeparatedDirectedPoint,
    A.ballAdd_smul]

/-- The descended zero is a left identity. -/
theorem separatedZero_add (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAdd A.separatedZero x = x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  change A.separatedAdd A.separatedZero
      (A.ballToSeparatedDirectedPoint n x) =
    A.ballToSeparatedDirectedPoint n x
  rw [← A.ballToSeparatedDirectedPoint_ballZero n,
    A.separatedAdd_ballToSeparatedDirectedPoint,
    A.ballAdd_zero_left]
  exact A.toSeparatedDirectedPoint_inclusion
    (PNat.lt_add_right n n).le x

/-- Descended addition is commutative. -/
theorem separatedAdd_comm (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.separatedAdd x y = A.separatedAdd y x := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  change A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y) =
    A.separatedAdd (A.ballToSeparatedDirectedPoint m y)
      (A.ballToSeparatedDirectedPoint n x)
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y,
    A.separatedAdd_ballToSeparatedDirectedPoint,
    A.separatedAdd_ballToSeparatedDirectedPoint,
    A.ballAdd_comm]

/-- Every descended point has the descended negation as a right additive
inverse. -/
theorem separatedAdd_neg (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.separatedAdd x (A.separatedNeg x) = A.separatedZero := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  change A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
      (A.separatedNeg (A.ballToSeparatedDirectedPoint n x)) =
    A.separatedZero
  rw [ballToSeparatedDirectedPoint,
    A.separatedNeg_toSeparatedDirectedPoint]
  change A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint n (A.ballNeg n x)) =
    A.separatedZero
  rw [A.separatedAdd_ballToSeparatedDirectedPoint,
    A.ballAdd_neg_right,
    A.ballToSeparatedDirectedPoint_ballZero]

/-- Associativity for three descended points represented in one common
source ball. -/
theorem separatedAdd_assoc_sameRadius (A : ClosedBallModel.{u})
    (n : BallRadius) (x y z : A.model.Carrier n) :
    A.separatedAdd
        (A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
          (A.ballToSeparatedDirectedPoint n y))
        (A.ballToSeparatedDirectedPoint n z) =
      A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
        (A.separatedAdd (A.ballToSeparatedDirectedPoint n y)
          (A.ballToSeparatedDirectedPoint n z)) := by
  let h : n ≤ n + n := (PNat.lt_add_right n n).le
  calc
    A.separatedAdd
          (A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
            (A.ballToSeparatedDirectedPoint n y))
          (A.ballToSeparatedDirectedPoint n z) =
        A.separatedAdd
          (A.ballToSeparatedDirectedPoint (n + n) (A.ballAdd n x y))
          (A.ballToSeparatedDirectedPoint n z) := by
      rw [A.separatedAdd_ballToSeparatedDirectedPoint]
    _ = A.separatedAdd
          (A.ballToSeparatedDirectedPoint (n + n) (A.ballAdd n x y))
          (A.ballToSeparatedDirectedPoint (n + n) (A.inclusion h z)) := by
      rw [A.ballToSeparatedDirectedPoint_inclusion h z]
    _ = A.ballToSeparatedDirectedPoint ((n + n) + (n + n))
          (A.ballAdd (n + n) (A.ballAdd n x y) (A.inclusion h z)) :=
      A.separatedAdd_ballToSeparatedDirectedPoint (n + n)
        (A.ballAdd n x y) (A.inclusion h z)
    _ = A.ballToSeparatedDirectedPoint ((n + n) + (n + n))
          (A.ballAdd (n + n) (A.inclusion h x) (A.ballAdd n y z)) := by
      rw [A.ballAdd_assoc]
    _ = A.separatedAdd
          (A.ballToSeparatedDirectedPoint (n + n) (A.inclusion h x))
          (A.ballToSeparatedDirectedPoint (n + n) (A.ballAdd n y z)) :=
      (A.separatedAdd_ballToSeparatedDirectedPoint (n + n)
        (A.inclusion h x) (A.ballAdd n y z)).symm
    _ = A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
          (A.ballToSeparatedDirectedPoint (n + n) (A.ballAdd n y z)) := by
      rw [A.ballToSeparatedDirectedPoint_inclusion h x]
    _ = A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
          (A.separatedAdd (A.ballToSeparatedDirectedPoint n y)
            (A.ballToSeparatedDirectedPoint n z)) := by
      rw [A.separatedAdd_ballToSeparatedDirectedPoint]

/-- Descended addition is associative. -/
theorem separatedAdd_assoc (A : ClosedBallModel.{u})
    (x y z : A.SeparatedDirectedPoint) :
    A.separatedAdd (A.separatedAdd x y) z =
      A.separatedAdd x (A.separatedAdd y z) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  refine Quotient.inductionOn' z ?_
  rintro ⟨k, z⟩
  let target := n + (m + k)
  let hn : n ≤ target := (PNat.lt_add_right n (m + k)).le
  let hm : m ≤ target :=
    (PNat.lt_add_right m k).le.trans
      (PNat.lt_add_left (m + k) n).le
  let hk : k ≤ target :=
    (PNat.lt_add_left k m).le.trans
      (PNat.lt_add_left (m + k) n).le
  change A.separatedAdd
      (A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint m y))
      (A.ballToSeparatedDirectedPoint k z) =
    A.separatedAdd (A.ballToSeparatedDirectedPoint n x)
      (A.separatedAdd (A.ballToSeparatedDirectedPoint m y)
        (A.ballToSeparatedDirectedPoint k z))
  rw [← A.ballToSeparatedDirectedPoint_inclusion hn x,
    ← A.ballToSeparatedDirectedPoint_inclusion hm y,
    ← A.ballToSeparatedDirectedPoint_inclusion hk z]
  exact A.separatedAdd_assoc_sameRadius target
    (A.inclusion hn x) (A.inclusion hm y) (A.inclusion hk z)

noncomputable instance (A : ClosedBallModel.{u}) :
    Zero A.SeparatedDirectedPoint where
  zero := A.separatedZero

noncomputable instance (A : ClosedBallModel.{u}) :
    Neg A.SeparatedDirectedPoint where
  neg := A.separatedNeg

noncomputable instance (A : ClosedBallModel.{u}) :
    Add A.SeparatedDirectedPoint where
  add := A.separatedAdd

/-- The separated directed union of an abstract closed-ball model is an
additive commutative group, derived solely from the literal additive schemes
of `closedBallCoreTheory`. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    AddCommGroup A.SeparatedDirectedPoint :=
  { AddGroup.ofLeftAxioms
      (fun x y z ↦ A.separatedAdd_assoc x y z)
      (fun x ↦ A.separatedZero_add x)
      (fun x ↦ by
        change A.separatedAdd (A.separatedNeg x) x = A.separatedZero
        rw [A.separatedAdd_comm]
        exact A.separatedAdd_neg x) with
    add_comm := fun x y ↦ A.separatedAdd_comm x y }

/-- Every descended rational scalar fixes the additive zero.  This follows
from distributivity and cancellation, so no extra scalar axiom is needed. -/
theorem separatedSmul_separatedZero (A : ClosedBallModel.{u}) (q : ℚ) :
    A.separatedSmul q A.separatedZero = A.separatedZero := by
  let s := A.separatedSmul q A.separatedZero
  have h : s = s + s := by
    have hdistrib :=
      A.separatedSmul_add q A.separatedZero A.separatedZero
    rw [A.separatedZero_add] at hdistrib
    exact hdistrib
  change s = 0
  apply add_left_cancel (a := s)
  rw [← h]
  simp

/-- The separated directed union carries its rational module structure from
the literal scalar-coherence schemes of `closedBallCoreTheory`. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    Module ℚ A.SeparatedDirectedPoint where
  smul := A.separatedSmul
  one_smul := fun x ↦ A.separatedSmul_one x
  mul_smul := fun p q x ↦ (A.separatedSmul_comp p q x).symm
  smul_add := fun q x y ↦ A.separatedSmul_add q x y
  smul_zero := fun q ↦ A.separatedSmul_separatedZero q
  add_smul := fun p q x ↦ A.separatedAdd_smul p q x
  zero_smul := fun x ↦ A.separatedSmul_zero x

end BanachLatticeTheory.ClosedBallModel

end

end Nakano.ContinuousLogic
