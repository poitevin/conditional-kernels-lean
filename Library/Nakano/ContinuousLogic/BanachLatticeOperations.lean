import Nakano.ContinuousLogic.BanachLatticeReconstruction

/-!
# Operations on the separated closed-ball directed union

This file descends the literal many-ball operations through metric
separation.  The key simplification is that abstract closed-ball models are
separated: zero directed distance becomes literal equality after both
representatives are included into a sufficiently large common sort.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic
open BanachLatticeTheory

namespace BanachLatticeTheory.ClosedBallModel

universe u

/-- A stable Archimedean choice of a positive integral ball radius strictly
larger than the norm bound for multiplication by `q` on `B_n`. -/
def scalarRadiusNat (q : ℚ) (n : BallRadius) : ℕ :=
  Classical.choose
    (exists_nat_gt (q.nnabs * ((n : ℕ) : ℚ≥0)))

/-- The chosen natural scalar bound is positive. -/
theorem scalarRadiusNat_pos (q : ℚ) (n : BallRadius) :
    0 < scalarRadiusNat q n := by
  have h := Classical.choose_spec
    (exists_nat_gt (q.nnabs * ((n : ℕ) : ℚ≥0)))
  exact_mod_cast (lt_of_le_of_lt (zero_le _) h)

/-- The selected positive-integral output radius for multiplying `B_n` by
the rational scalar `q`. -/
def scalarRadius (q : ℚ) (n : BallRadius) : BallRadius :=
  ⟨scalarRadiusNat q n, scalarRadiusNat_pos q n⟩

/-- The selected output radius certifies the corresponding scalar symbol. -/
theorem scalarRadius_bound (q : ℚ) (n : BallRadius) :
    q.nnabs * ((n : ℕ) : ℚ≥0) ≤
      (((scalarRadius q n : BallRadius) : ℕ) : ℚ≥0) := by
  exact (Classical.choose_spec
    (exists_nat_gt (q.nnabs * ((n : ℕ) : ℚ≥0)))).le

/-- Interpretation of the named zero in one ball. -/
def ballZero (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n :=
  (BanachLatticeTerm.zero
    (Γ := Context.empty banachLatticeSignature) n).realize
      A.model.toPrestructure (fun i ↦ Fin.elim0 i)

/-- Interpretation of negation in one ball. -/
def ballNeg (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n → A.model.Carrier n :=
  fun x ↦
    (BanachLatticeTerm.neg
      (.variable (.ofIndex 0) :
        Term banachLatticeSignature (unaryContext n) n)).realize
      A.model.toPrestructure (fun _ ↦ x)

/-- Interpretation of a rational scalar symbol with an explicit literal
output-radius certificate. -/
def ballSmul (A : ClosedBallModel.{u}) (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0)) :
    A.model.Carrier n → A.model.Carrier m :=
  fun x ↦ A.model.functionInterpretation (.smul q n m h) (fun _ ↦ x)

/-- Interpretation of addition on one ball. -/
def ballAdd (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n → A.model.Carrier n → A.model.Carrier (n + n) :=
  fun x y ↦
    (BanachLatticeTerm.add
      (.variable (.ofIndex 0) :
        Term banachLatticeSignature (binaryContext n) n)
      (.variable (.ofIndex 1) :
        Term banachLatticeSignature (binaryContext n) n)).realize
      A.model.toPrestructure ![x, y]

/-- Interpretation of lattice absolute value on one ball. -/
def ballAbs (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n → A.model.Carrier n :=
  fun x ↦ A.model.functionInterpretation (.abs n) (fun _ ↦ x)

/-- Interpretation of lattice infimum on one ball. -/
def ballInf (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n → A.model.Carrier n → A.model.Carrier (n + n) :=
  fun x y ↦
    (BanachLatticeTerm.inf
      (.variable (.ofIndex 0) :
        Term banachLatticeSignature (binaryContext n) n)
      (.variable (.ofIndex 1) :
        Term banachLatticeSignature (binaryContext n) n)).realize
      A.model.toPrestructure ![x, y]

/-- Interpretation of lattice supremum on one ball. -/
def ballSup (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n → A.model.Carrier n → A.model.Carrier (n + n) :=
  fun x y ↦
    (BanachLatticeTerm.sup
      (.variable (.ofIndex 0) :
        Term banachLatticeSignature (binaryContext n) n)
      (.variable (.ofIndex 1) :
        Term banachLatticeSignature (binaryContext n) n)).realize
      A.model.toPrestructure ![x, y]

@[simp]
theorem inclusion_ballZero (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) : A.inclusion h (A.ballZero n) = A.ballZero m := by
  have hsatisfied := A.models
    (InclusionCoherenceAxiom.condition (.zero h)) (by
      simp [closedBallCoreTheory, inclusionCoherenceTheory])
  rw [InclusionCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  exact hsatisfied (fun i ↦ Fin.elim0 i)

@[simp]
theorem inclusion_ballNeg (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x : A.model.Carrier n) :
    A.inclusion h (A.ballNeg n x) = A.ballNeg m (A.inclusion h x) := by
  have hsatisfied := A.models
    (OperationCoherenceAxiom.condition (.neg n m h)) (by
      simp [closedBallCoreTheory, operationCoherenceTheory])
  rw [OperationCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa [inclusion, ballNeg, BanachLatticeTerm.inclusion] using
    hsatisfied (fun _ ↦ x)

/-- Scalar interpretation is independent of enlarging the source ball when
both terms use the same certified output ball. -/
@[simp]
theorem ballSmul_inclusion (A : ClosedBallModel.{u}) (q : ℚ)
    {n m k : BallRadius} (hnm : n ≤ m)
    (hn : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
    (hm : q.nnabs * ((m : ℕ) : ℚ≥0) ≤ ((k : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.ballSmul q m k hm (A.inclusion hnm x) =
      A.ballSmul q n k hn x := by
  have hsatisfied := A.models
    (OperationCoherenceAxiom.condition
      (.scalarSource q n m k hnm hn hm)) (by
        simp [closedBallCoreTheory, operationCoherenceTheory])
  rw [OperationCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa [ballSmul, inclusion, BanachLatticeTerm.smul,
    BanachLatticeTerm.inclusion] using
    hsatisfied (fun _ ↦ x)

/-- Enlarging the certified output ball of a scalar symbol commutes with its
interpretation. -/
@[simp]
theorem inclusion_ballSmul (A : ClosedBallModel.{u}) (q : ℚ)
    {n m k : BallRadius}
    (hq : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (hmk : m ≤ k) (x : A.model.Carrier n) :
    A.inclusion hmk (A.ballSmul q n m hq x) =
      A.ballSmul q n k
        (hq.trans (by exact_mod_cast hmk)) x := by
  have hsatisfied := A.models
    (ScalarCoherenceAxiom.condition (.targetInclusion q hq hmk)) (by
      simp [closedBallCoreTheory, scalarCoherenceTheory])
  rw [ScalarCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa [inclusion, ballSmul, BanachLatticeTerm.inclusion,
    BanachLatticeTerm.smul] using
    hsatisfied (fun _ ↦ x)

@[simp]
theorem inclusion_ballAdd (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x y : A.model.Carrier n) :
    A.inclusion (add_le_add h h) (A.ballAdd n x y) =
      A.ballAdd m (A.inclusion h x) (A.inclusion h y) := by
  have hsatisfied := A.models
    (OperationCoherenceAxiom.condition (.add n m h)) (by
      simp [closedBallCoreTheory, operationCoherenceTheory])
  rw [OperationCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  convert hsatisfied ![x, y] using 1
  simp [inclusion, ballAdd, BanachLatticeTerm.inclusion,
    BanachLatticeTerm.add, BanachLatticeTerm.binaryArguments]
  congr 2
  funext i
  fin_cases i <;> rfl

@[simp]
theorem inclusion_ballAbs (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x : A.model.Carrier n) :
    A.inclusion h (A.ballAbs n x) = A.ballAbs m (A.inclusion h x) := by
  have hsatisfied := A.models
    (OperationCoherenceAxiom.condition (.abs n m h)) (by
      simp [closedBallCoreTheory, operationCoherenceTheory])
  rw [OperationCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa [inclusion, ballAbs, BanachLatticeTerm.inclusion,
    BanachLatticeTerm.abs] using
    hsatisfied (fun _ ↦ x)

@[simp]
theorem inclusion_ballInf (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x y : A.model.Carrier n) :
    A.inclusion (add_le_add h h) (A.ballInf n x y) =
      A.ballInf m (A.inclusion h x) (A.inclusion h y) := by
  have hsatisfied := A.models
    (OperationCoherenceAxiom.condition (.inf n m h)) (by
      simp [closedBallCoreTheory, operationCoherenceTheory])
  rw [OperationCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  convert hsatisfied ![x, y] using 1
  simp [inclusion, ballInf, BanachLatticeTerm.inclusion,
    BanachLatticeTerm.inf, BanachLatticeTerm.binaryArguments]
  congr 2
  funext i
  fin_cases i <;> rfl

@[simp]
theorem inclusion_ballSup (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x y : A.model.Carrier n) :
    A.inclusion (add_le_add h h) (A.ballSup n x y) =
      A.ballSup m (A.inclusion h x) (A.inclusion h y) := by
  have hsatisfied := A.models
    (OperationCoherenceAxiom.condition (.sup n m h)) (by
      simp [closedBallCoreTheory, operationCoherenceTheory])
  rw [OperationCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  convert hsatisfied ![x, y] using 1
  simp [inclusion, ballSup, BanachLatticeTerm.inclusion,
    BanachLatticeTerm.sup, BanachLatticeTerm.binaryArguments]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- Zero directed distance becomes literal equality after the two
representatives are moved into any common target above the canonical one. -/
theorem inclusion_eq_of_directedDistance_eq_zero
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (target : BallRadius) (hx : x.1 ≤ target) (hy : y.1 ≤ target)
    (hcommon : A.commonRadius x y ≤ target)
    (hxy : A.directedDistance x y = 0) :
    A.inclusion hx x.2 = A.inclusion hy y.2 := by
  have hdist : A.distanceAt x y target hx hy = 0 := by
    rw [A.distanceAt_eq_of_le x y
      (A.left_le_commonRadius x y) (A.right_le_commonRadius x y) hcommon]
    exact hxy
  apply A.model.eq_of_nndist_eq_zero
  exact NNReal.coe_eq_zero.mp (by
    rw [← dist_nndist]
    exact hdist)

/-- Two raw representatives have the same separated image exactly when their
canonical directed pseudodistance is zero. -/
theorem toSeparatedDirectedPoint_eq_iff (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) :
    A.toSeparatedDirectedPoint x = A.toSeparatedDirectedPoint y ↔
      A.directedDistance x y = 0 := by
  rw [← A.dist_toSeparatedDirectedPoint x y, dist_eq_zero]

/-- A distinguished zero representative, chosen in the radius-one sort. -/
def directedZero (A : ClosedBallModel.{u}) : A.DirectedPoint :=
  ⟨1, A.ballZero 1⟩

/-- Negate a tagged point without changing its radius. -/
def directedNeg (A : ClosedBallModel.{u}) :
    A.DirectedPoint → A.DirectedPoint
  | ⟨n, x⟩ => ⟨n, A.ballNeg n x⟩

/-- Apply lattice absolute value to a tagged point. -/
def directedAbs (A : ClosedBallModel.{u}) :
    A.DirectedPoint → A.DirectedPoint
  | ⟨n, x⟩ => ⟨n, A.ballAbs n x⟩

/-- Add two tagged points after moving both into their canonical common
source ball. -/
def directedAdd (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : A.DirectedPoint :=
  let target := A.commonRadius x y
  ⟨target + target,
    A.ballAdd target
      (A.inclusion (A.left_le_commonRadius x y) x.2)
      (A.inclusion (A.right_le_commonRadius x y) y.2)⟩

/-- Take the lattice infimum of two tagged points after moving them into
their canonical common source ball. -/
def directedInf (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : A.DirectedPoint :=
  let target := A.commonRadius x y
  ⟨target + target,
    A.ballInf target
      (A.inclusion (A.left_le_commonRadius x y) x.2)
      (A.inclusion (A.right_le_commonRadius x y) y.2)⟩

/-- Take the lattice supremum of two tagged points after moving them into
their canonical common source ball. -/
def directedSup (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : A.DirectedPoint :=
  let target := A.commonRadius x y
  ⟨target + target,
    A.ballSup target
      (A.inclusion (A.left_le_commonRadius x y) x.2)
      (A.inclusion (A.right_le_commonRadius x y) y.2)⟩

/-- Multiply a tagged point by a rational scalar, using the stable integral
radius selected by `scalarRadius`. -/
def directedSmul (A : ClosedBallModel.{u}) (q : ℚ) :
    A.DirectedPoint → A.DirectedPoint
  | ⟨n, x⟩ =>
      ⟨scalarRadius q n,
        A.ballSmul q n (scalarRadius q n) (scalarRadius_bound q n) x⟩

/-- Every ball's named zero represents the distinguished directed zero. -/
theorem toSeparatedDirectedPoint_ballZero (A : ClosedBallModel.{u})
    (n : BallRadius) :
    A.toSeparatedDirectedPoint ⟨n, A.ballZero n⟩ =
      A.toSeparatedDirectedPoint A.directedZero := by
  let target := n + 1
  have hn : n ≤ target := (PNat.lt_add_right n 1).le
  have hone : (1 : BallRadius) ≤ target :=
    (PNat.lt_add_left 1 n).le
  calc
    A.toSeparatedDirectedPoint ⟨n, A.ballZero n⟩ =
        A.toSeparatedDirectedPoint
          ⟨target, A.inclusion hn (A.ballZero n)⟩ :=
      (A.toSeparatedDirectedPoint_inclusion hn (A.ballZero n)).symm
    _ = A.toSeparatedDirectedPoint
          ⟨target, A.inclusion hone (A.ballZero 1)⟩ := by
      rw [A.inclusion_ballZero hn, A.inclusion_ballZero hone]
    _ = A.toSeparatedDirectedPoint A.directedZero := by
      simpa [directedZero] using
        A.toSeparatedDirectedPoint_inclusion hone (A.ballZero 1)

/-- A unary coherent operation may be evaluated after enlarging the radius
without changing its separated directed-union value. -/
theorem toSeparatedDirectedPoint_directedNeg_eq
    (A : ClosedBallModel.{u}) (x : A.DirectedPoint)
    (target : BallRadius) (hx : x.1 ≤ target) :
    A.toSeparatedDirectedPoint (A.directedNeg x) =
      A.ballToSeparatedDirectedPoint target
        (A.ballNeg target (A.inclusion hx x.2)) := by
  rcases x with ⟨n, x⟩
  change A.toSeparatedDirectedPoint ⟨n, A.ballNeg n x⟩ =
    A.toSeparatedDirectedPoint
      ⟨target, A.ballNeg target (A.inclusion hx x)⟩
  rw [← A.inclusion_ballNeg hx]
  exact (A.toSeparatedDirectedPoint_inclusion hx (A.ballNeg n x)).symm

/-- Absolute value may be evaluated after enlarging the representative's
radius without changing its separated value. -/
theorem toSeparatedDirectedPoint_directedAbs_eq
    (A : ClosedBallModel.{u}) (x : A.DirectedPoint)
    (target : BallRadius) (hx : x.1 ≤ target) :
    A.toSeparatedDirectedPoint (A.directedAbs x) =
      A.ballToSeparatedDirectedPoint target
        (A.ballAbs target (A.inclusion hx x.2)) := by
  rcases x with ⟨n, x⟩
  change A.toSeparatedDirectedPoint ⟨n, A.ballAbs n x⟩ =
    A.toSeparatedDirectedPoint
      ⟨target, A.ballAbs target (A.inclusion hx x)⟩
  rw [← A.inclusion_ballAbs hx]
  exact (A.toSeparatedDirectedPoint_inclusion hx (A.ballAbs n x)).symm

/-- Negation respects the zero-distance relation on raw representatives. -/
theorem directedDistance_neg_eq_zero_of_eq_zero
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedDistance (A.directedNeg x) (A.directedNeg y) = 0 := by
  let target := A.commonRadius x y
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  have heq : A.inclusion hx x.2 = A.inclusion hy y.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x y target hx hy le_rfl hxy
  rw [← A.toSeparatedDirectedPoint_eq_iff]
  rw [A.toSeparatedDirectedPoint_directedNeg_eq x target hx,
    A.toSeparatedDirectedPoint_directedNeg_eq y target hy, heq]

/-- Lattice absolute value respects the zero-distance relation on raw
representatives. -/
theorem directedDistance_abs_eq_zero_of_eq_zero
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedDistance (A.directedAbs x) (A.directedAbs y) = 0 := by
  let target := A.commonRadius x y
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  have heq : A.inclusion hx x.2 = A.inclusion hy y.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x y target hx hy le_rfl hxy
  rw [← A.toSeparatedDirectedPoint_eq_iff]
  rw [A.toSeparatedDirectedPoint_directedAbs_eq x target hx,
    A.toSeparatedDirectedPoint_directedAbs_eq y target hy, heq]

/-- A canonical directed sum may instead be computed after both arguments
are included into any larger common source ball. -/
theorem toSeparatedDirectedPoint_directedAdd_eq
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (target : BallRadius) (hcommon : A.commonRadius x y ≤ target) :
    A.toSeparatedDirectedPoint (A.directedAdd x y) =
      A.ballToSeparatedDirectedPoint (target + target)
        (A.ballAdd target
          (A.inclusion ((A.left_le_commonRadius x y).trans hcommon) x.2)
          (A.inclusion ((A.right_le_commonRadius x y).trans hcommon) y.2)) := by
  let source := A.commonRadius x y
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  change A.toSeparatedDirectedPoint
      ⟨source + source,
        A.ballAdd source (A.inclusion hx x.2) (A.inclusion hy y.2)⟩ =
    A.toSeparatedDirectedPoint
      ⟨target + target,
        A.ballAdd target
          (A.inclusion (hx.trans hcommon) x.2)
          (A.inclusion (hy.trans hcommon) y.2)⟩
  rw [← A.inclusion_trans hx hcommon,
    ← A.inclusion_trans hy hcommon,
    ← A.inclusion_ballAdd hcommon]
  exact (A.toSeparatedDirectedPoint_inclusion
    (add_le_add hcommon hcommon)
    (A.ballAdd source (A.inclusion hx x.2) (A.inclusion hy y.2))).symm

/-- A canonical directed infimum may be computed after moving both arguments
to any larger common source ball. -/
theorem toSeparatedDirectedPoint_directedInf_eq
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (target : BallRadius) (hcommon : A.commonRadius x y ≤ target) :
    A.toSeparatedDirectedPoint (A.directedInf x y) =
      A.ballToSeparatedDirectedPoint (target + target)
        (A.ballInf target
          (A.inclusion ((A.left_le_commonRadius x y).trans hcommon) x.2)
          (A.inclusion ((A.right_le_commonRadius x y).trans hcommon) y.2)) := by
  let source := A.commonRadius x y
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  change A.toSeparatedDirectedPoint
      ⟨source + source,
        A.ballInf source (A.inclusion hx x.2) (A.inclusion hy y.2)⟩ =
    A.toSeparatedDirectedPoint
      ⟨target + target,
        A.ballInf target
          (A.inclusion (hx.trans hcommon) x.2)
          (A.inclusion (hy.trans hcommon) y.2)⟩
  rw [← A.inclusion_trans hx hcommon,
    ← A.inclusion_trans hy hcommon,
    ← A.inclusion_ballInf hcommon]
  exact (A.toSeparatedDirectedPoint_inclusion
    (add_le_add hcommon hcommon)
    (A.ballInf source (A.inclusion hx x.2) (A.inclusion hy y.2))).symm

/-- A canonical directed supremum may be computed after moving both arguments
to any larger common source ball. -/
theorem toSeparatedDirectedPoint_directedSup_eq
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (target : BallRadius) (hcommon : A.commonRadius x y ≤ target) :
    A.toSeparatedDirectedPoint (A.directedSup x y) =
      A.ballToSeparatedDirectedPoint (target + target)
        (A.ballSup target
          (A.inclusion ((A.left_le_commonRadius x y).trans hcommon) x.2)
          (A.inclusion ((A.right_le_commonRadius x y).trans hcommon) y.2)) := by
  let source := A.commonRadius x y
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  change A.toSeparatedDirectedPoint
      ⟨source + source,
        A.ballSup source (A.inclusion hx x.2) (A.inclusion hy y.2)⟩ =
    A.toSeparatedDirectedPoint
      ⟨target + target,
        A.ballSup target
          (A.inclusion (hx.trans hcommon) x.2)
          (A.inclusion (hy.trans hcommon) y.2)⟩
  rw [← A.inclusion_trans hx hcommon,
    ← A.inclusion_trans hy hcommon,
    ← A.inclusion_ballSup hcommon]
  exact (A.toSeparatedDirectedPoint_inclusion
    (add_le_add hcommon hcommon)
    (A.ballSup source (A.inclusion hx x.2) (A.inclusion hy y.2))).symm

/-- A tagged scalar multiple may be evaluated in any larger certified output
ball without changing its separated value. -/
theorem toSeparatedDirectedPoint_directedSmul_eq
    (A : ClosedBallModel.{u}) (q : ℚ) (x : A.DirectedPoint)
    (output : BallRadius) (houtput : scalarRadius q x.1 ≤ output)
    (hbound : q.nnabs * ((x.1 : BallRadius) : ℕ) ≤
      ((output : BallRadius) : ℕ)) :
    A.toSeparatedDirectedPoint (A.directedSmul q x) =
      A.ballToSeparatedDirectedPoint output
        (A.ballSmul q x.1 output hbound x.2) := by
  rcases x with ⟨n, x⟩
  change A.toSeparatedDirectedPoint
      ⟨scalarRadius q n,
        A.ballSmul q n (scalarRadius q n) (scalarRadius_bound q n) x⟩ =
    A.toSeparatedDirectedPoint ⟨output, A.ballSmul q n output hbound x⟩
  rw [← A.inclusion_ballSmul q (scalarRadius_bound q n) houtput]
  exact (A.toSeparatedDirectedPoint_inclusion houtput
    (A.ballSmul q n (scalarRadius q n) (scalarRadius_bound q n) x)).symm

/-- Addition respects zero directed distance in both arguments. -/
theorem directedDistance_add_eq_zero_of_eq_zero
    (A : ClosedBallModel.{u}) (x x' y y' : A.DirectedPoint)
    (hxx' : A.directedDistance x x' = 0)
    (hyy' : A.directedDistance y y' = 0) :
    A.directedDistance (A.directedAdd x y) (A.directedAdd x' y') = 0 := by
  let cxx := A.commonRadius x x'
  let cyy := A.commonRadius y y'
  let target := cxx + cyy
  have hcxx : cxx ≤ target := (PNat.lt_add_right cxx cyy).le
  have hcyy : cyy ≤ target := (PNat.lt_add_left cyy cxx).le
  let hx : x.1 ≤ target := (A.left_le_commonRadius x x').trans hcxx
  let hx' : x'.1 ≤ target := (A.right_le_commonRadius x x').trans hcxx
  let hy : y.1 ≤ target := (A.left_le_commonRadius y y').trans hcyy
  let hy' : y'.1 ≤ target := (A.right_le_commonRadius y y').trans hcyy
  have heqx : A.inclusion hx x.2 = A.inclusion hx' x'.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x x' target hx hx' hcxx hxx'
  have heqy : A.inclusion hy y.2 = A.inclusion hy' y'.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero y y' target hy hy' hcyy hyy'
  have hxy : A.commonRadius x y ≤ target := by
    exact add_le_add (A.left_le_commonRadius x x')
      (A.left_le_commonRadius y y')
  have hxy' : A.commonRadius x' y' ≤ target := by
    exact add_le_add (A.right_le_commonRadius x x')
      (A.right_le_commonRadius y y')
  rw [← A.toSeparatedDirectedPoint_eq_iff]
  rw [A.toSeparatedDirectedPoint_directedAdd_eq x y target hxy,
    A.toSeparatedDirectedPoint_directedAdd_eq x' y' target hxy', heqx, heqy]

/-- Lattice infimum respects zero directed distance in both arguments. -/
theorem directedDistance_inf_eq_zero_of_eq_zero
    (A : ClosedBallModel.{u}) (x x' y y' : A.DirectedPoint)
    (hxx' : A.directedDistance x x' = 0)
    (hyy' : A.directedDistance y y' = 0) :
    A.directedDistance (A.directedInf x y) (A.directedInf x' y') = 0 := by
  let cxx := A.commonRadius x x'
  let cyy := A.commonRadius y y'
  let target := cxx + cyy
  have hcxx : cxx ≤ target := (PNat.lt_add_right cxx cyy).le
  have hcyy : cyy ≤ target := (PNat.lt_add_left cyy cxx).le
  let hx : x.1 ≤ target := (A.left_le_commonRadius x x').trans hcxx
  let hx' : x'.1 ≤ target := (A.right_le_commonRadius x x').trans hcxx
  let hy : y.1 ≤ target := (A.left_le_commonRadius y y').trans hcyy
  let hy' : y'.1 ≤ target := (A.right_le_commonRadius y y').trans hcyy
  have heqx : A.inclusion hx x.2 = A.inclusion hx' x'.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x x' target hx hx' hcxx hxx'
  have heqy : A.inclusion hy y.2 = A.inclusion hy' y'.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero y y' target hy hy' hcyy hyy'
  have hxy : A.commonRadius x y ≤ target := by
    exact add_le_add (A.left_le_commonRadius x x')
      (A.left_le_commonRadius y y')
  have hxy' : A.commonRadius x' y' ≤ target := by
    exact add_le_add (A.right_le_commonRadius x x')
      (A.right_le_commonRadius y y')
  rw [← A.toSeparatedDirectedPoint_eq_iff]
  rw [A.toSeparatedDirectedPoint_directedInf_eq x y target hxy,
    A.toSeparatedDirectedPoint_directedInf_eq x' y' target hxy', heqx, heqy]

/-- Lattice supremum respects zero directed distance in both arguments. -/
theorem directedDistance_sup_eq_zero_of_eq_zero
    (A : ClosedBallModel.{u}) (x x' y y' : A.DirectedPoint)
    (hxx' : A.directedDistance x x' = 0)
    (hyy' : A.directedDistance y y' = 0) :
    A.directedDistance (A.directedSup x y) (A.directedSup x' y') = 0 := by
  let cxx := A.commonRadius x x'
  let cyy := A.commonRadius y y'
  let target := cxx + cyy
  have hcxx : cxx ≤ target := (PNat.lt_add_right cxx cyy).le
  have hcyy : cyy ≤ target := (PNat.lt_add_left cyy cxx).le
  let hx : x.1 ≤ target := (A.left_le_commonRadius x x').trans hcxx
  let hx' : x'.1 ≤ target := (A.right_le_commonRadius x x').trans hcxx
  let hy : y.1 ≤ target := (A.left_le_commonRadius y y').trans hcyy
  let hy' : y'.1 ≤ target := (A.right_le_commonRadius y y').trans hcyy
  have heqx : A.inclusion hx x.2 = A.inclusion hx' x'.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x x' target hx hx' hcxx hxx'
  have heqy : A.inclusion hy y.2 = A.inclusion hy' y'.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero y y' target hy hy' hcyy hyy'
  have hxy : A.commonRadius x y ≤ target := by
    exact add_le_add (A.left_le_commonRadius x x')
      (A.left_le_commonRadius y y')
  have hxy' : A.commonRadius x' y' ≤ target := by
    exact add_le_add (A.right_le_commonRadius x x')
      (A.right_le_commonRadius y y')
  rw [← A.toSeparatedDirectedPoint_eq_iff]
  rw [A.toSeparatedDirectedPoint_directedSup_eq x y target hxy,
    A.toSeparatedDirectedPoint_directedSup_eq x' y' target hxy', heqx, heqy]

/-- Rational scalar multiplication respects zero directed distance. -/
theorem directedDistance_smul_eq_zero_of_eq_zero
    (A : ClosedBallModel.{u}) (q : ℚ) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedDistance (A.directedSmul q x) (A.directedSmul q y) = 0 := by
  let source := A.commonRadius x y
  let sx := scalarRadius q x.1
  let sy := scalarRadius q y.1
  let st := scalarRadius q source
  let output := sx + (sy + st)
  have hsx : sx ≤ output := (PNat.lt_add_right sx (sy + st)).le
  have hsy : sy ≤ output :=
    (PNat.lt_add_right sy st).le.trans
      (PNat.lt_add_left (sy + st) sx).le
  have hst : st ≤ output :=
    (PNat.lt_add_left st sy).le.trans
      (PNat.lt_add_left (sy + st) sx).le
  have hxBound : q.nnabs * ((x.1 : BallRadius) : ℕ) ≤
      ((output : BallRadius) : ℕ) :=
    (scalarRadius_bound q x.1).trans (by exact_mod_cast hsx)
  have hyBound : q.nnabs * ((y.1 : BallRadius) : ℕ) ≤
      ((output : BallRadius) : ℕ) :=
    (scalarRadius_bound q y.1).trans (by exact_mod_cast hsy)
  have htBound : q.nnabs * ((source : BallRadius) : ℕ) ≤
      ((output : BallRadius) : ℕ) :=
    (scalarRadius_bound q source).trans (by exact_mod_cast hst)
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  have heq : A.inclusion hx x.2 = A.inclusion hy y.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x y source hx hy le_rfl hxy
  rw [← A.toSeparatedDirectedPoint_eq_iff]
  rw [A.toSeparatedDirectedPoint_directedSmul_eq q x output hsx hxBound,
    A.toSeparatedDirectedPoint_directedSmul_eq q y output hsy hyBound,
    ← A.ballSmul_inclusion q hx hxBound htBound x.2,
    ← A.ballSmul_inclusion q hy hyBound htBound y.2, heq]

/-- Distinguished zero on the separated directed union. -/
def separatedZero (A : ClosedBallModel.{u}) : A.SeparatedDirectedPoint :=
  A.toSeparatedDirectedPoint A.directedZero

/-- The named zero in every typed ball maps to the descended zero. -/
@[simp]
theorem toSeparatedDirectedPoint_ballZero_eq_separatedZero
    (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.toSeparatedDirectedPoint ⟨n, A.ballZero n⟩ = A.separatedZero :=
  A.toSeparatedDirectedPoint_ballZero n

/-- Negation descended through metric separation. -/
def separatedNeg (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint :=
  Quotient.map' A.directedNeg fun x y hxy ↦ by
    have hxy0 : A.directedDistance x y = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x y).mp hxy
    exact (@Metric.inseparable_iff A.DirectedPoint _
      (A.directedNeg x) (A.directedNeg y)).mpr
      (A.directedDistance_neg_eq_zero_of_eq_zero x y hxy0)

/-- Addition descended through metric separation. -/
def separatedAdd (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint →
      A.SeparatedDirectedPoint :=
  Quotient.map₂ A.directedAdd fun x x' hxx' y y' hyy' ↦ by
    have hxx0 : A.directedDistance x x' = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x x').mp hxx'
    have hyy0 : A.directedDistance y y' = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ y y').mp hyy'
    exact (@Metric.inseparable_iff A.DirectedPoint _
      (A.directedAdd x y) (A.directedAdd x' y')).mpr
      (A.directedDistance_add_eq_zero_of_eq_zero x x' y y' hxx0 hyy0)

/-- Lattice absolute value descended through metric separation. -/
def separatedAbs (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint :=
  Quotient.map' A.directedAbs fun x y hxy ↦ by
    have hxy0 : A.directedDistance x y = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x y).mp hxy
    exact (@Metric.inseparable_iff A.DirectedPoint _
      (A.directedAbs x) (A.directedAbs y)).mpr
      (A.directedDistance_abs_eq_zero_of_eq_zero x y hxy0)

/-- Lattice infimum descended through metric separation. -/
def separatedInf (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint →
      A.SeparatedDirectedPoint :=
  Quotient.map₂ A.directedInf fun x x' hxx' y y' hyy' ↦ by
    have hxx0 : A.directedDistance x x' = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x x').mp hxx'
    have hyy0 : A.directedDistance y y' = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ y y').mp hyy'
    exact (@Metric.inseparable_iff A.DirectedPoint _
      (A.directedInf x y) (A.directedInf x' y')).mpr
      (A.directedDistance_inf_eq_zero_of_eq_zero x x' y y' hxx0 hyy0)

/-- Lattice supremum descended through metric separation. -/
def separatedSup (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint →
      A.SeparatedDirectedPoint :=
  Quotient.map₂ A.directedSup fun x x' hxx' y y' hyy' ↦ by
    have hxx0 : A.directedDistance x x' = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x x').mp hxx'
    have hyy0 : A.directedDistance y y' = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ y y').mp hyy'
    exact (@Metric.inseparable_iff A.DirectedPoint _
      (A.directedSup x y) (A.directedSup x' y')).mpr
      (A.directedDistance_sup_eq_zero_of_eq_zero x x' y y' hxx0 hyy0)

/-- Rational scalar multiplication descended through metric separation. -/
def separatedSmul (A : ClosedBallModel.{u}) (q : ℚ) :
    A.SeparatedDirectedPoint → A.SeparatedDirectedPoint :=
  Quotient.map' (A.directedSmul q) fun x y hxy ↦ by
    have hxy0 : A.directedDistance x y = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x y).mp hxy
    exact (@Metric.inseparable_iff A.DirectedPoint _
      (A.directedSmul q x) (A.directedSmul q y)).mpr
      (A.directedDistance_smul_eq_zero_of_eq_zero q x y hxy0)

@[simp]
theorem separatedNeg_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (x : A.DirectedPoint) :
    A.separatedNeg (A.toSeparatedDirectedPoint x) =
      A.toSeparatedDirectedPoint (A.directedNeg x) :=
  rfl

@[simp]
theorem separatedAdd_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint) :
    A.separatedAdd (A.toSeparatedDirectedPoint x)
        (A.toSeparatedDirectedPoint y) =
      A.toSeparatedDirectedPoint (A.directedAdd x y) :=
  rfl

@[simp]
theorem separatedAbs_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (x : A.DirectedPoint) :
    A.separatedAbs (A.toSeparatedDirectedPoint x) =
      A.toSeparatedDirectedPoint (A.directedAbs x) :=
  rfl

@[simp]
theorem separatedInf_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint) :
    A.separatedInf (A.toSeparatedDirectedPoint x)
        (A.toSeparatedDirectedPoint y) =
      A.toSeparatedDirectedPoint (A.directedInf x y) :=
  rfl

@[simp]
theorem separatedSup_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint) :
    A.separatedSup (A.toSeparatedDirectedPoint x)
        (A.toSeparatedDirectedPoint y) =
      A.toSeparatedDirectedPoint (A.directedSup x y) :=
  rfl

@[simp]
theorem separatedSmul_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (q : ℚ) (x : A.DirectedPoint) :
    A.separatedSmul q (A.toSeparatedDirectedPoint x) =
      A.toSeparatedDirectedPoint (A.directedSmul q x) :=
  rfl

end BanachLatticeTheory.ClosedBallModel

end

end Nakano.ContinuousLogic
