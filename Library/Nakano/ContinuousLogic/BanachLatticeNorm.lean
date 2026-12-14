import Nakano.ContinuousLogic.BanachLatticeAlgebra

/-!
# The norm on the separated closed-ball directed union

The logical norm predicate is normalized separately on every ball sort.  This
file removes that normalization, descends the resulting value through the
directed union, and proves that it induces the metric already carried by the
separation quotient.  The normed rational vector-space instances are installed
only after those facts have been derived from the literal norm schemes.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic
open BanachLatticeTheory

namespace BanachLatticeTheory.ClosedBallModel

universe u

/-- The radius-free norm value represented by the normalized norm predicate
on one ball. -/
def ballNorm (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) : ℝ :=
  (n : ℕ) * (A.normalizedNorm n x : ℝ)

theorem ballNorm_nonneg (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) : 0 ≤ A.ballNorm n x := by
  exact mul_nonneg (by positivity) (A.normalizedNorm n x).2.1

/-- Enlarging a representative's ball does not change its unnormalized norm. -/
@[simp]
theorem ballNorm_inclusion (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x : A.model.Carrier n) :
    A.ballNorm m (A.inclusion h x) = A.ballNorm n x := by
  have hsatisfied := A.models
    (CrossSortAxiom.condition (.normCoherence n m h)) (by
      simp [closedBallCoreTheory, crossSortTheory])
  rw [CrossSortAxiom.condition,
    universalFormulaEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := congrArg (fun value : TruthValue ↦ (value : ℝ))
    (hsatisfied (fun _ ↦ x))
  simp only [BanachLatticeFormula.norm, Formula.realize,
    Formula.realize_scale, TruthValue.coe_product] at heq
  change (A.normalizedNorm m (A.inclusion h x) : ℝ) =
    (radiusRatio h : ℝ) * (A.normalizedNorm n x : ℝ) at heq
  unfold ballNorm
  rw [heq, radiusRatio_coe]
  have hm : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  simp only [radiusNNReal, NNReal.coe_natCast]
  field_simp [hm]

/-- The unnormalized logical norm of a tagged directed-union representative. -/
def directedNorm (A : ClosedBallModel.{u}) : A.DirectedPoint → ℝ
  | ⟨n, x⟩ => A.ballNorm n x

theorem directedNorm_nonneg (A : ClosedBallModel.{u})
    (x : A.DirectedPoint) : 0 ≤ A.directedNorm x := by
  rcases x with ⟨n, x⟩
  exact A.ballNorm_nonneg n x

/-- Named inclusions preserve the norm of tagged representatives. -/
@[simp]
theorem directedNorm_inclusion (A : ClosedBallModel.{u})
    {n m : BallRadius} (h : n ≤ m) (x : A.model.Carrier n) :
    A.directedNorm ⟨m, A.inclusion h x⟩ = A.directedNorm ⟨n, x⟩ :=
  A.ballNorm_inclusion h x

/-- Zero directed distance forces equality of unnormalized norm values. -/
theorem directedNorm_eq_of_directedDistance_eq_zero
    (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (hxy : A.directedDistance x y = 0) :
    A.directedNorm x = A.directedNorm y := by
  let target := A.commonRadius x y
  let hx := A.left_le_commonRadius x y
  let hy := A.right_le_commonRadius x y
  have heq : A.inclusion hx x.2 = A.inclusion hy y.2 :=
    A.inclusion_eq_of_directedDistance_eq_zero x y target hx hy le_rfl hxy
  calc
    A.directedNorm x =
        A.directedNorm ⟨target, A.inclusion hx x.2⟩ :=
      (A.directedNorm_inclusion hx x.2).symm
    _ = A.directedNorm ⟨target, A.inclusion hy y.2⟩ := by rw [heq]
    _ = A.directedNorm y := A.directedNorm_inclusion hy y.2

/-- The radius-free logical norm descended through metric separation. -/
def separatedNorm (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint → ℝ :=
  Quotient.lift A.directedNorm fun x y hxy ↦ by
    have hzero : A.directedDistance x y = 0 :=
      (@Metric.inseparable_iff A.DirectedPoint _ x y).mp hxy
    exact A.directedNorm_eq_of_directedDistance_eq_zero x y hzero

@[simp]
theorem separatedNorm_toSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (x : A.DirectedPoint) :
    A.separatedNorm (A.toSeparatedDirectedPoint x) = A.directedNorm x :=
  rfl

@[simp]
theorem separatedNorm_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (n : BallRadius) (x : A.model.Carrier n) :
    A.separatedNorm (A.ballToSeparatedDirectedPoint n x) = A.ballNorm n x :=
  rfl

theorem separatedNorm_nonneg (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) : 0 ≤ A.separatedNorm x := by
  refine Quotient.inductionOn' x ?_
  exact A.directedNorm_nonneg

/-- The literal norm-zero sentence after undoing ball normalization. -/
@[simp]
theorem ballNorm_zero (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.ballNorm n (A.ballZero n) = 0 := by
  have hsatisfied := A.models
    (NormMetricAxiom.condition (.zero n)) (by
      simp [closedBallCoreTheory, normMetricTheory])
  rw [NormMetricAxiom.condition,
    universalFormulaEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := congrArg (fun value : TruthValue ↦ (value : ℝ))
    (hsatisfied (fun i ↦ Fin.elim0 i))
  simp only [BanachLatticeFormula.norm, Formula.realize,
    A.realize_zero_eq_ballZero, trueValue_coe] at heq
  change (A.normalizedNorm n (A.ballZero n) : ℝ) = 0 at heq
  simp [ballNorm, heq]

/-- Rational scalar multiplication has the exact unnormalized norm expected
from its magnitude. -/
@[simp]
theorem ballNorm_smul (A : ClosedBallModel.{u}) (q : ℚ)
    {n m : BallRadius}
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.ballNorm m (A.ballSmul q n m h x) =
      ((q.nnabs : ℚ≥0) : ℝ) * A.ballNorm n x := by
  have hsatisfied := A.models
    (NormAxiom.condition (.scalarHomogeneity q n m h)) (by
      simp [closedBallCoreTheory, normAxiomTheory])
  rw [NormAxiom.condition,
    universalFormulaEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := congrArg (fun value : TruthValue ↦ (value : ℝ))
    (hsatisfied (fun _ ↦ x))
  simp only [BanachLatticeFormula.norm, Formula.realize,
    Formula.realize_scale, TruthValue.coe_product,
    A.realize_smul_eq_ballSmul] at heq
  change (A.normalizedNorm m (A.ballSmul q n m h x) : ℝ) =
    (scalarNormRatio q n m h : ℝ) *
      (A.normalizedNorm n x : ℝ) at heq
  unfold ballNorm
  rw [heq, scalarNormRatio_coe]
  have hm : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  field_simp [hm]

/-- The literal normalized triangle scheme becomes the ordinary triangle
inequality after undoing the ball radii. -/
theorem ballNorm_add_le (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    A.ballNorm (n + n) (A.ballAdd n x y) ≤
      A.ballNorm n x + A.ballNorm n y := by
  have hsatisfied := A.models
    (NormAxiom.condition (.triangle n)) (by
      simp [closedBallCoreTheory, normAxiomTheory])
  rw [NormAxiom.condition,
    universalFormulaLeCondition_satisfiedBy_iff] at hsatisfied
  have h := hsatisfied ![x, y]
  change (A.normalizedNorm (n + n) (A.ballAdd n x y) : ℝ) ≤
    ((A.normalizedNorm n x : ℝ) +
      (A.normalizedNorm n y : ℝ)) / 2 at h
  unfold ballNorm
  simp only [PNat.add_coe, Nat.cast_add]
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  nlinarith

/-- The literal norm/metric compatibility sentence, with both normalizations
cancelled, says that typed distance is the norm of typed subtraction. -/
theorem dist_eq_ballNorm_sub (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    dist x y = A.ballNorm (n + n) (A.ballAdd n x (A.ballNeg n y)) := by
  have hsatisfied := A.models
    (NormMetricAxiom.condition (.metricCompatibility n)) (by
      simp [closedBallCoreTheory, normMetricTheory])
  rw [NormMetricAxiom.condition,
    universalFormulaEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := congrArg (fun value : TruthValue ↦ (value : ℝ))
    (hsatisfied ![x, y])
  simp only [Formula.realize, normalizedDistance_coe,
    BanachLatticeFormula.norm, BanachLatticeTerm.sub,
    A.realize_add_eq_ballAdd, A.realize_neg_eq_ballNeg] at heq
  change (nndist x y : ℝ) / (ballMetricBound n : ℝ) =
    (A.normalizedNorm (n + n) (A.ballAdd n x (A.ballNeg n y)) : ℝ) at heq
  rw [coe_nndist] at heq
  unfold ballNorm
  unfold ballMetricBound radiusNNReal at heq
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
    PNat.add_coe, Nat.cast_add] at heq ⊢
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  field_simp [hn] at heq
  nlinarith

/-- Equivalent typed form using the `-x + y` convention of Mathlib's normed
additive groups. -/
theorem dist_eq_ballNorm_neg_add (A : ClosedBallModel.{u}) (n : BallRadius)
    (x y : A.model.Carrier n) :
    dist x y = A.ballNorm (n + n) (A.ballAdd n (A.ballNeg n x) y) := by
  rw [dist_comm, A.dist_eq_ballNorm_sub n y x, A.ballAdd_comm]

/-- Descended negation on a representative from one named ball. -/
@[simp]
theorem separatedNeg_ballToSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) (n : BallRadius) (x : A.model.Carrier n) :
    A.separatedNeg (A.ballToSeparatedDirectedPoint n x) =
      A.ballToSeparatedDirectedPoint n (A.ballNeg n x) :=
  rfl

/-- The quotient metric is induced by the descended logical norm, in the
standard `-x + y` convention. -/
theorem dist_eq_separatedNorm_neg_add (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    dist x y = A.separatedNorm (A.separatedAdd (A.separatedNeg x) y) := by
  refine Quotient.inductionOn' x ?_
  rintro ⟨n, x⟩
  refine Quotient.inductionOn' y ?_
  rintro ⟨m, y⟩
  let target := n + m
  let hx : n ≤ target := (PNat.lt_add_right n m).le
  let hy : m ≤ target := (PNat.lt_add_left m n).le
  change dist (A.ballToSeparatedDirectedPoint n x)
      (A.ballToSeparatedDirectedPoint m y) =
    A.separatedNorm
      (A.separatedAdd
        (A.separatedNeg (A.ballToSeparatedDirectedPoint n x))
        (A.ballToSeparatedDirectedPoint m y))
  rw [← A.ballToSeparatedDirectedPoint_inclusion hx x,
    ← A.ballToSeparatedDirectedPoint_inclusion hy y,
    A.separatedNeg_ballToSeparatedDirectedPoint,
    A.separatedAdd_ballToSeparatedDirectedPoint,
    A.separatedNorm_ballToSeparatedDirectedPoint,
    A.dist_ballToSeparatedDirectedPoint (le_refl target),
    A.inclusion_refl]
  exact A.dist_eq_ballNorm_neg_add target
    (A.inclusion hx x) (A.inclusion hy y)

/-- The directed logical norm is exactly homogeneous under every rational
scalar operation. -/
theorem directedNorm_smul (A : ClosedBallModel.{u}) (q : ℚ)
    (x : A.DirectedPoint) :
    A.directedNorm (A.directedSmul q x) =
      ((q.nnabs : ℚ≥0) : ℝ) * A.directedNorm x := by
  rcases x with ⟨n, x⟩
  exact A.ballNorm_smul q (scalarRadius_bound q n) x

/-- The descended logical norm is exactly homogeneous under every rational
scalar operation. -/
theorem separatedNorm_smul (A : ClosedBallModel.{u}) (q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    A.separatedNorm (A.separatedSmul q x) =
      ((q.nnabs : ℚ≥0) : ℝ) * A.separatedNorm x := by
  refine Quotient.inductionOn' x ?_
  intro x
  change A.separatedNorm
      (A.separatedSmul q (A.toSeparatedDirectedPoint x)) =
    ((q.nnabs : ℚ≥0) : ℝ) *
      A.separatedNorm (A.toSeparatedDirectedPoint x)
  rw [A.separatedSmul_toSeparatedDirectedPoint,
    A.separatedNorm_toSeparatedDirectedPoint,
    A.separatedNorm_toSeparatedDirectedPoint]
  exact A.directedNorm_smul q x

/-- The descended logical norm supplies the norm operation on the separated
directed union. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    Norm A.SeparatedDirectedPoint where
  norm := A.separatedNorm

/-- The separated directed union is a normed additive commutative group with
its pre-existing quotient metric unchanged. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    NormedAddCommGroup A.SeparatedDirectedPoint where
  dist_eq x y := A.dist_eq_separatedNorm_neg_add x y

@[simp]
theorem norm_ballToSeparatedDirectedPoint (A : ClosedBallModel.{u})
    (n : BallRadius) (x : A.model.Carrier n) :
    ‖A.ballToSeparatedDirectedPoint n x‖ = A.ballNorm n x :=
  rfl

/-- Rational scalar multiplication scales the reconstructed norm by the
ordinary norm of the rational scalar. -/
theorem norm_separatedSmul (A : ClosedBallModel.{u}) (q : ℚ)
    (x : A.SeparatedDirectedPoint) :
    ‖q • x‖ = ‖q‖ * ‖x‖ := by
  change A.separatedNorm (A.separatedSmul q x) = ‖q‖ * A.separatedNorm x
  rw [A.separatedNorm_smul]
  congr 1
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]
  norm_cast

/-- The rational module on the separated directed union is compatible with
the reconstructed norm. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    NormedSpace ℚ A.SeparatedDirectedPoint where
  norm_smul_le q x := (A.norm_separatedSmul q x).le

end BanachLatticeTheory.ClosedBallModel

end

end Nakano.ContinuousLogic
