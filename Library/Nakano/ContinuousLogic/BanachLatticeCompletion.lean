import Nakano.ContinuousLogic.BanachLatticeOrder
import ContinuousLogic.CompletionLattice
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Completion of the reconstructed rational Banach lattice

This file begins the passage from the rational normed lattice reconstructed
from the closed-ball theory to a complete real normed space.  Real scalar
multiplication is not assumed: it is obtained by extending the rational
scalar orbit of each point along the dense embedding `ℚ → ℝ`.
-/

namespace Nakano.ContinuousLogic

noncomputable section

set_option maxHeartbeats 800000

open _root_.ContinuousLogic
open BanachLatticeTheory

namespace BanachLatticeTheory.ClosedBallModel

universe u

/-- The metric completion of the separated directed union. -/
abbrev CompletedSeparatedDirectedPoint (A : ClosedBallModel.{u}) :=
  UniformSpace.Completion A.SeparatedDirectedPoint

/-- The rational scalar orbit of one completed point is Lipschitz, with the
norm of that point as Lipschitz constant. -/
theorem lipschitzWith_rationalSmul_completed
    (A : ClosedBallModel.{u})
    (x : A.CompletedSeparatedDirectedPoint) :
    LipschitzWith ‖x‖₊ (fun q : ℚ => q • x) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm]
  calc
    ‖p • x - q • x‖ = ‖(p - q) • x‖ :=
      congrArg norm (sub_smul p q x).symm
    _ = ‖p - q‖ * ‖x‖ := norm_smul _ _
    _ = ‖x‖ * dist p q := by rw [dist_eq_norm, mul_comm]
    _ ≤ ↑‖x‖₊ * dist p q := by simp

/-- Real scalar multiplication on the completion, defined by continuity from
the rational scalar operations reconstructed from the theory. -/
def completedRealSmul (A : ClosedBallModel.{u}) (r : ℝ)
    (x : A.CompletedSeparatedDirectedPoint) :
    A.CompletedSeparatedDirectedPoint :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend
    (fun q : ℚ => q • x) r

/-- The extended real scalar orbit is uniformly continuous. -/
theorem uniformContinuous_completedRealSmul_left
    (A : ClosedBallModel.{u})
    (x : A.CompletedSeparatedDirectedPoint) :
    UniformContinuous (fun r : ℝ => A.completedRealSmul r x) := by
  exact uniformContinuous_uniformly_extend
    Rat.isUniformEmbedding_coe_real.isUniformInducing
    Rat.isDenseEmbedding_coe_real.dense
    (A.lipschitzWith_rationalSmul_completed x).uniformContinuous

/-- The extended action agrees with rational scalar multiplication on the
dense scalar subfield. -/
@[simp]
theorem completedRealSmul_ratCast (A : ClosedBallModel.{u}) (q : ℚ)
    (x : A.CompletedSeparatedDirectedPoint) :
    A.completedRealSmul (q : ℝ) x = q • x := by
  exact IsDenseInducing.extend_eq
    Rat.isDenseEmbedding_coe_real.isDenseInducing
    (A.lipschitzWith_rationalSmul_completed x).continuous q

/-- The extended action is additive in its vector argument. -/
theorem completedRealSmul_add (A : ClosedBallModel.{u}) (r : ℝ)
    (x y : A.CompletedSeparatedDirectedPoint) :
    A.completedRealSmul r (x + y) =
      A.completedRealSmul r x + A.completedRealSmul r y := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ?_ ?_) ?_
  · exact (A.uniformContinuous_completedRealSmul_left (x + y)).continuous
  · exact (A.uniformContinuous_completedRealSmul_left x).continuous.add
      (A.uniformContinuous_completedRealSmul_left y).continuous
  · intro q
    simp

/-- The extended action sends every scalar multiple of zero to zero. -/
theorem completedRealSmul_zero (A : ClosedBallModel.{u}) (r : ℝ) :
    A.completedRealSmul r 0 = 0 := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ?_ continuous_const) ?_
  · exact (A.uniformContinuous_completedRealSmul_left 0).continuous
  · intro q
    simp

/-- The extended scalar orbit is additive in the scalar. -/
theorem completedRealSmul_add_scalar (A : ClosedBallModel.{u})
    (r s : ℝ) (x : A.CompletedSeparatedDirectedPoint) :
    A.completedRealSmul (r + s) x =
      A.completedRealSmul r x + A.completedRealSmul s x := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ?_ ?_) ?_
  · exact (A.uniformContinuous_completedRealSmul_left x).continuous.comp
      (continuous_id.add continuous_const)
  · exact (A.uniformContinuous_completedRealSmul_left x).continuous.add
      continuous_const
  · intro q
    refine Rat.isDenseEmbedding_coe_real.dense.induction_on s
      (isClosed_eq ?_ ?_) ?_
    · exact (A.uniformContinuous_completedRealSmul_left x).continuous.comp
        (continuous_const.add continuous_id)
    · exact continuous_const.add
        (A.uniformContinuous_completedRealSmul_left x).continuous
    · intro p
      rw [← Rat.cast_add]
      simpa only [A.completedRealSmul_ratCast] using add_smul q p x

/-- Multiplication of real scalars agrees with iterated extended scalar
multiplication. -/
theorem completedRealSmul_mul (A : ClosedBallModel.{u})
    (r s : ℝ) (x : A.CompletedSeparatedDirectedPoint) :
    A.completedRealSmul (r * s) x =
      A.completedRealSmul r (A.completedRealSmul s x) := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ?_ ?_) ?_
  · exact (A.uniformContinuous_completedRealSmul_left x).continuous.comp
      (continuous_id.mul continuous_const)
  · exact A.uniformContinuous_completedRealSmul_left
      (A.completedRealSmul s x) |>.continuous
  · intro q
    refine Rat.isDenseEmbedding_coe_real.dense.induction_on s
      (isClosed_eq ?_ ?_) ?_
    · exact (A.uniformContinuous_completedRealSmul_left x).continuous.comp
        (continuous_const.mul continuous_id)
    · simpa only [A.completedRealSmul_ratCast] using
        (A.uniformContinuous_completedRealSmul_left x).continuous.const_smul q
    · intro p
      rw [← Rat.cast_mul]
      simpa only [A.completedRealSmul_ratCast] using mul_smul q p x

/-- The extended scalar `1` acts identically. -/
theorem completedRealSmul_one (A : ClosedBallModel.{u})
    (x : A.CompletedSeparatedDirectedPoint) :
    A.completedRealSmul 1 x = x := by
  simpa using A.completedRealSmul_ratCast 1 x

/-- The extended scalar `0` annihilates every point. -/
theorem completedRealSmul_zero_scalar (A : ClosedBallModel.{u})
    (x : A.CompletedSeparatedDirectedPoint) :
    A.completedRealSmul 0 x = 0 := by
  simpa using A.completedRealSmul_ratCast 0 x

/-- The metric completion carries the unique real module structure extending
the reconstructed rational action. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    SMul ℝ A.CompletedSeparatedDirectedPoint where
  smul := A.completedRealSmul

noncomputable instance (A : ClosedBallModel.{u}) :
    Module ℝ A.CompletedSeparatedDirectedPoint where
  one_smul := A.completedRealSmul_one
  mul_smul := A.completedRealSmul_mul
  smul_add := A.completedRealSmul_add
  smul_zero := A.completedRealSmul_zero
  add_smul := A.completedRealSmul_add_scalar
  zero_smul := A.completedRealSmul_zero_scalar

@[simp]
theorem real_smul_ratCast (A : ClosedBallModel.{u}) (q : ℚ)
    (x : A.CompletedSeparatedDirectedPoint) :
    (q : ℝ) • x = q • x :=
  A.completedRealSmul_ratCast q x

/-- The extended action has the exact norm expected of real scalar
multiplication. -/
theorem norm_completedRealSmul (A : ClosedBallModel.{u}) (r : ℝ)
    (x : A.CompletedSeparatedDirectedPoint) :
    ‖r • x‖ = ‖r‖ * ‖x‖ := by
  change ‖A.completedRealSmul r x‖ = ‖r‖ * ‖x‖
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ?_ ?_) ?_
  · exact continuous_norm.comp
      (A.uniformContinuous_completedRealSmul_left x).continuous
  · exact continuous_norm.mul continuous_const
  · intro q
    rw [A.completedRealSmul_ratCast, norm_smul,
      Rat.norm_cast_real]

/-- The completion is a real normed space; no real scalar operations were
present in the language or assumed on the separated union. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    NormedSpace ℝ A.CompletedSeparatedDirectedPoint where
  norm_smul_le r x := (A.norm_completedRealSmul r x).le

/-- The canonical rational-linear isometry from the reconstructed space into
its real completion. -/
def toCompletedSeparatedDirectedPoint (A : ClosedBallModel.{u}) :
    A.SeparatedDirectedPoint →ₗᵢ[ℚ]
      A.CompletedSeparatedDirectedPoint :=
  UniformSpace.Completion.toComplₗᵢ

/-- The reconstructed rational normed lattice is dense in its real
completion. -/
theorem denseRange_toCompletedSeparatedDirectedPoint
    (A : ClosedBallModel.{u}) :
    DenseRange A.toCompletedSeparatedDirectedPoint := by
  simpa only [toCompletedSeparatedDirectedPoint,
    UniformSpace.Completion.coe_toComplₗᵢ] using
    (UniformSpace.Completion.denseRange_coe :
      DenseRange ((↑) : A.SeparatedDirectedPoint →
        A.CompletedSeparatedDirectedPoint))

/-- Every point named in `B_n` has reconstructed norm at most `n`. -/
theorem ballNorm_le_radius (A : ClosedBallModel.{u})
    (n : BallRadius) (x : A.model.Carrier n) :
    A.ballNorm n x ≤ ((n : ℕ) : ℝ) := by
  unfold ballNorm
  calc
    ((n : ℕ) : ℝ) * (A.normalizedNorm n x : ℝ) ≤
        ((n : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (A.normalizedNorm n x).2.2 (by positivity)
    _ = ((n : ℕ) : ℝ) := mul_one _

/-- Fullness identifies every norm-bounded point of the separated union with
a point of the corresponding complete named sort. -/
theorem exists_ball_eq_of_norm_le (A : ClosedBallModel.{u})
    (n : BallRadius) [CompleteSpace (A.model.Carrier n)]
    (x : A.SeparatedDirectedPoint)
    (hx : ‖x‖ ≤ ((n : ℕ) : ℝ)) :
    ∃ y : A.model.Carrier n,
      A.ballToSeparatedDirectedPoint n y = x := by
  revert hx
  refine Quotient.inductionOn' x ?_
  rintro ⟨m, x⟩ hx
  by_cases hmn : m ≤ n
  · exact ⟨A.inclusion hmn x,
      A.ballToSeparatedDirectedPoint_inclusion hmn x⟩
  · have hnm : n ≤ m := le_of_not_ge hmn
    have hxBall : A.ballNorm m x ≤ ((n : ℕ) : ℝ) := by
      simpa only [A.norm_ballToSeparatedDirectedPoint] using hx
    have hmpos : 0 < ((m : ℕ) : ℝ) := by positivity
    have hnormalized :
        (A.normalizedNorm m x : ℝ) ≤ (radiusRatio hnm : ℝ) := by
      rw [radiusRatio_coe]
      simp only [radiusNNReal, NNReal.coe_natCast]
      apply (le_div_iff₀ hmpos).2
      simpa only [ballNorm, mul_comm] using hxBall
    exact A.exists_ball_eq_of_normalizedNorm_le hnm x hnormalized

/-- The canonical isometric map of a named sort into the completed real
space. -/
def ballToCompletedSeparatedDirectedPoint (A : ClosedBallModel.{u})
    (n : BallRadius) :
    A.model.Carrier n → A.CompletedSeparatedDirectedPoint :=
  fun x => (A.ballToSeparatedDirectedPoint n x :
    A.CompletedSeparatedDirectedPoint)

theorem ballToCompletedSeparatedDirectedPoint_isometry
    (A : ClosedBallModel.{u}) (n : BallRadius) :
    Isometry (A.ballToCompletedSeparatedDirectedPoint n) :=
  UniformSpace.Completion.coe_isometry.comp
    (A.ballToSeparatedDirectedPoint_isometry n)

/-- A complete named sort has closed image in the reconstructed completion. -/
theorem ballToCompletedSeparatedDirectedPoint_range_isClosed
    (A : ClosedBallModel.{u}) (n : BallRadius)
    [CompleteSpace (A.model.Carrier n)] :
    IsClosed (Set.range (A.ballToCompletedSeparatedDirectedPoint n)) := by
  letI : T0Space (A.model.Carrier n) :=
    ⟨fun {_ _} h => A.model.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (A.model.Carrier n) :=
    MetricSpace.ofT0PseudoMetricSpace (A.model.Carrier n)
  have hclosedEmbedding :
      Topology.IsClosedEmbedding
        (A.ballToCompletedSeparatedDirectedPoint n) :=
    (A.ballToCompletedSeparatedDirectedPoint_isometry n).isClosedEmbedding
  exact hclosedEmbedding.isClosed_range

/-- The image of a complete named sort is exactly the corresponding closed
ball of the reconstructed complete real normed space. -/
theorem range_ballToCompletedSeparatedDirectedPoint_eq_closedBall
    (A : ClosedBallModel.{u}) (n : BallRadius)
    [CompleteSpace (A.model.Carrier n)] :
    Set.range (A.ballToCompletedSeparatedDirectedPoint n) =
      Metric.closedBall 0 ((n : ℕ) : ℝ) := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint)‖ ≤ ((n : ℕ) : ℝ)
    rw [UniformSpace.Completion.norm_coe,
      A.norm_ballToSeparatedDirectedPoint]
    exact A.ballNorm_le_radius n x
  · intro z hz
    have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
    have hdense : Dense
        (Set.range ((↑) : A.SeparatedDirectedPoint →
          A.CompletedSeparatedDirectedPoint)) :=
      A.denseRange_toCompletedSeparatedDirectedPoint
    have hball : Metric.ball
        (0 : A.CompletedSeparatedDirectedPoint) ((n : ℕ) : ℝ) ⊆
        closure (Set.range
          (A.ballToCompletedSeparatedDirectedPoint n)) := by
      intro point hpoint
      have hinter := hdense.open_subset_closure_inter
        (Metric.isOpen_ball : IsOpen (Metric.ball
          (0 : A.CompletedSeparatedDirectedPoint) ((n : ℕ) : ℝ)))
      have hclosure : point ∈ closure
          (Metric.ball 0 ((n : ℕ) : ℝ) ∩
            Set.range ((↑) : A.SeparatedDirectedPoint →
              A.CompletedSeparatedDirectedPoint)) :=
        hinter hpoint
      apply closure_mono ?_ hclosure
      rintro target ⟨hsource, ⟨source, rfl⟩⟩
      rw [Metric.mem_ball, dist_zero_right,
        UniformSpace.Completion.norm_coe] at hsource
      obtain ⟨x, hx⟩ := A.exists_ball_eq_of_norm_le n source hsource.le
      refine ⟨x, ?_⟩
      change (A.ballToSeparatedDirectedPoint n x :
          A.CompletedSeparatedDirectedPoint) =
        (source : A.CompletedSeparatedDirectedPoint)
      exact congrArg ((↑) : A.SeparatedDirectedPoint →
        A.CompletedSeparatedDirectedPoint) hx
    have hclosedBall : Metric.closedBall
        (0 : A.CompletedSeparatedDirectedPoint) ((n : ℕ) : ℝ) ⊆
        closure (Set.range
          (A.ballToCompletedSeparatedDirectedPoint n)) := by
      rw [← closure_ball (0 : A.CompletedSeparatedDirectedPoint) hn]
      exact closure_minimal hball isClosed_closure
    have hzclosure := hclosedBall hz
    rw [(A.ballToCompletedSeparatedDirectedPoint_range_isClosed n).closure_eq]
      at hzclosure
    exact hzclosure

/-- Each complete named sort is isometric to the corresponding reconstructed
closed ball. -/
def ballIsometryEquivCompletedClosedBall (A : ClosedBallModel.{u})
    (n : BallRadius) [CompleteSpace (A.model.Carrier n)] :
    A.model.Carrier n ≃ᵢ
      Metric.closedBall
        (0 : A.CompletedSeparatedDirectedPoint) ((n : ℕ) : ℝ) where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨A.ballToCompletedSeparatedDirectedPoint n x, by
      rw [← A.range_ballToCompletedSeparatedDirectedPoint_eq_closedBall n]
      exact ⟨x, rfl⟩⟩)
    ⟨fun x y h => by
        apply A.model.eq_of_nndist_eq_zero
        have hvalue :
            A.ballToCompletedSeparatedDirectedPoint n x =
              A.ballToCompletedSeparatedDirectedPoint n y :=
          congrArg Subtype.val h
        rw [← (A.ballToCompletedSeparatedDirectedPoint_isometry n).nndist_eq,
          hvalue, nndist_self],
      fun point => by
        have hp : point.1 ∈ Set.range
            (A.ballToCompletedSeparatedDirectedPoint n) := by
          rw [A.range_ballToCompletedSeparatedDirectedPoint_eq_closedBall n]
          exact point.2
        obtain ⟨x, hx⟩ := hp
        exact ⟨x, Subtype.ext hx⟩⟩
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    exact (A.ballToCompletedSeparatedDirectedPoint_isometry n).dist_eq x y

@[simp]
theorem ballToCompleted_ballZero (A : ClosedBallModel.{u})
    (n : BallRadius) :
    A.ballToCompletedSeparatedDirectedPoint n (A.ballZero n) = 0 := by
  change (A.ballToSeparatedDirectedPoint n (A.ballZero n) :
    A.CompletedSeparatedDirectedPoint) = 0
  rw [A.ballToSeparatedDirectedPoint_ballZero,
    ← UniformSpace.Completion.coe_zero]
  rfl

@[simp]
theorem ballToCompleted_inclusion (A : ClosedBallModel.{u})
    {n m : BallRadius} (h : n ≤ m) (x : A.model.Carrier n) :
    A.ballToCompletedSeparatedDirectedPoint m (A.inclusion h x) =
      A.ballToCompletedSeparatedDirectedPoint n x := by
  exact congrArg ((↑) : A.SeparatedDirectedPoint →
    A.CompletedSeparatedDirectedPoint)
    (A.ballToSeparatedDirectedPoint_inclusion h x)

@[simp]
theorem ballToCompleted_ballSmul (A : ClosedBallModel.{u})
    (q : ℚ) (n m : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0))
    (x : A.model.Carrier n) :
    A.ballToCompletedSeparatedDirectedPoint m
        (A.ballSmul q n m h x) =
      (q : ℝ) • A.ballToCompletedSeparatedDirectedPoint n x := by
  rw [A.real_smul_ratCast]
  change (A.ballToSeparatedDirectedPoint m
      (A.ballSmul q n m h x) : A.CompletedSeparatedDirectedPoint) =
    q • (A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint)
  rw [← UniformSpace.Completion.coe_smul,
    A.separatedSmul_ballToSeparatedDirectedPoint_any q n m h]

@[simp]
theorem ballToCompleted_ballAdd (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.ballToCompletedSeparatedDirectedPoint (n + n)
        (A.ballAdd n x y) =
      A.ballToCompletedSeparatedDirectedPoint n x +
        A.ballToCompletedSeparatedDirectedPoint n y := by
  change (A.ballToSeparatedDirectedPoint (n + n) (A.ballAdd n x y) :
      A.CompletedSeparatedDirectedPoint) =
    (A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint) +
      A.ballToSeparatedDirectedPoint n y
  rw [← UniformSpace.Completion.coe_add]
  exact congrArg ((↑) : A.SeparatedDirectedPoint →
    A.CompletedSeparatedDirectedPoint)
    (A.separatedAdd_ballToSeparatedDirectedPoint n x y).symm

@[simp]
theorem normalizedNorm_eq_completed_norm_div
    (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) :
    (A.normalizedNorm n x : ℝ) =
      ‖A.ballToCompletedSeparatedDirectedPoint n x‖ / (n : ℕ) := by
  change (A.normalizedNorm n x : ℝ) =
    ‖(A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint)‖ / (n : ℕ)
  rw [UniformSpace.Completion.norm_coe,
    A.norm_ballToSeparatedDirectedPoint]
  unfold ballNorm
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Lattice absolute value on the reconstructed rational space is
nonexpansive. -/
theorem lipschitzWith_separatedLatticeAbs (A : ClosedBallModel.{u}) :
    LipschitzWith 1
      (fun x : A.SeparatedDirectedPoint => |x|) :=
  ContinuousLogic.CompletionLattice.lipschitzWith_latticeAbs_base

/-- Lattice absolute value extended continuously to the metric completion. -/
def completedLatticeAbs (A : ClosedBallModel.{u}) :
    A.CompletedSeparatedDirectedPoint →
      A.CompletedSeparatedDirectedPoint :=
  ContinuousLogic.CompletionLattice.latticeAbs

@[simp]
theorem completedLatticeAbs_coe (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    A.completedLatticeAbs x =
      (|x| : A.SeparatedDirectedPoint) := by
  exact ContinuousLogic.CompletionLattice.latticeAbs_coe x

/-- The extended absolute-value operation remains nonexpansive. -/
theorem lipschitzWith_completedLatticeAbs (A : ClosedBallModel.{u}) :
    LipschitzWith 1 A.completedLatticeAbs :=
  ContinuousLogic.CompletionLattice.lipschitzWith_latticeAbs

/-- Supremum on the completion, expressed using the continuously extended
absolute value. -/
def completedLatticeSup (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    A.CompletedSeparatedDirectedPoint :=
  ContinuousLogic.CompletionLattice.latticeSup x y

/-- Infimum on the completion, expressed using the continuously extended
absolute value. -/
def completedLatticeInf (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    A.CompletedSeparatedDirectedPoint :=
  ContinuousLogic.CompletionLattice.latticeInf x y

@[simp]
theorem completedLatticeSup_coe (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.completedLatticeSup x y =
      ((x ⊔ y : A.SeparatedDirectedPoint) :
        A.CompletedSeparatedDirectedPoint) := by
  exact ContinuousLogic.CompletionLattice.latticeSup_coe x y

@[simp]
theorem completedLatticeInf_coe (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    A.completedLatticeInf x y =
      ((x ⊓ y : A.SeparatedDirectedPoint) :
        A.CompletedSeparatedDirectedPoint) := by
  exact ContinuousLogic.CompletionLattice.latticeInf_coe x y

noncomputable instance (A : ClosedBallModel.{u}) :
    Max A.CompletedSeparatedDirectedPoint :=
  inferInstance

noncomputable instance (A : ClosedBallModel.{u}) :
    Min A.CompletedSeparatedDirectedPoint :=
  inferInstance

/-- Completed supremum is jointly continuous. -/
theorem continuous_completedLatticeSup (A : ClosedBallModel.{u}) :
    Continuous fun pair : A.CompletedSeparatedDirectedPoint ×
        A.CompletedSeparatedDirectedPoint => pair.1 ⊔ pair.2 := by
  exact ContinuousLogic.CompletionLattice.continuous_latticeSup

/-- Completed infimum is jointly continuous. -/
theorem continuous_completedLatticeInf (A : ClosedBallModel.{u}) :
    Continuous fun pair : A.CompletedSeparatedDirectedPoint ×
        A.CompletedSeparatedDirectedPoint => pair.1 ⊓ pair.2 := by
  exact ContinuousLogic.CompletionLattice.continuous_latticeInf

theorem completedLatticeSup_comm (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    x ⊔ y = y ⊔ x := by
  exact ContinuousLogic.CompletionLattice.latticeSup_comm x y

theorem completedLatticeInf_comm (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    x ⊓ y = y ⊓ x := by
  exact ContinuousLogic.CompletionLattice.latticeInf_comm x y

theorem completedLatticeSup_assoc (A : ClosedBallModel.{u})
    (x y z : A.CompletedSeparatedDirectedPoint) :
    x ⊔ y ⊔ z = x ⊔ (y ⊔ z) := by
  exact ContinuousLogic.CompletionLattice.latticeSup_assoc x y z

theorem completedLatticeInf_assoc (A : ClosedBallModel.{u})
    (x y z : A.CompletedSeparatedDirectedPoint) :
    x ⊓ y ⊓ z = x ⊓ (y ⊓ z) := by
  exact ContinuousLogic.CompletionLattice.latticeInf_assoc x y z

theorem completedLatticeSup_inf_self (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    x ⊔ x ⊓ y = x := by
  exact ContinuousLogic.CompletionLattice.latticeSup_inf_self x y

theorem completedLatticeInf_sup_self (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    x ⊓ (x ⊔ y) = x := by
  exact ContinuousLogic.CompletionLattice.latticeInf_sup_self x y

/-- The continuously extended operations make the completion a lattice. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    Lattice A.CompletedSeparatedDirectedPoint :=
  inferInstance

@[norm_cast]
theorem coe_completed_sup (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    ((x ⊔ y : A.SeparatedDirectedPoint) :
        A.CompletedSeparatedDirectedPoint) =
      (x : A.CompletedSeparatedDirectedPoint) ⊔ y :=
  ContinuousLogic.CompletionLattice.coe_sup x y

@[norm_cast]
theorem coe_completed_inf (A : ClosedBallModel.{u})
    (x y : A.SeparatedDirectedPoint) :
    ((x ⊓ y : A.SeparatedDirectedPoint) :
        A.CompletedSeparatedDirectedPoint) =
      (x : A.CompletedSeparatedDirectedPoint) ⊓ y :=
  ContinuousLogic.CompletionLattice.coe_inf x y

@[norm_cast]
theorem coe_completed_abs (A : ClosedBallModel.{u})
    (x : A.SeparatedDirectedPoint) :
    ((|x| : A.SeparatedDirectedPoint) :
        A.CompletedSeparatedDirectedPoint) =
      |(x : A.CompletedSeparatedDirectedPoint)| := by
  exact ContinuousLogic.CompletionLattice.coe_abs x

@[simp]
theorem ballToCompleted_ballInf (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.ballToCompletedSeparatedDirectedPoint (n + n)
        (A.ballInf n x y) =
      A.ballToCompletedSeparatedDirectedPoint n x ⊓
        A.ballToCompletedSeparatedDirectedPoint n y := by
  change (A.ballToSeparatedDirectedPoint (n + n) (A.ballInf n x y) :
      A.CompletedSeparatedDirectedPoint) =
    (A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint) ⊓
      A.ballToSeparatedDirectedPoint n y
  rw [← A.coe_completed_inf]
  exact congrArg ((↑) : A.SeparatedDirectedPoint →
    A.CompletedSeparatedDirectedPoint)
    (A.separatedInf_ballToSeparatedDirectedPoint n x y).symm

@[simp]
theorem ballToCompleted_ballSup (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.ballToCompletedSeparatedDirectedPoint (n + n)
        (A.ballSup n x y) =
      A.ballToCompletedSeparatedDirectedPoint n x ⊔
        A.ballToCompletedSeparatedDirectedPoint n y := by
  change (A.ballToSeparatedDirectedPoint (n + n) (A.ballSup n x y) :
      A.CompletedSeparatedDirectedPoint) =
    (A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint) ⊔
      A.ballToSeparatedDirectedPoint n y
  rw [← A.coe_completed_sup]
  exact congrArg ((↑) : A.SeparatedDirectedPoint →
    A.CompletedSeparatedDirectedPoint)
    (A.separatedSup_ballToSeparatedDirectedPoint n x y).symm

@[simp]
theorem ballToCompleted_ballAbs (A : ClosedBallModel.{u})
    (n : BallRadius) (x : A.model.Carrier n) :
    A.ballToCompletedSeparatedDirectedPoint n (A.ballAbs n x) =
      |A.ballToCompletedSeparatedDirectedPoint n x| := by
  change (A.ballToSeparatedDirectedPoint n (A.ballAbs n x) :
      A.CompletedSeparatedDirectedPoint) =
    |(A.ballToSeparatedDirectedPoint n x :
      A.CompletedSeparatedDirectedPoint)|
  rw [← A.coe_completed_abs]
  apply congrArg ((↑) : A.SeparatedDirectedPoint →
    A.CompletedSeparatedDirectedPoint)
  rw [A.abs_eq_separatedAbs,
    A.separatedAbs_ballToSeparatedDirectedPoint]

/-- The continuously extended absolute value is the absolute value of the
completed lattice. -/
theorem completedLatticeAbs_eq_abs (A : ClosedBallModel.{u})
    (x : A.CompletedSeparatedDirectedPoint) :
    A.completedLatticeAbs x = |x| := by
  exact ContinuousLogic.CompletionLattice.latticeAbs_eq_abs x

/-- Translation commutes with completed supremum. -/
theorem completedLatticeSup_add_right (A : ClosedBallModel.{u})
    (x y z : A.CompletedSeparatedDirectedPoint) :
    (x + z) ⊔ (y + z) = (x ⊔ y) + z := by
  exact ContinuousLogic.CompletionLattice.latticeSup_add_right x y z

/-- The completed lattice order is translation invariant. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    IsOrderedAddMonoid A.CompletedSeparatedDirectedPoint :=
  inferInstance

/-- Rational scalar multiplication commutes with the extended absolute-value
map on every completed point. -/
theorem completedLatticeAbs_smul_rat (A : ClosedBallModel.{u})
    (q : ℚ) (x : A.CompletedSeparatedDirectedPoint) :
    A.completedLatticeAbs (q • x) =
      |q| • A.completedLatticeAbs x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact A.lipschitzWith_completedLatticeAbs.continuous.comp
          (continuous_const_smul q)
      · exact A.lipschitzWith_completedLatticeAbs.continuous.const_smul |q|
  | ih x =>
      rw [← UniformSpace.Completion.coe_smul,
        A.completedLatticeAbs_coe, A.completedLatticeAbs_coe,
        ← UniformSpace.Completion.coe_smul]
      apply congrArg ((↑) : A.SeparatedDirectedPoint →
        A.CompletedSeparatedDirectedPoint)
      rw [A.abs_eq_separatedAbs, A.separatedAbs_smul,
        A.abs_eq_separatedAbs]

/-- Every real scalar commutes with completed absolute value after replacing
the scalar by its absolute value. -/
theorem completedLatticeAbs_smul (A : ClosedBallModel.{u})
    (r : ℝ) (x : A.CompletedSeparatedDirectedPoint) :
    A.completedLatticeAbs (r • x) =
      |r| • A.completedLatticeAbs x := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ?_ ?_) ?_
  · exact A.lipschitzWith_completedLatticeAbs.continuous.comp
      (A.uniformContinuous_completedRealSmul_left x).continuous
  · exact (A.uniformContinuous_completedRealSmul_left
      (A.completedLatticeAbs x)).continuous.comp continuous_abs
  · intro q
    rw [A.real_smul_ratCast]
    have h := A.completedLatticeAbs_smul_rat q x
    rw [h]
    have hcast : |(q : ℝ)| = ((|q| : ℚ) : ℝ) := by norm_cast
    rw [hcast, A.real_smul_ratCast]

/-- Nonnegative real scalars commute with completed absolute value. -/
theorem completedLatticeAbs_smul_of_nonneg (A : ClosedBallModel.{u})
    (r : ℝ) (hr : 0 ≤ r)
    (x : A.CompletedSeparatedDirectedPoint) :
    A.completedLatticeAbs (r • x) =
      r • A.completedLatticeAbs x := by
  rw [A.completedLatticeAbs_smul, abs_of_nonneg hr]

/-- Nonnegative real scalar multiplication preserves completed supremum. -/
theorem smul_completedLatticeSup_of_nonneg
    (A : ClosedBallModel.{u}) (r : ℝ) (hr : 0 ≤ r)
    (x y : A.CompletedSeparatedDirectedPoint) :
    r • (x ⊔ y) = r • x ⊔ r • y := by
  change r • A.completedLatticeSup x y =
    A.completedLatticeSup (r • x) (r • y)
  unfold completedLatticeSup ContinuousLogic.CompletionLattice.latticeSup
  rw [show r • y - r • x = r • (y - x) by module]
  have habs := A.completedLatticeAbs_smul_of_nonneg r hr (y - x)
  change ContinuousLogic.CompletionLattice.latticeAbs (r • (y - x)) =
    r • ContinuousLogic.CompletionLattice.latticeAbs (y - x) at habs
  rw [habs]
  module

noncomputable instance (A : ClosedBallModel.{u}) :
    PosSMulMono ℝ A.CompletedSeparatedDirectedPoint where
  smul_le_smul_of_nonneg_left := by
    intro r hr x y hxy
    change r • x ⊔ r • y = r • y
    rw [← A.smul_completedLatticeSup_of_nonneg r hr, hxy]

noncomputable instance (A : ClosedBallModel.{u}) :
    SMulPosMono ℝ A.CompletedSeparatedDirectedPoint where
  smul_le_smul_of_nonneg_right := by
    intro x hx r s hrs
    have correctionNonnegative :
        0 ≤ (s - r) • x :=
      smul_nonneg (sub_nonneg.mpr hrs) hx
    calc
      r • x ≤ r • x + (s - r) • x :=
        le_add_of_nonneg_right correctionNonnegative
      _ = s • x := by module

/-- The completed lattice order is compatible with real scalar
multiplication. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    IsOrderedModule ℝ A.CompletedSeparatedDirectedPoint where
  toPosSMulMono := inferInstance
  toSMulPosMono := inferInstance

/-- Lattice absolute value is continuous on the completed lattice. -/
theorem continuous_completed_abs (A : ClosedBallModel.{u}) :
    Continuous fun x : A.CompletedSeparatedDirectedPoint => |x| := by
  exact ContinuousLogic.CompletionLattice.continuous_abs

/-- Lattice absolute value preserves the completed norm. -/
theorem norm_completed_abs (A : ClosedBallModel.{u})
    (x : A.CompletedSeparatedDirectedPoint) :
    ‖|x|‖ = ‖x‖ := by
  exact ContinuousLogic.CompletionLattice.norm_abs x

/-- The norm of the two-sided lattice clamp of `x` by `|y|` is bounded by
the norm of `y`.  This density-stable inequality transports solidity to the
completion. -/
theorem norm_completed_clamp_le (A : ClosedBallModel.{u})
    (x y : A.CompletedSeparatedDirectedPoint) :
    ‖(x ⊓ |y|) ⊔ -|y|‖ ≤ ‖y‖ := by
  exact ContinuousLogic.CompletionLattice.norm_clamp_le x y

/-- The solid norm of the reconstructed rational lattice remains solid after
metric completion. -/
noncomputable instance (A : ClosedBallModel.{u}) :
    HasSolidNorm A.CompletedSeparatedDirectedPoint :=
  inferInstance

/-- The original complete many-ball model is isomorphic to the canonical
closed-ball presentation of its reconstructed complete real Banach lattice. -/
def reconstructionIsomorphism (A : ClosedBallModel.{u})
    [∀ n, CompleteSpace (A.model.Carrier n)] :
    _root_.ContinuousLogic.Isomorphism A.model.toPrestructure
      (standardBanachLatticeStructure
        (E := A.CompletedSeparatedDirectedPoint)).toPrestructure where
  toEmbedding :=
    { toFun := fun n x =>
        ⟨A.ballToCompletedSeparatedDirectedPoint n x, by
          change ‖(A.ballToSeparatedDirectedPoint n x :
            A.CompletedSeparatedDirectedPoint)‖ ≤
              (((show BallRadius from n) : ℕ) : ℝ)
          rw [UniformSpace.Completion.norm_coe,
            A.norm_ballToSeparatedDirectedPoint]
          exact A.ballNorm_le_radius n x⟩
      isometry := fun n => by
        apply Isometry.of_dist_eq
        intro x y
        change dist (A.ballToCompletedSeparatedDirectedPoint n x)
            (A.ballToCompletedSeparatedDirectedPoint n y) = dist x y
        exact (A.ballToCompletedSeparatedDirectedPoint_isometry n).dist_eq x y
      map_function := by
        intro arity domain codomain symbol arguments
        change (Fin arity → BallRadius) at domain
        change BallRadius at codomain
        cases symbol with
        | zero =>
            have harguments : arguments = fun i => Fin.elim0 i := by
              funext i
              exact Fin.elim0 i
            rw [harguments]
            apply Subtype.ext
            change A.ballToCompletedSeparatedDirectedPoint codomain
                (A.model.functionInterpretation (.zero codomain)
                  (fun i => Fin.elim0 i)) = 0
            have hzero :
                A.model.functionInterpretation (.zero codomain)
                    (fun i => Fin.elim0 i) = A.ballZero codomain := by
              unfold ClosedBallModel.ballZero BanachLatticeTerm.zero
              simp only [Term.realize]
              congr 1
              funext i
              exact Fin.elim0 i
            rw [hzero]
            exact A.ballToCompleted_ballZero codomain
        | inclusion h =>
            let x := arguments 0
            have harguments : arguments = fun _ => x := by
              funext i
              fin_cases i
              rfl
            rw [harguments]
            apply Subtype.ext
            change A.ballToCompletedSeparatedDirectedPoint _
                (A.inclusion h x) =
              A.ballToCompletedSeparatedDirectedPoint _ x
            exact A.ballToCompleted_inclusion h x
        | smul q n m h =>
            let x := arguments 0
            have harguments : arguments = fun _ => x := by
              funext i
              fin_cases i
              rfl
            rw [harguments]
            apply Subtype.ext
            change A.ballToCompletedSeparatedDirectedPoint codomain
                (A.ballSmul q n codomain h x) =
              (q : ℝ) • A.ballToCompletedSeparatedDirectedPoint n
                x
            exact A.ballToCompleted_ballSmul q n codomain h x
        | add n =>
            let x := arguments 0
            let y := arguments 1
            let canonical : A.model.Assignment (![n, n]) :=
              fun i => Fin.cases x
                (fun j => Fin.cases y (fun k => Fin.elim0 k) j) i
            have harguments : arguments = canonical := by
              funext i
              fin_cases i <;> rfl
            rw [harguments]
            dsimp [canonical]
            apply Subtype.ext
            simp only [standardBanachLatticeStructure,
              standardFunctionInterpretation, ballAdd_val]
            change A.ballToCompletedSeparatedDirectedPoint (n + n)
                (A.model.functionInterpretation (.add n) canonical) =
              A.ballToCompletedSeparatedDirectedPoint n x +
                A.ballToCompletedSeparatedDirectedPoint n y
            have hopen : A.model.functionInterpretation (.add n) canonical =
                A.ballAdd n x y := by
              unfold ClosedBallModel.ballAdd BanachLatticeTerm.add
              simp only [Term.realize]
              congr 1
              funext i
              fin_cases i <;> rfl
            rw [hopen]
            exact A.ballToCompleted_ballAdd n x y
        | inf n =>
            let x := arguments 0
            let y := arguments 1
            let canonical : A.model.Assignment (![n, n]) :=
              fun i => Fin.cases x
                (fun j => Fin.cases y (fun k => Fin.elim0 k) j) i
            have harguments : arguments = canonical := by
              funext i
              fin_cases i <;> rfl
            rw [harguments]
            dsimp [canonical]
            apply Subtype.ext
            simp only [standardBanachLatticeStructure,
              standardFunctionInterpretation, ballInf_val]
            change A.ballToCompletedSeparatedDirectedPoint (n + n)
                (A.model.functionInterpretation (.inf n) canonical) =
              A.ballToCompletedSeparatedDirectedPoint n x ⊓
                A.ballToCompletedSeparatedDirectedPoint n y
            have hopen : A.model.functionInterpretation (.inf n) canonical =
                A.ballInf n x y := by
              unfold ClosedBallModel.ballInf BanachLatticeTerm.inf
              simp only [Term.realize]
              congr 1
              funext i
              fin_cases i <;> rfl
            rw [hopen]
            exact A.ballToCompleted_ballInf n x y
        | sup n =>
            let x := arguments 0
            let y := arguments 1
            let canonical : A.model.Assignment (![n, n]) :=
              fun i => Fin.cases x
                (fun j => Fin.cases y (fun k => Fin.elim0 k) j) i
            have harguments : arguments = canonical := by
              funext i
              fin_cases i <;> rfl
            rw [harguments]
            dsimp [canonical]
            apply Subtype.ext
            simp only [standardBanachLatticeStructure,
              standardFunctionInterpretation, ballSup_val]
            change A.ballToCompletedSeparatedDirectedPoint (n + n)
                (A.model.functionInterpretation (.sup n) canonical) =
              A.ballToCompletedSeparatedDirectedPoint n x ⊔
                A.ballToCompletedSeparatedDirectedPoint n y
            have hopen : A.model.functionInterpretation (.sup n) canonical =
                A.ballSup n x y := by
              unfold ClosedBallModel.ballSup BanachLatticeTerm.sup
              simp only [Term.realize]
              congr 1
              funext i
              fin_cases i <;> rfl
            rw [hopen]
            exact A.ballToCompleted_ballSup n x y
        | abs =>
            let x := arguments 0
            have harguments : arguments = fun _ => x := by
              funext i
              fin_cases i
              rfl
            rw [harguments]
            apply Subtype.ext
            change A.ballToCompletedSeparatedDirectedPoint codomain
                (A.ballAbs codomain x) =
              |A.ballToCompletedSeparatedDirectedPoint codomain x|
            exact A.ballToCompleted_ballAbs codomain x
      map_predicate := by
        intro arity domain symbol arguments
        change (Fin arity → BallRadius) at domain
        cases symbol with
        | norm n =>
            let x := arguments 0
            have harguments : arguments = fun _ => x := by
              funext i
              fin_cases i
              rfl
            rw [harguments]
            apply Subtype.ext
            change (A.normalizedNorm n x : ℝ) =
              ‖A.ballToCompletedSeparatedDirectedPoint n
                x‖ / (n : ℕ)
            exact A.normalizedNorm_eq_completed_norm_div n x }
  bijective := fun n => by
    constructor
    · intro x y hxy
      apply A.model.eq_of_nndist_eq_zero
      rw [← (A.ballToCompletedSeparatedDirectedPoint_isometry n).nndist_eq]
      have hvalue : A.ballToCompletedSeparatedDirectedPoint n x =
          A.ballToCompletedSeparatedDirectedPoint n y := by
        exact congrArg Subtype.val hxy
      rw [hvalue, nndist_self]
    · intro point
      have hp : point.1 ∈ Metric.closedBall
          (0 : A.CompletedSeparatedDirectedPoint)
            (((show BallRadius from n) : ℕ) : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact point.2
      rw [← A.range_ballToCompletedSeparatedDirectedPoint_eq_closedBall n]
        at hp
      obtain ⟨x, hx⟩ := hp
      exact ⟨x, Subtype.ext hx⟩

/-- Converse reconstruction for the literal closed-ball core: every model
with complete named sorts presents the complete real Banach lattice obtained
from its separated directed union. -/
theorem presents_reconstructedBanachLattice (A : ClosedBallModel.{u})
    [∀ n, CompleteSpace (A.model.Carrier n)] :
    PresentsBanachLattice (E := A.CompletedSeparatedDirectedPoint)
      A.model :=
  ⟨A.reconstructionIsomorphism⟩

end BanachLatticeTheory.ClosedBallModel

namespace BanachLatticeTheory

/-- The manuscript's recursive Banach-lattice theory.  This public name is
introduced only after the converse presentation theorem has been proved. -/
abbrev Sigma_BL := closedBallCoreTheory

end BanachLatticeTheory

end

end Nakano.ContinuousLogic
