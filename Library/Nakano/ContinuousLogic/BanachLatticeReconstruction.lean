import Nakano.ContinuousLogic.BanachLatticeTheory
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Converse reconstruction of closed-ball models

This module begins the converse half of the real Banach-lattice theory.  A
separated model of the literal closed-ball core has named isometric coherent
inclusions.  Their sigma-type union therefore carries a target-independent
pseudometric, whose metric separation receives an isometric map from every
typed ball.

The first use of the existential fullness scheme is also proved here: if a
point represented in `B_m` satisfies the normalized norm bound for `B_n`, its
image in the separated union already comes from `B_n`, provided that source
sort is complete.  Algebraic operations and the completion of this union are
developed in later reconstruction slices.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic
open scoped NNReal

namespace BanachLatticeTheory

universe u

/-- A separated model of the current literal closed-ball theory.  Completeness
of individual sorts is requested only by the reconstruction theorems that use
it. -/
structure ClosedBallModel where
  model : Structure.{0, 0, 0, u} banachLatticeSignature
  models : Theory.Models closedBallCoreTheory model.toPrestructure

/-- Every complete real Banach lattice supplies a model package for the
converse construction. -/
def standardClosedBallModel
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E]
    [IsOrderedModule ℝ E] [HasSolidNorm E] : ClosedBallModel.{u} where
  model := standardBanachLatticeStructure (E := E)
  models := standard_models_closedBallCoreTheory

namespace ClosedBallModel

/-- Interpretation of the named inclusion from `B_n` to `B_m`. -/
def inclusion (A : ClosedBallModel.{u}) {n m : BallRadius} (h : n ≤ m) :
    A.model.Carrier n → A.model.Carrier m :=
  fun x ↦ A.model.functionInterpretation (.inclusion h) (fun _ ↦ x)

/-- Interpretation of the normalized norm predicate on one abstract ball. -/
def normalizedNorm (A : ClosedBallModel.{u}) (n : BallRadius) :
    A.model.Carrier n → TruthValue :=
  fun x ↦ A.model.predicateInterpretation (.norm n) (fun _ ↦ x)

/-- Identity inclusions are literal identities in a separated model. -/
@[simp]
theorem inclusion_refl (A : ClosedBallModel.{u}) (n : BallRadius)
    (x : A.model.Carrier n) : A.inclusion (le_refl n) x = x := by
  have hsatisfied := A.models
    (InclusionCoherenceAxiom.condition (.identity n)) (by
      simp [closedBallCoreTheory, inclusionCoherenceTheory])
  rw [InclusionCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa [inclusion, BanachLatticeTerm.inclusion] using
    hsatisfied (fun _ ↦ x)

/-- Named inclusions compose exactly in a separated model. -/
@[simp]
theorem inclusion_trans (A : ClosedBallModel.{u}) {n m k : BallRadius}
    (hnm : n ≤ m) (hmk : m ≤ k) (x : A.model.Carrier n) :
    A.inclusion hmk (A.inclusion hnm x) = A.inclusion (hnm.trans hmk) x := by
  have hsatisfied := A.models
    (InclusionCoherenceAxiom.condition (.composition hnm hmk)) (by
      simp [closedBallCoreTheory, inclusionCoherenceTheory])
  rw [InclusionCoherenceAxiom.condition,
    universalTermEquationCondition_satisfiedBy_iff] at hsatisfied
  apply A.model.eq_of_nndist_eq_zero
  simpa [inclusion, BanachLatticeTerm.inclusion] using
    hsatisfied (fun _ ↦ x)

/-- The cross-sort normalization clause says that every named inclusion is
an isometry for the underlying, unnormalized sort metrics. -/
theorem nndist_inclusion (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x y : A.model.Carrier n) :
    nndist (A.inclusion h x) (A.inclusion h y) = nndist x y := by
  have hsatisfied := A.models
    (CrossSortAxiom.condition (.inclusionIsometry n m h)) (by
      simp [closedBallCoreTheory, crossSortTheory])
  rw [CrossSortAxiom.condition,
    universalFormulaEquationCondition_satisfiedBy_iff] at hsatisfied
  have heq := hsatisfied ![x, y]
  have heqReal := congrArg (fun value : TruthValue ↦ (value : ℝ)) heq
  simp only [Formula.realize, Formula.realize_scale,
    TruthValue.coe_product, normalizedDistance_coe,
    BanachLatticeTerm.inclusion, Term.realize] at heqReal
  change ((nndist (A.inclusion h x) (A.inclusion h y) : NNReal) : ℝ) /
      (ballMetricBound m : ℝ) =
    (radiusRatio h : ℝ) *
      (((nndist x y : NNReal) : ℝ) / (ballMetricBound n : ℝ)) at heqReal
  apply NNReal.eq
  change ((nndist (A.inclusion h x) (A.inclusion h y) : NNReal) : ℝ) =
    ((nndist x y : NNReal) : ℝ)
  rw [radiusRatio_coe, ballMetricBound, ballMetricBound] at heqReal
  simp only [NNReal.coe_mul] at heqReal
  have hn : (radiusNNReal n : ℝ) ≠ 0 :=
    ne_of_gt (radiusNNReal_pos n)
  have hm : (radiusNNReal m : ℝ) ≠ 0 :=
    ne_of_gt (radiusNNReal_pos m)
  field_simp [hn, hm] at heqReal
  linarith

theorem dist_inclusion (A : ClosedBallModel.{u}) {n m : BallRadius}
    (h : n ≤ m) (x y : A.model.Carrier n) :
    dist (A.inclusion h x) (A.inclusion h y) = dist x y := by
  change ((nndist (A.inclusion h x) (A.inclusion h y) : NNReal) : ℝ) =
    ((nndist x y : NNReal) : ℝ)
  rw [A.nndist_inclusion]

/-- The raw sigma-type union of all positive-integral ball sorts. -/
def DirectedPoint (A : ClosedBallModel.{u}) :=
  Σ n : BallRadius, A.model.Carrier n

/-- Compare two representatives after including them into one common ball. -/
def distanceAt (A : ClosedBallModel.{u}) (x y : A.DirectedPoint)
    (target : BallRadius) (hx : x.1 ≤ target) (hy : y.1 ≤ target) : ℝ :=
  dist (A.inclusion hx x.2) (A.inclusion hy y.2)

/-- Enlarging the common target ball leaves the comparison distance
unchanged. -/
theorem distanceAt_eq_of_le (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) {target larger : BallRadius}
    (hx : x.1 ≤ target) (hy : y.1 ≤ target) (h : target ≤ larger) :
    A.distanceAt x y larger (hx.trans h) (hy.trans h) =
      A.distanceAt x y target hx hy := by
  unfold distanceAt
  rw [← A.dist_inclusion h (A.inclusion hx x.2) (A.inclusion hy y.2)]
  simp

/-- Canonical common target for two positive-integral ball representatives. -/
def commonRadius (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : BallRadius := x.1 + y.1

theorem left_le_commonRadius (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : x.1 ≤ A.commonRadius x y :=
  (PNat.lt_add_right x.1 y.1).le

theorem right_le_commonRadius (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : y.1 ≤ A.commonRadius x y :=
  (PNat.lt_add_left y.1 x.1).le

/-- Canonical distance on the raw directed union. -/
def directedDistance (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : ℝ :=
  A.distanceAt x y (A.commonRadius x y)
    (A.left_le_commonRadius x y) (A.right_le_commonRadius x y)

theorem directedDistance_nonneg (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) : 0 ≤ A.directedDistance x y :=
  dist_nonneg

theorem directedDistance_self (A : ClosedBallModel.{u})
    (x : A.DirectedPoint) : A.directedDistance x x = 0 := by
  simp [directedDistance, distanceAt]

theorem directedDistance_comm (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) :
    A.directedDistance x y = A.directedDistance y x := by
  let larger := A.commonRadius x y + A.commonRadius y x
  have hxy : A.commonRadius x y ≤ larger :=
    (PNat.lt_add_right _ _).le
  have hyx : A.commonRadius y x ≤ larger :=
    (PNat.lt_add_left _ _).le
  unfold directedDistance
  rw [← A.distanceAt_eq_of_le x y
      (A.left_le_commonRadius x y) (A.right_le_commonRadius x y) hxy,
    ← A.distanceAt_eq_of_le y x
      (A.left_le_commonRadius y x) (A.right_le_commonRadius y x) hyx]
  exact dist_comm _ _

theorem directedDistance_triangle (A : ClosedBallModel.{u})
    (x y z : A.DirectedPoint) :
    A.directedDistance x z ≤
      A.directedDistance x y + A.directedDistance y z := by
  let cxy := A.commonRadius x y
  let cxz := A.commonRadius x z
  let cyz := A.commonRadius y z
  let larger := cxy + (cxz + cyz)
  have hxy : cxy ≤ larger := (PNat.lt_add_right _ _).le
  have hxz : cxz ≤ larger :=
    (PNat.lt_add_right cxz cyz).le.trans
      (PNat.lt_add_left (cxz + cyz) cxy).le
  have hyz : cyz ≤ larger :=
    (PNat.lt_add_left cyz cxz).le.trans
      (PNat.lt_add_left (cxz + cyz) cxy).le
  unfold directedDistance
  rw [← A.distanceAt_eq_of_le x z
      (A.left_le_commonRadius x z) (A.right_le_commonRadius x z) hxz,
    ← A.distanceAt_eq_of_le x y
      (A.left_le_commonRadius x y) (A.right_le_commonRadius x y) hxy,
    ← A.distanceAt_eq_of_le y z
      (A.left_le_commonRadius y z) (A.right_le_commonRadius y z) hyz]
  exact dist_triangle _ _ _

/-- The raw directed union carries the pseudometric assembled from the named
isometric inclusions. -/
@[reducible]
noncomputable def directedPointPseudoMetricSpace (A : ClosedBallModel.{u}) :
    PseudoMetricSpace A.DirectedPoint where
  dist := A.directedDistance
  dist_self := A.directedDistance_self
  dist_comm := A.directedDistance_comm
  dist_triangle := A.directedDistance_triangle

noncomputable instance (A : ClosedBallModel.{u}) :
    PseudoMetricSpace A.DirectedPoint :=
  A.directedPointPseudoMetricSpace

/-- Metric separation of the raw closed-ball directed union. -/
abbrev SeparatedDirectedPoint (A : ClosedBallModel.{u}) :=
  SeparationQuotient A.DirectedPoint

/-- Canonical map from a tagged ball point to the separated union. -/
def toSeparatedDirectedPoint (A : ClosedBallModel.{u}) :
    A.DirectedPoint → A.SeparatedDirectedPoint :=
  SeparationQuotient.mk

@[simp]
theorem dist_toSeparatedDirectedPoint (A : ClosedBallModel.{u})
    (x y : A.DirectedPoint) :
    dist (A.toSeparatedDirectedPoint x) (A.toSeparatedDirectedPoint y) =
      A.directedDistance x y :=
  SeparationQuotient.dist_mk x y

theorem directedDistance_sameRadius (A : ClosedBallModel.{u})
    (n : BallRadius) (x y : A.model.Carrier n) :
    A.directedDistance ⟨n, x⟩ ⟨n, y⟩ = dist x y := by
  unfold directedDistance commonRadius
  rw [A.distanceAt_eq_of_le ⟨n, x⟩ ⟨n, y⟩
    (le_refl n) (le_refl n) (PNat.lt_add_right n n).le]
  simp [distanceAt]

/-- A point and any of its named inclusions determine the same separated
directed-union point. -/
theorem toSeparatedDirectedPoint_inclusion (A : ClosedBallModel.{u})
    {n m : BallRadius} (h : n ≤ m) (x : A.model.Carrier n) :
    A.toSeparatedDirectedPoint ⟨m, A.inclusion h x⟩ =
      A.toSeparatedDirectedPoint ⟨n, x⟩ := by
  rw [← dist_eq_zero]
  rw [A.dist_toSeparatedDirectedPoint]
  unfold directedDistance commonRadius
  rw [A.distanceAt_eq_of_le ⟨m, A.inclusion h x⟩ ⟨n, x⟩
    (le_refl m) h (PNat.lt_add_right m n).le]
  simp [distanceAt]

/-- Canonical isometric map of each named ball sort into the separated
directed union. -/
def ballToSeparatedDirectedPoint (A : ClosedBallModel.{u})
    (n : BallRadius) : A.model.Carrier n → A.SeparatedDirectedPoint :=
  fun x ↦ A.toSeparatedDirectedPoint ⟨n, x⟩

theorem ballToSeparatedDirectedPoint_isometry (A : ClosedBallModel.{u})
    (n : BallRadius) : Isometry (A.ballToSeparatedDirectedPoint n) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (A.toSeparatedDirectedPoint ⟨n, x⟩)
      (A.toSeparatedDirectedPoint ⟨n, y⟩) = dist x y
  rw [A.dist_toSeparatedDirectedPoint,
    A.directedDistance_sameRadius]

/-- The distance between points coming from different sorts may be computed
after including the smaller-sort representative into the larger sort. -/
theorem dist_ballToSeparatedDirectedPoint (A : ClosedBallModel.{u})
    {n m : BallRadius} (h : n ≤ m) (x : A.model.Carrier n)
    (y : A.model.Carrier m) :
    dist (A.ballToSeparatedDirectedPoint n x)
        (A.ballToSeparatedDirectedPoint m y) =
      dist (A.inclusion h x) y := by
  rw [ballToSeparatedDirectedPoint, ballToSeparatedDirectedPoint,
    ← A.toSeparatedDirectedPoint_inclusion h x,
    A.dist_toSeparatedDirectedPoint, A.directedDistance_sameRadius]

/-- Completeness of a typed sort makes its isometric image in the separated
directed union closed. -/
theorem ballToSeparatedDirectedPoint_range_isClosed
    (A : ClosedBallModel.{u}) (n : BallRadius)
    [CompleteSpace (A.model.Carrier n)] :
    IsClosed (Set.range (A.ballToSeparatedDirectedPoint n)) := by
  letI : T0Space (A.model.Carrier n) :=
    ⟨fun {_ _} h ↦ A.model.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  letI : MetricSpace (A.model.Carrier n) :=
    MetricSpace.ofT0PseudoMetricSpace (A.model.Carrier n)
  exact (A.ballToSeparatedDirectedPoint_isometry n).isClosedEmbedding.isClosed_range

/-- The fullness formula gives arbitrarily close points from `B_n` whenever
the target point's normalized norm is at most `n / m`. -/
theorem exists_ball_distance_lt (A : ClosedBallModel.{u})
    {n m : BallRadius} (h : n ≤ m) (x : A.model.Carrier m)
    (hx : (A.normalizedNorm m x : ℝ) ≤ (radiusRatio h : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : A.model.Carrier n,
      dist (A.ballToSeparatedDirectedPoint n y)
        (A.ballToSeparatedDirectedPoint m x) < ε := by
  have hsatisfied := A.models
    (FullnessAxiom.condition (.inclusion n m h)) (by
      simp [closedBallCoreTheory, fullnessTheory])
  rw [FullnessAxiom.condition,
    universalFormulaLeCondition_satisfiedBy_iff] at hsatisfied
  have hbound := hsatisfied (fun _ ↦ x)
  change (⨅ y : A.model.Carrier n,
      normalizedDistance A.model.toPrestructure m (A.inclusion h y) x) ≤
    TruthValue.product halfTruthValue
      (TruthValue.positiveDifference (A.normalizedNorm m x)
        (radiusRatio h)) at hbound
  have hright : TruthValue.product halfTruthValue
      (TruthValue.positiveDifference (A.normalizedNorm m x)
        (radiusRatio h)) = trueValue := by
    apply Subtype.ext
    simp only [TruthValue.coe_product, halfTruthValue_coe,
      TruthValue.positiveDifference_coe, trueValue_coe]
    rw [max_eq_right (sub_nonpos.mpr hx)]
    ring
  have hinf : (⨅ y : A.model.Carrier n,
      normalizedDistance A.model.toPrestructure m (A.inclusion h y) x) =
      trueValue := by
    apply le_antisymm
    · simpa [hright] using hbound
    · exact bot_le
  have hmetricBound : 0 < (ballMetricBound m : ℝ) := by
    exact_mod_cast ballMetricBound_pos m
  have hscaledε : 0 < ε / (ballMetricBound m : ℝ) :=
    div_pos hε hmetricBound
  obtain ⟨y, hy⟩ := exists_lt_iInf_add
    (fun y : A.model.Carrier n ↦
      normalizedDistance A.model.toPrestructure m (A.inclusion h y) x)
    (ε / (ballMetricBound m : ℝ)) hscaledε
  refine ⟨y, ?_⟩
  rw [A.dist_ballToSeparatedDirectedPoint h]
  simp only [normalizedDistance_coe, hinf, trueValue_coe, zero_add] at hy
  change dist (A.inclusion h y) x / (ballMetricBound m : ℝ) <
    ε / (ballMetricBound m : ℝ) at hy
  exact (div_lt_div_iff_of_pos_right hmetricBound).mp hy

/-- A represented point whose normalized norm is at most the smaller radius
ratio already has an exact representative in that smaller complete sort. -/
theorem exists_ball_eq_of_normalizedNorm_le
    (A : ClosedBallModel.{u}) {n m : BallRadius} (h : n ≤ m)
    (x : A.model.Carrier m)
    (hx : (A.normalizedNorm m x : ℝ) ≤ (radiusRatio h : ℝ))
    [CompleteSpace (A.model.Carrier n)] :
    ∃ y : A.model.Carrier n,
      A.ballToSeparatedDirectedPoint n y =
        A.ballToSeparatedDirectedPoint m x := by
  let point := A.ballToSeparatedDirectedPoint m x
  have hclosure : point ∈
      closure (Set.range (A.ballToSeparatedDirectedPoint n)) := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    obtain ⟨y, hy⟩ := A.exists_ball_distance_lt h x hx hε
    exact ⟨A.ballToSeparatedDirectedPoint n y, ⟨y, rfl⟩,
      by simpa only [point, dist_comm] using hy⟩
  have hrange : point ∈ Set.range (A.ballToSeparatedDirectedPoint n) := by
    rw [← (A.ballToSeparatedDirectedPoint_range_isClosed n).closure_eq]
    exact hclosure
  exact hrange

end ClosedBallModel

end BanachLatticeTheory

end


end Nakano.ContinuousLogic
