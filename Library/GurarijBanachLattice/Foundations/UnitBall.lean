import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Module
import GurarijBanachLattice.Foundations.BanachLattice

/-!
# The scaled closed-unit-ball presentation

The manuscript uses the closed unit ball with metric
`d(x,y) = ‖(x-y)/2‖`.  This is not the metric inherited by the usual subtype,
so this file installs the scaled metric explicitly.  It then packages the
five symbols of the bounded Banach-lattice language and proves their closure
and quantitative continuity laws.
-/

namespace GurarijBanachLattice

open Set

noncomputable section

/-- The closed unit ball, before choosing its model-theoretic metric. -/
def ClosedUnitBall (E : Type*) [Norm E] := {x : E // ‖x‖ ≤ 1}

namespace ClosedUnitBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling by one half realizes the manuscript's unit-ball metric as the
ambient metric. -/
def scaleMap (x : ClosedUnitBall E) : E := (1 / 2 : ℝ) • x.1

theorem scaleMap_injective : Function.Injective (scaleMap : ClosedUnitBall E → E) := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fun z : E => (2 : ℝ) • z) hxy
  simpa [scaleMap, smul_smul] using h

/-- The model-theoretic metric on the unit ball, induced by `x ↦ x/2`. -/
instance instMetricSpace : MetricSpace (ClosedUnitBall E) :=
  MetricSpace.induced scaleMap scaleMap_injective inferInstance

theorem scaleMap_isometry : Isometry (scaleMap : ClosedUnitBall E → E) :=
  MetricSpace.isometry_induced scaleMap scaleMap_injective

@[simp]
theorem dist_eq_half_norm (x y : ClosedUnitBall E) :
    dist x y = ‖(1 / 2 : ℝ) • (x.1 - y.1)‖ := by
  change dist (scaleMap x) (scaleMap y) = _
  simp only [scaleMap, dist_eq_norm, smul_sub]

theorem range_scaleMap :
    Set.range (scaleMap : ClosedUnitBall E → E) =
      Metric.closedBall (0 : E) (1 / 2 : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, scaleMap, norm_smul]
    norm_num
    exact x.2
  · intro hy
    have hynorm : ‖y‖ ≤ (1 / 2 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    let x : ClosedUnitBall E := ⟨(2 : ℝ) • y, by
      rw [norm_smul]
      norm_num
      linarith⟩
    refine ⟨x, ?_⟩
    simp [scaleMap, x, smul_smul]

/-- Completeness is inherited from the closed half-ball under the isometric
realization `scaleMap`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (ClosedUnitBall E) :=
  scaleMap_isometry.isUniformInducing.completeSpace <| by
    rw [range_scaleMap]
    exact Metric.isClosed_closedBall.isComplete

/-- The distinguished zero of the closed-unit-ball language. -/
def zero : ClosedUnitBall E := ⟨0, by simp⟩

/-- Negation preserves the closed unit ball. -/
def neg (x : ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨-x.1, by simpa using x.2⟩

/-- The midpoint operation preserves the closed unit ball. -/
def midpoint (x y : ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨(1 / 2 : ℝ) • (x.1 + y.1), by
    rw [norm_smul]
    norm_num
    calc
      (1 / 2 : ℝ) * ‖x.1 + y.1‖ ≤
          (1 / 2 : ℝ) * (‖x.1‖ + ‖y.1‖) := by
            gcongr
            exact norm_add_le _ _
      _ ≤ 1 := by linarith [x.2, y.2]⟩

omit [NormedSpace ℝ E] in
@[simp] theorem zero_val : (zero : ClosedUnitBall E).1 = 0 := rfl

omit [NormedSpace ℝ E] in
@[simp] theorem neg_val (x : ClosedUnitBall E) : (neg x).1 = -x.1 := rfl

@[simp] theorem midpoint_val (x y : ClosedUnitBall E) :
    (midpoint x y).1 = (1 / 2 : ℝ) • (x.1 + y.1) := rfl

/-- The norm predicate of the unit-ball language. -/
def normPredicate (x : ClosedUnitBall E) : ℝ := ‖x.1‖

omit [NormedSpace ℝ E] in
theorem normPredicate_nonneg (x : ClosedUnitBall E) :
    0 ≤ normPredicate x := norm_nonneg _

omit [NormedSpace ℝ E] in
theorem normPredicate_le_one (x : ClosedUnitBall E) :
    normPredicate x ≤ 1 := x.2

/-- The scaled unit ball has diameter at most one. -/
theorem dist_le_one (x y : ClosedUnitBall E) : dist x y ≤ 1 := by
  rw [dist_eq_half_norm, norm_smul]
  norm_num
  calc
    (1 / 2 : ℝ) * ‖x.1 - y.1‖ ≤
        (1 / 2 : ℝ) * (‖x.1‖ + ‖y.1‖) := by
          gcongr
          simpa only [sub_eq_add_neg, norm_neg] using norm_add_le x.1 (-y.1)
    _ ≤ 1 := by linarith [x.2, y.2]

/-- Negation is an isometry for the scaled metric. -/
theorem neg_isometry : Isometry (neg : ClosedUnitBall E → ClosedUnitBall E) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_half_norm, dist_eq_half_norm]
    simp only [neg_val, neg_sub_neg]
    have h :
        (1 / 2 : ℝ) • (y.1 - x.1) =
          -((1 / 2 : ℝ) • (x.1 - y.1)) := by module
    rw [h, norm_neg]

/-- The manuscript's joint modulus for midpoint. -/
theorem midpoint_dist_le (x z y w : ClosedUnitBall E) :
    dist (midpoint x z) (midpoint y w) ≤
      (dist x y + dist z w) / 2 := by
  rw [dist_eq_half_norm, dist_eq_half_norm, dist_eq_half_norm]
  simp only [midpoint_val, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsub :
      (1 / 2 : ℝ) • (x.1 + z.1) - (1 / 2 : ℝ) • (y.1 + w.1) =
        (1 / 2 : ℝ) • ((x.1 - y.1) + (z.1 - w.1)) := by module
  rw [hsub, norm_smul]
  norm_num
  calc
    (1 / 2 : ℝ) * (1 / 2 * ‖(x.1 - y.1) + (z.1 - w.1)‖) =
        (1 / 4 : ℝ) * ‖(x.1 - y.1) + (z.1 - w.1)‖ := by ring
    _ ≤
        (1 / 4 : ℝ) * (‖x.1 - y.1‖ + ‖z.1 - w.1‖) := by
          gcongr
          exact norm_add_le _ _
    _ = ((1 / 2 : ℝ) * ‖x.1 - y.1‖ +
          (1 / 2 : ℝ) * ‖z.1 - w.1‖) / 2 := by ring

/-- The norm predicate is `2`-Lipschitz for the scaled metric. -/
theorem normPredicate_dist_le (x y : ClosedUnitBall E) :
    |normPredicate x - normPredicate y| ≤ 2 * dist x y := by
  calc
    |normPredicate x - normPredicate y| ≤ ‖x.1 - y.1‖ :=
      abs_norm_sub_norm_le _ _
    _ = 2 * dist x y := by
      rw [dist_eq_half_norm, norm_smul]
      norm_num
      ring

section Lattice

variable [Lattice E] [RealBanachLattice E]

/-- Lattice absolute value preserves the closed unit ball. -/
def latticeAbs (x : ClosedUnitBall E) : ClosedUnitBall E :=
  ⟨|x.1|, by simpa [norm_latticeAbs_eq] using x.2⟩

@[simp] theorem latticeAbs_val (x : ClosedUnitBall E) :
    (latticeAbs x).1 = |x.1| := rfl

/-- Lattice absolute value is `1`-Lipschitz for the scaled metric. -/
theorem latticeAbs_lipschitz :
    LipschitzWith 1 (latticeAbs : ClosedUnitBall E → ClosedUnitBall E) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_half_norm, dist_eq_half_norm]
    simp only [latticeAbs_val, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    gcongr
    exact norm_latticeAbs_sub_le x.1 y.1

end Lattice

end ClosedUnitBall

end

end GurarijBanachLattice
