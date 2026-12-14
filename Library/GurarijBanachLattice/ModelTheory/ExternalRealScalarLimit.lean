import GurarijBanachLattice.ModelTheory.ExternalDyadicNorm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completion of dyadic scalar orbits

For a real coefficient `a`, the canonical lower dyadic approximant at level
`n` is `floor (2^n a) / 2^n`.  Exact distance control for the dyadic action
makes its orbit on every hull point Cauchy.  Completeness of the hull then
defines an intrinsic real scalar operation.  This file proves convergence of
the construction, its sharp norm formula, and additivity in the vector
argument.  The remaining coefficient laws are deferred until after this
analytic extension is in place.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

open Filter
open scoped Topology

attribute [local instance] metricSpace completeSpace

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Integer numerator of the canonical lower dyadic approximation to a real
coefficient. -/
def dyadicFloorNumerator (coefficient : ℝ) (exponent : ℕ) : ℤ :=
  ⌊(2 : ℝ) ^ exponent * coefficient⌋

/-- Real value of the canonical lower dyadic approximation. -/
def dyadicFloorValue (coefficient : ℝ) (exponent : ℕ) : ℝ :=
  (dyadicFloorNumerator coefficient exponent : ℝ) /
    (2 : ℝ) ^ exponent

/-- A lower dyadic approximation is no larger than its target coefficient. -/
theorem dyadicFloorValue_le (coefficient : ℝ) (exponent : ℕ) :
    dyadicFloorValue coefficient exponent ≤ coefficient := by
  have powerPositive : 0 < (2 : ℝ) ^ exponent := by positivity
  apply (div_le_iff₀ powerPositive).2
  simpa only [dyadicFloorNumerator, mul_comm] using
    Int.floor_le ((2 : ℝ) ^ exponent * coefficient)

/-- The target coefficient is less than one dyadic step above its lower
approximation. -/
theorem lt_dyadicFloorValue_add (coefficient : ℝ) (exponent : ℕ) :
    coefficient < dyadicFloorValue coefficient exponent +
      (1 / 2 : ℝ) ^ exponent := by
  have powerPositive : 0 < (2 : ℝ) ^ exponent := by positivity
  have floorUpper := Int.lt_floor_add_one
    ((2 : ℝ) ^ exponent * coefficient)
  have dividedUpper := (div_lt_div_iff_of_pos_right powerPositive).2 floorUpper
  calc
    coefficient =
        ((2 : ℝ) ^ exponent * coefficient) / (2 : ℝ) ^ exponent := by
      field_simp
    _ < (((dyadicFloorNumerator coefficient exponent : ℤ) : ℝ) + 1) /
        (2 : ℝ) ^ exponent := dividedUpper
    _ = dyadicFloorValue coefficient exponent +
        (1 / 2 : ℝ) ^ exponent := by
      unfold dyadicFloorValue dyadicFloorNumerator
      rw [add_div, div_pow]
      norm_num

/-- The canonical dyadic coefficient error is smaller than one step. -/
theorem abs_dyadicFloorValue_sub_lt (coefficient : ℝ) (exponent : ℕ) :
    |dyadicFloorValue coefficient exponent - coefficient| <
      (1 / 2 : ℝ) ^ exponent := by
  rw [abs_of_nonpos (sub_nonpos.2
    (dyadicFloorValue_le coefficient exponent))]
  linarith [lt_dyadicFloorValue_add coefficient exponent]

/-- Canonical lower dyadic values converge to the real coefficient. -/
theorem tendsto_dyadicFloorValue (coefficient : ℝ) :
    Tendsto (dyadicFloorValue coefficient) atTop (𝓝 coefficient) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (g := fun exponent : ℕ => (1 / 2 : ℝ) ^ exponent)
  · intro exponent
    exact dist_nonneg
  · intro exponent
    rw [Real.dist_eq]
    exact (abs_dyadicFloorValue_sub_lt coefficient exponent).le
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

/-- The dyadic orbit used to define multiplication by a real coefficient. -/
def dyadicScalarApprox (coefficient : ℝ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  intDivTwoPow modelTheory (dyadicFloorNumerator coefficient exponent)
    exponent point

/-- Distance between two canonical dyadic scalar approximants is exactly
the distance between their real coefficient values times the point norm. -/
theorem dist_dyadicScalarApprox (coefficient : ℝ)
    (firstExponent secondExponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (dyadicScalarApprox modelTheory coefficient firstExponent point)
        (dyadicScalarApprox modelTheory coefficient secondExponent point) =
      |dyadicFloorValue coefficient firstExponent -
          dyadicFloorValue coefficient secondExponent| * ‖point‖ := by
  exact dist_intDivTwoPow modelTheory
    (dyadicFloorNumerator coefficient firstExponent)
    (dyadicFloorNumerator coefficient secondExponent)
    firstExponent secondExponent point

/-- Every canonical dyadic scalar orbit is Cauchy. -/
theorem cauchySeq_dyadicScalarApprox (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    CauchySeq (fun exponent =>
      dyadicScalarApprox modelTheory coefficient exponent point) := by
  have coefficientCauchy :=
    (tendsto_dyadicFloorValue coefficient).cauchySeq
  rw [Metric.cauchySeq_iff] at coefficientCauchy ⊢
  intro epsilon epsilonPositive
  by_cases pointZero : ‖point‖ = 0
  · exact ⟨0, fun first _ second _ => by
      rw [dist_dyadicScalarApprox modelTheory, pointZero, mul_zero]
      exact epsilonPositive⟩
  · have pointPositive : 0 < ‖point‖ :=
      lt_of_le_of_ne (_root_.norm_nonneg point) (Ne.symm pointZero)
    obtain ⟨threshold, close⟩ := coefficientCauchy
      (epsilon / ‖point‖) (div_pos epsilonPositive pointPositive)
    refine ⟨threshold, fun first firstLarge second secondLarge => ?_⟩
    rw [dist_dyadicScalarApprox modelTheory]
    have coefficientClose := close first firstLarge second secondLarge
    rw [Real.dist_eq] at coefficientClose
    exact (lt_div_iff₀ pointPositive).1 coefficientClose

/-- Intrinsic multiplication of a hull point by a real coefficient, defined
as the limit of its canonical dyadic scalar orbit. -/
def realScalar (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (cauchySeq_dyadicScalarApprox modelTheory coefficient point))

/-- The canonical dyadic scalar orbit converges to the intrinsic real scalar
multiple. -/
theorem tendsto_dyadicScalarApprox (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    Tendsto (fun exponent =>
      dyadicScalarApprox modelTheory coefficient exponent point) atTop
      (𝓝 (realScalar modelTheory coefficient point)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete
    (cauchySeq_dyadicScalarApprox modelTheory coefficient point))

/-- The norm of a canonical dyadic scalar approximant is its coefficient
magnitude times the point norm. -/
theorem norm_dyadicScalarApprox (coefficient : ℝ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖dyadicScalarApprox modelTheory coefficient exponent point‖ =
      |dyadicFloorValue coefficient exponent| * ‖point‖ := by
  unfold dyadicScalarApprox dyadicFloorValue
  rw [norm_intDivTwoPow modelTheory, abs_div]
  congr 2
  rw [abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ exponent by positivity)]

/-- The completed real scalar action has exact norm homogeneity. -/
theorem norm_realScalar (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖realScalar modelTheory coefficient point‖ =
      |coefficient| * ‖point‖ := by
  have limitNorm : Tendsto (fun exponent =>
      ‖dyadicScalarApprox modelTheory coefficient exponent point‖) atTop
      (𝓝 ‖realScalar modelTheory coefficient point‖) :=
    (tendsto_dyadicScalarApprox modelTheory coefficient point).norm
  have coefficientNorm : Tendsto (fun exponent =>
      |dyadicFloorValue coefficient exponent| * ‖point‖) atTop
      (𝓝 (|coefficient| * ‖point‖)) :=
    ((tendsto_dyadicFloorValue coefficient).abs.mul_const ‖point‖)
  exact tendsto_nhds_unique limitNorm
    (coefficientNorm.congr' (Eventually.of_forall fun exponent =>
      (norm_dyadicScalarApprox modelTheory coefficient exponent point).symm))

/-- Real scalar multiplication is additive in the hull point. -/
theorem realScalar_add (coefficient : ℝ)
    (first second : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory coefficient (first + second) =
      realScalar modelTheory coefficient first +
        realScalar modelTheory coefficient second := by
  have sumTendsto : Tendsto (fun exponent =>
      dyadicScalarApprox modelTheory coefficient exponent first +
        dyadicScalarApprox modelTheory coefficient exponent second) atTop
      (𝓝 (realScalar modelTheory coefficient first +
        realScalar modelTheory coefficient second)) :=
    (tendsto_dyadicScalarApprox modelTheory coefficient first).add
      (tendsto_dyadicScalarApprox modelTheory coefficient second)
  have targetTendsto := tendsto_dyadicScalarApprox modelTheory coefficient
    (first + second)
  apply tendsto_nhds_unique targetTendsto
  exact sumTendsto.congr' (Eventually.of_forall fun exponent => by
    exact (intDivTwoPow_add modelTheory
      (dyadicFloorNumerator coefficient exponent) exponent first second).symm)

/-- Every real coefficient fixes the zero hull point. -/
theorem realScalar_zero_point (coefficient : ℝ) :
    realScalar modelTheory coefficient
      (0 : DyadicBalancedHull model modelTheory) = 0 := by
  apply norm_eq_zero.mp
  rw [norm_realScalar modelTheory, norm_zero, mul_zero]

/-- Negation in the vector argument commutes with real scalar
multiplication. -/
theorem realScalar_neg_point (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory coefficient (-point) =
      -realScalar modelTheory coefficient point := by
  have addition := realScalar_add modelTheory coefficient point (-point)
  rw [add_neg_cancel, realScalar_zero_point modelTheory] at addition
  exact eq_neg_of_add_eq_zero_right addition.symm

/-- Real scalar multiplication respects subtraction in the vector argument. -/
theorem realScalar_sub (coefficient : ℝ)
    (first second : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory coefficient (first - second) =
      realScalar modelTheory coefficient first -
        realScalar modelTheory coefficient second := by
  rw [sub_eq_add_neg, realScalar_add modelTheory,
    realScalar_neg_point modelTheory, sub_eq_add_neg]

/-- Multiplication by one real coefficient is an exact metric similarity on
the completed hull. -/
theorem dist_realScalar (coefficient : ℝ)
    (first second : DyadicBalancedHull model modelTheory) :
    dist (realScalar modelTheory coefficient first)
        (realScalar modelTheory coefficient second) =
      |coefficient| * dist first second := by
  rw [dist_eq_norm, ← realScalar_sub modelTheory,
    norm_realScalar modelTheory, dist_eq_norm]

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
