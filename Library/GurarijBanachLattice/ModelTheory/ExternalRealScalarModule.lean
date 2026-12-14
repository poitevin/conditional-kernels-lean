import GurarijBanachLattice.ModelTheory.ExternalRealScalarLimit
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Real module structure on the reconstructed hull

This file proves the coefficient laws for the real scalar operation obtained
by completing canonical dyadic scalar orbits.  The exact dyadic distance and
composition formulas pass to limits, after which the hull is installed as a
real normed space.  Its previously proved completeness then makes it a real
Banach space.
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

/-- Canonical dyadic approximants to two real coefficients at the same level
have exactly the expected same-point distance. -/
theorem dist_dyadicScalarApprox_same_exponent
    (firstCoefficient secondCoefficient : ℝ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (dyadicScalarApprox modelTheory firstCoefficient exponent point)
        (dyadicScalarApprox modelTheory secondCoefficient exponent point) =
      |dyadicFloorValue firstCoefficient exponent -
          dyadicFloorValue secondCoefficient exponent| * ‖point‖ := by
  exact dist_intDivTwoPow modelTheory
    (dyadicFloorNumerator firstCoefficient exponent)
    (dyadicFloorNumerator secondCoefficient exponent) exponent exponent point

/-- Real scalar multiples of one point have exactly the distance prescribed
by their coefficient difference. -/
theorem dist_realScalar_same_point (firstCoefficient secondCoefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (realScalar modelTheory firstCoefficient point)
        (realScalar modelTheory secondCoefficient point) =
      |firstCoefficient - secondCoefficient| * ‖point‖ := by
  have limitDistance : Tendsto (fun exponent =>
      dist (dyadicScalarApprox modelTheory firstCoefficient exponent point)
        (dyadicScalarApprox modelTheory secondCoefficient exponent point))
      atTop
      (𝓝 (dist (realScalar modelTheory firstCoefficient point)
        (realScalar modelTheory secondCoefficient point))) :=
    (tendsto_dyadicScalarApprox modelTheory firstCoefficient point).dist
      (tendsto_dyadicScalarApprox modelTheory secondCoefficient point)
  have coefficientDistance : Tendsto (fun exponent =>
      |dyadicFloorValue firstCoefficient exponent -
        dyadicFloorValue secondCoefficient exponent| * ‖point‖) atTop
      (𝓝 (|firstCoefficient - secondCoefficient| * ‖point‖)) :=
    (((tendsto_dyadicFloorValue firstCoefficient).sub
      (tendsto_dyadicFloorValue secondCoefficient)).abs.mul_const ‖point‖)
  exact tendsto_nhds_unique limitDistance
    (coefficientDistance.congr' (Eventually.of_forall fun exponent =>
      (dist_dyadicScalarApprox_same_exponent modelTheory
        firstCoefficient secondCoefficient exponent point).symm))

/-- Scalar coefficient zero sends every hull point to zero. -/
theorem realScalar_zero (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory 0 point = 0 := by
  apply norm_eq_zero.mp
  rw [norm_realScalar modelTheory]
  norm_num

/-- At a coefficient already presented as an integer over a power of two,
the completed real action agrees with the original dyadic action. -/
theorem realScalar_eq_intDivTwoPow (coefficient : ℝ) (numerator : ℤ)
    (exponent : ℕ)
    (coefficientEq : coefficient =
      (numerator : ℝ) / (2 : ℝ) ^ exponent)
    (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory coefficient point =
      intDivTwoPow modelTheory numerator exponent point := by
  have coefficientDistance : Tendsto (fun approximationExponent =>
      |dyadicFloorValue coefficient approximationExponent -
          (numerator : ℝ) / (2 : ℝ) ^ exponent| * ‖point‖) atTop
      (𝓝 0) := by
    have limit := ((tendsto_dyadicFloorValue coefficient).sub
      (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => (numerator : ℝ) / (2 : ℝ) ^ exponent)
        atTop (𝓝 ((numerator : ℝ) / (2 : ℝ) ^ exponent)))).abs.mul_const
          ‖point‖
    simpa only [coefficientEq, sub_self, abs_zero, zero_mul] using limit
  have targetTendsto : Tendsto (fun approximationExponent =>
      dyadicScalarApprox modelTheory coefficient approximationExponent point)
      atTop (𝓝 (intDivTwoPow modelTheory numerator exponent point)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact coefficientDistance.congr' (Eventually.of_forall
      fun approximationExponent => by
        simpa only [dyadicScalarApprox, dyadicFloorValue] using
          (dist_intDivTwoPow modelTheory
          (dyadicFloorNumerator coefficient approximationExponent) numerator
          approximationExponent exponent point).symm)
  exact tendsto_nhds_unique
    (tendsto_dyadicScalarApprox modelTheory coefficient point) targetTendsto

/-- Scalar coefficient one fixes every hull point. -/
theorem realScalar_one (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory 1 point = point := by
  calc
    realScalar modelTheory 1 point =
        intDivTwoPow modelTheory 1 0 point :=
      realScalar_eq_intDivTwoPow modelTheory 1 1 0 (by norm_num) point
    _ = point := by
      simp only [intDivTwoPow, halfPow_zero, one_zsmul]

/-- Distance between the approximation of a sum coefficient and the sum of
the two separate approximants is exactly the corresponding coefficient
error. -/
theorem dist_dyadicScalarApprox_add
    (firstCoefficient secondCoefficient : ℝ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (dyadicScalarApprox modelTheory
          (firstCoefficient + secondCoefficient) exponent point)
        (dyadicScalarApprox modelTheory firstCoefficient exponent point +
          dyadicScalarApprox modelTheory secondCoefficient exponent point) =
      |dyadicFloorValue (firstCoefficient + secondCoefficient) exponent -
          (dyadicFloorValue firstCoefficient exponent +
            dyadicFloorValue secondCoefficient exponent)| * ‖point‖ := by
  unfold dyadicScalarApprox
  rw [← intDivTwoPow_add_numerator modelTheory,
    dist_intDivTwoPow modelTheory]
  unfold dyadicFloorValue
  push_cast
  congr 1
  congr 1
  field_simp

/-- The completed scalar operation is additive in its real coefficient. -/
theorem realScalar_add_coefficient (firstCoefficient secondCoefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory (firstCoefficient + secondCoefficient) point =
      realScalar modelTheory firstCoefficient point +
        realScalar modelTheory secondCoefficient point := by
  have targetTendsto := tendsto_dyadicScalarApprox modelTheory
    (firstCoefficient + secondCoefficient) point
  have sumTendsto : Tendsto (fun exponent =>
      dyadicScalarApprox modelTheory firstCoefficient exponent point +
        dyadicScalarApprox modelTheory secondCoefficient exponent point)
      atTop
      (𝓝 (realScalar modelTheory firstCoefficient point +
        realScalar modelTheory secondCoefficient point)) :=
    (tendsto_dyadicScalarApprox modelTheory firstCoefficient point).add
      (tendsto_dyadicScalarApprox modelTheory secondCoefficient point)
  have limitDistance := targetTendsto.dist sumTendsto
  have coefficientError : Tendsto (fun exponent =>
      |dyadicFloorValue (firstCoefficient + secondCoefficient) exponent -
          (dyadicFloorValue firstCoefficient exponent +
            dyadicFloorValue secondCoefficient exponent)| * ‖point‖) atTop
      (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      (((tendsto_dyadicFloorValue
      (firstCoefficient + secondCoefficient)).sub
      ((tendsto_dyadicFloorValue firstCoefficient).add
        (tendsto_dyadicFloorValue secondCoefficient))).abs.mul_const
          ‖point‖)
  have distanceZero : Tendsto (fun exponent =>
      dist (dyadicScalarApprox modelTheory
          (firstCoefficient + secondCoefficient) exponent point)
        (dyadicScalarApprox modelTheory firstCoefficient exponent point +
          dyadicScalarApprox modelTheory secondCoefficient exponent point))
      atTop (𝓝 0) :=
    coefficientError.congr' (Eventually.of_forall fun exponent =>
      (dist_dyadicScalarApprox_add modelTheory firstCoefficient
        secondCoefficient exponent point).symm)
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique limitDistance distanceZero

/-- Negating the real coefficient negates its scalar multiple. -/
theorem realScalar_neg_coefficient (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory (-coefficient) point =
      -realScalar modelTheory coefficient point := by
  have addition := realScalar_add_coefficient modelTheory
    (-coefficient) coefficient point
  rw [neg_add_cancel, realScalar_zero modelTheory] at addition
  exact eq_neg_of_add_eq_zero_left addition.symm

/-- The completed scalar action respects subtraction of real coefficients. -/
theorem realScalar_sub_coefficient (firstCoefficient secondCoefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory (firstCoefficient - secondCoefficient) point =
      realScalar modelTheory firstCoefficient point -
        realScalar modelTheory secondCoefficient point := by
  rw [sub_eq_add_neg, realScalar_add_coefficient modelTheory,
    realScalar_neg_coefficient modelTheory, sub_eq_add_neg]

/-- Sequential joint continuity of the completed scalar operation, derived
quantitatively from its two exact metric-similarity formulas. -/
theorem tendsto_realScalar_sequence
    {coefficientSequence : ℕ → ℝ}
    {pointSequence : ℕ → DyadicBalancedHull model modelTheory}
    {coefficient : ℝ} {point : DyadicBalancedHull model modelTheory}
    (coefficientTendsto : Tendsto coefficientSequence atTop (𝓝 coefficient))
    (pointTendsto : Tendsto pointSequence atTop (𝓝 point)) :
    Tendsto (fun index => realScalar modelTheory
      (coefficientSequence index) (pointSequence index)) atTop
      (𝓝 (realScalar modelTheory coefficient point)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have pointDistanceTendsto : Tendsto
      (fun index => dist (pointSequence index) point) atTop (𝓝 0) := by
    simpa only [dist_self] using pointTendsto.dist
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => point) atTop (𝓝 point))
  have coefficientDifferenceTendsto : Tendsto
      (fun index => |coefficientSequence index - coefficient|) atTop
      (𝓝 0) := by
    simpa only [sub_self, abs_zero] using
      (coefficientTendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => coefficient) atTop
          (𝓝 coefficient))).abs
  have upperTendsto : Tendsto (fun index =>
      |coefficientSequence index| * dist (pointSequence index) point +
        |coefficientSequence index - coefficient| * ‖point‖) atTop
      (𝓝 0) := by
    have firstTerm := coefficientTendsto.abs.mul pointDistanceTendsto
    have secondTerm := coefficientDifferenceTendsto.mul_const ‖point‖
    simpa only [mul_zero, zero_mul, zero_add] using firstTerm.add secondTerm
  apply squeeze_zero (g := fun index =>
    |coefficientSequence index| * dist (pointSequence index) point +
      |coefficientSequence index - coefficient| * ‖point‖)
  · intro index
    exact dist_nonneg
  · intro index
    calc
      dist (realScalar modelTheory (coefficientSequence index)
            (pointSequence index))
          (realScalar modelTheory coefficient point) ≤
          dist (realScalar modelTheory (coefficientSequence index)
              (pointSequence index))
            (realScalar modelTheory (coefficientSequence index) point) +
          dist (realScalar modelTheory (coefficientSequence index) point)
            (realScalar modelTheory coefficient point) := dist_triangle _ _ _
      _ = |coefficientSequence index| * dist (pointSequence index) point +
          |coefficientSequence index - coefficient| * ‖point‖ := by
        rw [dist_realScalar modelTheory,
          dist_realScalar_same_point modelTheory]
  · exact upperTendsto

/-- Reinterpret one canonical dyadic approximant as the completed action of
its displayed real dyadic value. -/
theorem dyadicScalarApprox_eq_realScalar_dyadic (coefficient : ℝ)
    (exponent : ℕ) (point : DyadicBalancedHull model modelTheory) :
    dyadicScalarApprox modelTheory coefficient exponent point =
      realScalar modelTheory (dyadicFloorValue coefficient exponent) point := by
  exact (realScalar_eq_intDivTwoPow modelTheory
    (dyadicFloorValue coefficient exponent)
    (dyadicFloorNumerator coefficient exponent) exponent rfl point).symm

/-- The diagonal composition of canonical dyadic scalar approximants
converges to the iterated completed real scalar action. -/
theorem tendsto_dyadicScalarApprox_comp
    (firstCoefficient secondCoefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    Tendsto (fun exponent =>
      dyadicScalarApprox modelTheory firstCoefficient exponent
        (dyadicScalarApprox modelTheory secondCoefficient exponent point))
      atTop
      (𝓝 (realScalar modelTheory firstCoefficient
        (realScalar modelTheory secondCoefficient point))) := by
  have jointTendsto := tendsto_realScalar_sequence modelTheory
    (tendsto_dyadicFloorValue firstCoefficient)
    (tendsto_dyadicScalarApprox modelTheory secondCoefficient point)
  exact jointTendsto.congr' (Eventually.of_forall fun exponent =>
    (dyadicScalarApprox_eq_realScalar_dyadic modelTheory firstCoefficient
      exponent (dyadicScalarApprox modelTheory secondCoefficient exponent point)).symm)

/-- Doubling a natural index tends to infinity. -/
theorem tendsto_double_atTop :
    Tendsto (fun exponent : ℕ => exponent + exponent) atTop atTop := by
  rw [tendsto_atTop]
  intro threshold
  exact (eventually_ge_atTop threshold).mono fun exponent exponentLarge => by
    omega

/-- The dyadic approximation to a product coefficient at the doubled level
and the composition of the two levelwise approximants differ by exactly the
corresponding scalar error. -/
theorem dist_dyadicScalarApprox_mul
    (firstCoefficient secondCoefficient : ℝ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (dyadicScalarApprox modelTheory
          (firstCoefficient * secondCoefficient) (exponent + exponent) point)
        (dyadicScalarApprox modelTheory firstCoefficient exponent
          (dyadicScalarApprox modelTheory secondCoefficient exponent point)) =
      |dyadicFloorValue (firstCoefficient * secondCoefficient)
          (exponent + exponent) -
        dyadicFloorValue firstCoefficient exponent *
          dyadicFloorValue secondCoefficient exponent| * ‖point‖ := by
  unfold dyadicScalarApprox
  rw [intDivTwoPow_comp modelTheory,
    dist_intDivTwoPow modelTheory]
  unfold dyadicFloorValue
  push_cast
  congr 1
  congr 1
  field_simp
  ring

/-- The completed real scalar action is multiplicative in its coefficient. -/
theorem realScalar_mul (firstCoefficient secondCoefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    realScalar modelTheory (firstCoefficient * secondCoefficient) point =
      realScalar modelTheory firstCoefficient
        (realScalar modelTheory secondCoefficient point) := by
  have productTendsto := (tendsto_dyadicScalarApprox modelTheory
    (firstCoefficient * secondCoefficient) point).comp tendsto_double_atTop
  have compositionTendsto := tendsto_dyadicScalarApprox_comp modelTheory
    firstCoefficient secondCoefficient point
  have limitDistance := productTendsto.dist compositionTendsto
  have doubledCoefficientTendsto :=
    (tendsto_dyadicFloorValue (firstCoefficient * secondCoefficient)).comp
      tendsto_double_atTop
  have coefficientError : Tendsto (fun exponent =>
      |dyadicFloorValue (firstCoefficient * secondCoefficient)
          (exponent + exponent) -
        dyadicFloorValue firstCoefficient exponent *
          dyadicFloorValue secondCoefficient exponent| * ‖point‖) atTop
      (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_mul] using
      ((doubledCoefficientTendsto.sub
        ((tendsto_dyadicFloorValue firstCoefficient).mul
          (tendsto_dyadicFloorValue secondCoefficient))).abs.mul_const ‖point‖)
  have distanceZero : Tendsto (fun exponent =>
      dist (dyadicScalarApprox modelTheory
          (firstCoefficient * secondCoefficient) (exponent + exponent) point)
        (dyadicScalarApprox modelTheory firstCoefficient exponent
          (dyadicScalarApprox modelTheory secondCoefficient exponent point)))
      atTop (𝓝 0) :=
    coefficientError.congr' (Eventually.of_forall fun exponent =>
      (dist_dyadicScalarApprox_mul modelTheory firstCoefficient
        secondCoefficient exponent point).symm)
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique limitDistance distanceZero

/-- The completed scalar operation as the actual real scalar action on the
dyadic hull. -/
noncomputable instance instSMulReal :
    SMul ℝ (DyadicBalancedHull model modelTheory) where
  smul := realScalar modelTheory

@[simp]
theorem real_smul_eq_realScalar (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    coefficient • point = realScalar modelTheory coefficient point :=
  rfl

/-- The limit scalar laws install an honest real module structure. -/
noncomputable instance instModuleReal :
    Module ℝ (DyadicBalancedHull model modelTheory) where
  one_smul := realScalar_one modelTheory
  mul_smul := realScalar_mul modelTheory
  smul_zero := realScalar_zero_point modelTheory
  smul_add := realScalar_add modelTheory
  add_smul := realScalar_add_coefficient modelTheory
  zero_smul := realScalar_zero modelTheory

/-- Exact norm homogeneity makes the reconstructed real module a normed
space.  Together with the existing `CompleteSpace` instance, this is the
promised real Banach-space structure on the hull. -/
noncomputable instance instNormedSpaceReal :
    NormedSpace ℝ (DyadicBalancedHull model modelTheory) where
  norm_smul_le := by
    intro coefficient point
    rw [real_smul_eq_realScalar, norm_realScalar modelTheory,
      Real.norm_eq_abs]

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
