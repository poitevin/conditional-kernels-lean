import GurarijBanachLattice.ModelTheory.ExternalDyadicScalar

/-!
# Exact norm laws for the dyadic scalar action

The triangle estimate for integer multiples is sharp on the reconstructed
dyadic hull.  The key point is that halving is an additive inverse to
doubling and scales the norm exactly.  Powers of two therefore scale norms
exactly; an arbitrary natural multiple is recovered as a bounded fraction of
one sufficiently large power-of-two multiple.  This gives exact norm and
same-vector distance formulas for all integer-over-power-of-two scalars.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Halving a doubled hull point recovers the original point. -/
theorem half_two_nsmul
    (point : DyadicBalancedHull model modelTheory) :
    half modelTheory (2 • point) = point := by
  rw [two_nsmul, half_add modelTheory, half_add_half modelTheory]

/-- Doubling scales the hull norm exactly by two. -/
theorem norm_two_nsmul
    (point : DyadicBalancedHull model modelTheory) :
    ‖2 • point‖ = 2 * ‖point‖ := by
  have normIdentity := norm_half modelTheory (2 • point)
  rw [half_two_nsmul modelTheory] at normIdentity
  linarith

/-- Multiplication by a natural power of two scales norm exactly. -/
theorem norm_twoPow_nsmul (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖(2 ^ exponent : ℕ) • point‖ =
      (2 : ℝ) ^ exponent * ‖point‖ := by
  induction exponent generalizing point with
  | zero => simp only [pow_zero, one_nsmul, one_mul]
  | succ exponent induction =>
      rw [pow_succ, Nat.mul_comm, mul_nsmul, induction,
        norm_two_nsmul modelTheory, pow_succ]
      ring

/-- Iterated halving commutes with natural multiples. -/
theorem halfPow_nsmul (exponent numerator : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory exponent (numerator • point) =
      numerator • halfPow modelTheory exponent point := by
  simpa only [Int.ofNat_eq_natCast, Nat.cast_id] using
    halfPow_zsmul modelTheory exponent (numerator : ℤ) point

/-- Iterated halving cancels multiplication by the matching power of two in
the other order as well. -/
theorem halfPow_twoPow_nsmul (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory exponent ((2 ^ exponent : ℕ) • point) = point := by
  rw [halfPow_nsmul modelTheory, twoPow_nsmul_halfPow modelTheory]

/-- A numerator no larger than its displayed denominator has the sharp norm
formula.  The complementary numerator and the triangle inequality force the
reverse inequality to the standard `norm_nsmul_le` estimate. -/
theorem norm_nsmul_halfPow_of_le (numerator exponent : ℕ)
    (numeratorLe : numerator ≤ 2 ^ exponent)
    (point : DyadicBalancedHull model modelTheory) :
    ‖numerator • halfPow modelTheory exponent point‖ =
      (numerator : ℝ) * (1 / 2 : ℝ) ^ exponent * ‖point‖ := by
  let divided := halfPow modelTheory exponent point
  have dividedNorm : ‖divided‖ =
      (1 / 2 : ℝ) ^ exponent * ‖point‖ :=
    norm_halfPow modelTheory exponent point
  have numeratorUpper : ‖numerator • divided‖ ≤
      (numerator : ℝ) * ((1 / 2 : ℝ) ^ exponent * ‖point‖) := by
    calc
      ‖numerator • divided‖ ≤ numerator * ‖divided‖ := norm_nsmul_le
      _ = (numerator : ℝ) *
          ((1 / 2 : ℝ) ^ exponent * ‖point‖) := by rw [dividedNorm]
  have complementUpper : ‖(2 ^ exponent - numerator) • divided‖ ≤
      ((2 ^ exponent - numerator : ℕ) : ℝ) *
        ((1 / 2 : ℝ) ^ exponent * ‖point‖) := by
    calc
      ‖(2 ^ exponent - numerator) • divided‖ ≤
          ((2 ^ exponent - numerator : ℕ) : ℝ) * ‖divided‖ :=
        norm_nsmul_le
      _ = ((2 ^ exponent - numerator : ℕ) : ℝ) *
          ((1 / 2 : ℝ) ^ exponent * ‖point‖) := by rw [dividedNorm]
  have sumIdentity :
      numerator • divided + (2 ^ exponent - numerator) • divided = point := by
    rw [← add_nsmul, Nat.add_sub_of_le numeratorLe]
    exact twoPow_nsmul_halfPow modelTheory exponent point
  have triangleLower : ‖point‖ ≤ ‖numerator • divided‖ +
      ‖(2 ^ exponent - numerator) • divided‖ := by
    rw [← sumIdentity]
    exact _root_.norm_add_le _ _
  have coefficientIdentity :
      (numerator : ℝ) * (1 / 2 : ℝ) ^ exponent +
          ((2 ^ exponent - numerator : ℕ) : ℝ) *
            (1 / 2 : ℝ) ^ exponent = 1 := by
    have powerCancel :
        (2 : ℝ) ^ exponent * (1 / 2 : ℝ) ^ exponent = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (numerator : ℝ) * (1 / 2 : ℝ) ^ exponent +
            ((2 ^ exponent - numerator : ℕ) : ℝ) *
              (1 / 2 : ℝ) ^ exponent =
          (2 : ℝ) ^ exponent * (1 / 2 : ℝ) ^ exponent := by
        rw [Nat.cast_sub numeratorLe, Nat.cast_pow]
        push_cast
        ring
      _ = 1 := powerCancel
  have pointNormNonnegative : 0 ≤ ‖point‖ := _root_.norm_nonneg point
  apply le_antisymm
  · simpa only [mul_assoc] using numeratorUpper
  · nlinarith

/-- Every natural multiple scales the hull norm exactly. -/
theorem norm_nsmul_exact (numerator : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖numerator • point‖ = (numerator : ℝ) * ‖point‖ := by
  have numeratorLePower : numerator ≤ 2 ^ numerator := by
    induction numerator with
    | zero => norm_num
    | succ numerator induction =>
        rw [pow_succ]
        have oneLePower : 1 ≤ 2 ^ numerator :=
          Nat.one_le_pow numerator 2 (by norm_num)
        omega
  have boundedFormula := norm_nsmul_halfPow_of_le modelTheory
    numerator numerator numeratorLePower
    ((2 ^ numerator : ℕ) • point)
  rw [halfPow_twoPow_nsmul modelTheory,
    norm_twoPow_nsmul modelTheory] at boundedFormula
  have powerCancel :
      (1 / 2 : ℝ) ^ numerator * (2 : ℝ) ^ numerator = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    ‖numerator • point‖ =
        (numerator : ℝ) * (1 / 2 : ℝ) ^ numerator *
          ((2 : ℝ) ^ numerator * ‖point‖) := boundedFormula
    _ = (numerator : ℝ) *
        ((1 / 2 : ℝ) ^ numerator * (2 : ℝ) ^ numerator) * ‖point‖ := by
      ring
    _ = (numerator : ℝ) * ‖point‖ := by rw [powerCancel, mul_one]

/-- Every integer multiple scales the hull norm by the absolute numerator. -/
theorem norm_zsmul_exact (numerator : ℤ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖numerator • point‖ = (|numerator| : ℝ) * ‖point‖ := by
  calc
    ‖numerator • point‖ = ‖numerator.natAbs • point‖ := by
      rw [norm_natAbs_smul]
    _ = (numerator.natAbs : ℝ) * ‖point‖ :=
      norm_nsmul_exact modelTheory numerator.natAbs point
    _ = (|numerator| : ℝ) * ‖point‖ := by
      norm_num

/-- The intrinsic integer-over-power-of-two action has the sharp norm
formula, not merely the general triangle upper bound. -/
theorem norm_intDivTwoPow (numerator : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖intDivTwoPow modelTheory numerator exponent point‖ =
      (|numerator| : ℝ) / (2 : ℝ) ^ exponent * ‖point‖ := by
  unfold intDivTwoPow
  rw [norm_zsmul_exact modelTheory, norm_halfPow modelTheory]
  rw [div_pow]
  norm_num
  field_simp

/-- Negating a dyadic numerator negates its action. -/
theorem intDivTwoPow_neg_numerator (numerator : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory (-numerator) exponent point =
      -intDivTwoPow modelTheory numerator exponent point := by
  unfold intDivTwoPow
  rw [neg_zsmul]

/-- Subtracting two actions with a common denominator subtracts their
integer numerators. -/
theorem intDivTwoPow_sub_numerator (first second : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory first exponent point -
        intDivTwoPow modelTheory second exponent point =
      intDivTwoPow modelTheory (first - second) exponent point := by
  calc
    intDivTwoPow modelTheory first exponent point -
          intDivTwoPow modelTheory second exponent point =
        intDivTwoPow modelTheory first exponent point +
          intDivTwoPow modelTheory (-second) exponent point := by
      rw [sub_eq_add_neg, intDivTwoPow_neg_numerator modelTheory]
    _ = intDivTwoPow modelTheory (first + -second) exponent point :=
      (intDivTwoPow_add_numerator modelTheory first (-second) exponent point).symm
    _ = intDivTwoPow modelTheory (first - second) exponent point := by
      rw [sub_eq_add_neg]

/-- Two dyadic coefficients with a common denominator act on one point at
exactly their scalar distance times the point norm. -/
theorem dist_intDivTwoPow_same_exponent (first second : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (intDivTwoPow modelTheory first exponent point)
        (intDivTwoPow modelTheory second exponent point) =
      (|first - second| : ℝ) / (2 : ℝ) ^ exponent * ‖point‖ := by
  rw [dist_eq_norm, intDivTwoPow_sub_numerator modelTheory,
    norm_intDivTwoPow modelTheory]
  push_cast
  rfl

/-- Two dyadic actions with arbitrary displayed denominators may be
subtracted after refining both presentations to their common denominator. -/
theorem intDivTwoPow_sub (firstNumerator secondNumerator : ℤ)
    (firstExponent secondExponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory firstNumerator firstExponent point -
        intDivTwoPow modelTheory secondNumerator secondExponent point =
      intDivTwoPow modelTheory
        ((2 : ℤ) ^ secondExponent * firstNumerator -
          (2 : ℤ) ^ firstExponent * secondNumerator)
        (firstExponent + secondExponent) point := by
  rw [← intDivTwoPow_refinePow modelTheory firstNumerator firstExponent
      secondExponent point,
    ← intDivTwoPow_refinePow modelTheory secondNumerator secondExponent
      firstExponent point]
  rw [show secondExponent + firstExponent = firstExponent + secondExponent by
    omega]
  exact intDivTwoPow_sub_numerator modelTheory _ _ _ point

/-- Arbitrary dyadic coefficients act on one point at exactly their real
coefficient distance times the point norm. -/
theorem dist_intDivTwoPow (firstNumerator secondNumerator : ℤ)
    (firstExponent secondExponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    dist (intDivTwoPow modelTheory firstNumerator firstExponent point)
        (intDivTwoPow modelTheory secondNumerator secondExponent point) =
      |(firstNumerator : ℝ) / (2 : ℝ) ^ firstExponent -
          (secondNumerator : ℝ) / (2 : ℝ) ^ secondExponent| * ‖point‖ := by
  rw [dist_eq_norm,
    intDivTwoPow_sub modelTheory firstNumerator secondNumerator,
    norm_intDivTwoPow modelTheory]
  push_cast
  have firstPowerNonzero : (2 : ℝ) ^ firstExponent ≠ 0 := by positivity
  have secondPowerNonzero : (2 : ℝ) ^ secondExponent ≠ 0 := by positivity
  congr 1
  rw [← abs_of_nonneg (show 0 ≤ (2 : ℝ) ^
    (firstExponent + secondExponent) by positivity), ← abs_div]
  congr 1
  field_simp
  ring

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
