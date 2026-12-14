import GurarijBanachLattice.ModelTheory.ExternalDyadicCompleteness
import Mathlib.Analysis.Normed.Group.Int

/-!
# Dyadic scalar operations on the reconstructed hull

The first scalar operation needed for real-linear reconstruction is division
by two.  It is defined by radial contraction on representatives.  This file
proves that halving is a norm-scaling additive homomorphism, iterates it, and
packages integer-over-power-of-two actions with their basic algebra and norm
bound.  Extension from these dense scalars to all reals is left to a later
module.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- One contraction commutes with every contraction iterate. -/
theorem radialContraction_radialContractionPow_comm
    (model : ExternalStructure.{u}) (exponent : ℕ)
    (point : model.Carrier) :
    radialContraction model (radialContractionPow model exponent point) =
      radialContractionPow model exponent (radialContraction model point) := by
  calc
    radialContraction model (radialContractionPow model exponent point) =
        radialContractionPow model exponent.succ point :=
      (radialContractionPow_succ model exponent point).symm
    _ = radialContractionPow model exponent
          (radialContractionPow model 1 point) := by
      rw [← radialContractionPow_add]
    _ = radialContractionPow model exponent
          (radialContraction model point) := by
      rw [radialContractionPow_succ, radialContractionPow_zero]

namespace DyadicScalePoint

variable {model : ExternalStructure.{u}}

/-- Halve the formal value of a representative by contracting its carrier
point once without changing the displayed scale. -/
def half (representative : DyadicScalePoint model) : DyadicScalePoint model :=
  ⟨representative.exponent,
    radialContraction model representative.point⟩

/-- Representative halving respects cross-contraction equivalence. -/
theorem half_equivalent
    {first second : DyadicScalePoint model}
    (equivalent : Equivalent first second) :
    Equivalent (half first) (half second) := by
  unfold Equivalent half
  rw [← radialContraction_radialContractionPow_comm,
    ← radialContraction_radialContractionPow_comm]
  exact congrArg (radialContraction model) equivalent

/-- Representative halving distributes over common-scale addition. -/
theorem half_add
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (first second : DyadicScalePoint model) :
    half (add first second) = add (half first) (half second) := by
  unfold half add
  dsimp only
  congr 1
  rw [radialContraction_midpoint modelTheory,
    radialContraction_radialContractionPow_comm,
    radialContraction_radialContractionPow_comm]

/-- Adding two copies of a halved representative recovers the original
representative up to cross-contraction equivalence. -/
theorem add_half_half_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (representative : DyadicScalePoint model) :
    Equivalent (add (half representative) (half representative))
      representative := by
  unfold Equivalent add half
  dsimp only
  rw [midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]
  calc
    radialContractionPow model representative.exponent
        (radialContractionPow model representative.exponent
          (radialContraction model representative.point)) =
        radialContractionPow model
          (representative.exponent + representative.exponent)
          (radialContraction model representative.point) :=
      (radialContractionPow_add model representative.exponent
        representative.exponent _).symm
    _ = radialContractionPow model
          (representative.exponent + representative.exponent)
          (radialContractionPow model 1 representative.point) := by
      rw [radialContractionPow_succ, radialContractionPow_zero]
    _ = radialContractionPow model
          (representative.exponent + representative.exponent + 1)
          representative.point :=
      (radialContractionPow_add model
        (representative.exponent + representative.exponent) 1 _).symm

/-- Representative halving divides the scaled norm by two. -/
theorem scaledNorm_half
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (representative : DyadicScalePoint model) :
    scaledNorm (half representative) = scaledNorm representative / 2 := by
  unfold scaledNorm half radialContraction
  dsimp only
  rw [normPredicate_midpoint_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]
  ring

end DyadicScalePoint

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Halving on the dyadic hull, descended from radial contraction. -/
def half (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  Quotient.map' DyadicScalePoint.half
    (fun _ _ equivalent => DyadicScalePoint.half_equivalent equivalent)
    point

@[simp]
theorem half_mk (representative : DyadicScalePoint model) :
    half modelTheory (Quotient.mk'' representative) =
      Quotient.mk'' (DyadicScalePoint.half representative) :=
  rfl

/-- Hull halving distributes over addition. -/
theorem half_add (first second : DyadicBalancedHull model modelTheory) :
    half modelTheory (first + second) =
      half modelTheory first + half modelTheory second := by
  refine Quotient.ind₂' ?_ first second
  intro firstRepresentative secondRepresentative
  exact congrArg Quotient.mk''
    (DyadicScalePoint.half_add modelTheory firstRepresentative
      secondRepresentative)

/-- Two copies of a halved hull point add back to the point. -/
theorem half_add_half (point : DyadicBalancedHull model modelTheory) :
    half modelTheory point + half modelTheory point = point := by
  refine Quotient.ind' ?_ point
  intro representative
  exact Quotient.sound'
    (DyadicScalePoint.add_half_half_equivalent modelTheory representative)

/-- Halving divides the hull norm by two. -/
theorem norm_half (point : DyadicBalancedHull model modelTheory) :
    ‖half modelTheory point‖ = ‖point‖ / 2 := by
  refine Quotient.ind' ?_ point
  exact DyadicScalePoint.scaledNorm_half modelTheory

/-- Halving as an additive endomorphism. -/
def halfHom :
    DyadicBalancedHull model modelTheory →+
      DyadicBalancedHull model modelTheory where
  toFun := half modelTheory
  map_zero' := by
    apply (norm_eq_zero_iff modelTheory _).1
    calc
      norm modelTheory (half modelTheory (zero modelTheory)) =
          norm modelTheory (zero modelTheory) / 2 :=
        norm_half modelTheory (zero modelTheory)
      _ = 0 := by
        rw [(norm_eq_zero_iff modelTheory (zero modelTheory)).2 rfl]
        norm_num
  map_add' := half_add modelTheory

/-- Iterated division by a power of two. -/
def halfPow (exponent : ℕ) (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  (half modelTheory)^[exponent] point

@[simp]
theorem halfPow_zero (point : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory 0 point = point :=
  rfl

@[simp]
theorem halfPow_succ (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory exponent.succ point =
      half modelTheory (halfPow modelTheory exponent point) := by
  exact Function.iterate_succ_apply' (half modelTheory) exponent point

/-- Iterated halving divides norm by the corresponding power of two. -/
theorem norm_halfPow (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖halfPow modelTheory exponent point‖ =
      (1 / 2 : ℝ) ^ exponent * ‖point‖ := by
  induction exponent with
  | zero => simp only [halfPow_zero, pow_zero, one_mul]
  | succ exponent induction =>
      rw [halfPow_succ, norm_half, induction, pow_succ]
      ring

/-- Iterated halving is additive. -/
theorem halfPow_add (exponent : ℕ)
    (first second : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory exponent (first + second) =
      halfPow modelTheory exponent first +
        halfPow modelTheory exponent second := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [halfPow_succ, halfPow_succ, halfPow_succ, induction,
        half_add modelTheory]

/-- Iteration composes by addition of denominator exponents. -/
theorem halfPow_add_exponents (first second : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory (first + second) point =
      halfPow modelTheory first (halfPow modelTheory second point) := by
  exact Function.iterate_add_apply (half modelTheory) first second point

/-- Iterated halving commutes with integer multiples. -/
theorem halfPow_zsmul (exponent : ℕ) (numerator : ℤ)
    (point : DyadicBalancedHull model modelTheory) :
    halfPow modelTheory exponent (numerator • point) =
      numerator • halfPow modelTheory exponent point := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [halfPow_succ, halfPow_succ, induction]
      exact (halfHom modelTheory).map_zsmul
        (halfPow modelTheory exponent point) numerator

/-- Doubling cancels one halving. -/
theorem two_nsmul_half (point : DyadicBalancedHull model modelTheory) :
    2 • half modelTheory point = point := by
  simpa only [two_nsmul] using half_add_half modelTheory point

/-- Multiplication by `2^n` cancels `n` iterated halvings. -/
theorem twoPow_nsmul_halfPow (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    (2 ^ exponent : ℕ) • halfPow modelTheory exponent point = point := by
  induction exponent with
  | zero => simp only [pow_zero, one_nsmul, halfPow_zero]
  | succ exponent induction =>
      rw [pow_succ, Nat.mul_comm, mul_nsmul, halfPow_succ,
        two_nsmul_half, induction]

/-- The integer-over-power-of-two action used to approximate real scalars. -/
def intDivTwoPow (numerator : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  numerator • halfPow modelTheory exponent point

/-- Integer-over-power-of-two action is additive in the vector argument. -/
theorem intDivTwoPow_add (numerator : ℤ) (exponent : ℕ)
    (first second : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory numerator exponent (first + second) =
      intDivTwoPow modelTheory numerator exponent first +
        intDivTwoPow modelTheory numerator exponent second := by
  unfold intDivTwoPow
  rw [halfPow_add modelTheory, zsmul_add]

/-- The dyadic action is additive in its integer numerator. -/
theorem intDivTwoPow_add_numerator (first second : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory (first + second) exponent point =
      intDivTwoPow modelTheory first exponent point +
        intDivTwoPow modelTheory second exponent point := by
  unfold intDivTwoPow
  exact add_zsmul _ first second

/-- Refining a dyadic presentation by one denominator power and doubling its
numerator leaves the action unchanged. -/
theorem intDivTwoPow_refine (numerator : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory (2 * numerator) (exponent + 1) point =
      intDivTwoPow modelTheory numerator exponent point := by
  unfold intDivTwoPow
  rw [show exponent + 1 = exponent.succ by omega, halfPow_succ]
  calc
    (2 * numerator) • half modelTheory
          (halfPow modelTheory exponent point) =
        (numerator + numerator) • half modelTheory
          (halfPow modelTheory exponent point) := by
      congr 1
      ring
    _ = numerator • half modelTheory (halfPow modelTheory exponent point) +
          numerator • half modelTheory
            (halfPow modelTheory exponent point) := by
      rw [add_zsmul]
    _ = numerator •
          (half modelTheory (halfPow modelTheory exponent point) +
            half modelTheory (halfPow modelTheory exponent point)) := by
      rw [zsmul_add]
    _ = numerator • halfPow modelTheory exponent point := by
      rw [half_add_half modelTheory]

/-- Refining by any number of denominator powers and multiplying the
numerator by the matching power of two leaves the action unchanged. -/
theorem intDivTwoPow_refinePow (numerator : ℤ) (exponent shift : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory ((2 : ℤ) ^ shift * numerator)
        (exponent + shift) point =
      intDivTwoPow modelTheory numerator exponent point := by
  induction shift with
  | zero =>
      simp only [pow_zero, one_mul, Nat.add_zero]
  | succ shift induction =>
      have numeratorIdentity :
          (2 : ℤ) ^ (shift + 1) * numerator =
            2 * ((2 : ℤ) ^ shift * numerator) := by
        rw [pow_succ]
        ring
      have exponentIdentity :
          exponent + (shift + 1) = (exponent + shift) + 1 := by
        omega
      rw [numeratorIdentity, exponentIdentity,
        intDivTwoPow_refine modelTheory, induction]

/-- Cross-multiplication equality of two dyadic presentations gives the same
action on every hull point. -/
theorem intDivTwoPow_eq_of_cross_mul
    (firstNumerator secondNumerator : ℤ)
    (firstExponent secondExponent : ℕ)
    (crossEquality :
      (2 : ℤ) ^ secondExponent * firstNumerator =
        (2 : ℤ) ^ firstExponent * secondNumerator)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory firstNumerator firstExponent point =
      intDivTwoPow modelTheory secondNumerator secondExponent point := by
  calc
    intDivTwoPow modelTheory firstNumerator firstExponent point =
        intDivTwoPow modelTheory
          ((2 : ℤ) ^ secondExponent * firstNumerator)
          (firstExponent + secondExponent) point :=
      (intDivTwoPow_refinePow modelTheory firstNumerator firstExponent
        secondExponent point).symm
    _ = intDivTwoPow modelTheory
          ((2 : ℤ) ^ firstExponent * secondNumerator)
          (firstExponent + secondExponent) point := by
      rw [crossEquality]
    _ = intDivTwoPow modelTheory
          ((2 : ℤ) ^ firstExponent * secondNumerator)
          (secondExponent + firstExponent) point := by
      rw [Nat.add_comm]
    _ = intDivTwoPow modelTheory secondNumerator secondExponent point :=
      intDivTwoPow_refinePow modelTheory secondNumerator secondExponent
        firstExponent point

/-- Composition multiplies integer numerators and adds denominator
exponents. -/
theorem intDivTwoPow_comp (firstNumerator secondNumerator : ℤ)
    (firstExponent secondExponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    intDivTwoPow modelTheory firstNumerator firstExponent
        (intDivTwoPow modelTheory secondNumerator secondExponent point) =
      intDivTwoPow modelTheory (firstNumerator * secondNumerator)
        (firstExponent + secondExponent) point := by
  unfold intDivTwoPow
  rw [halfPow_zsmul modelTheory, ← halfPow_add_exponents modelTheory,
    smul_smul]

/-- The dyadic action has the expected norm upper bound. -/
theorem norm_intDivTwoPow_le (numerator : ℤ) (exponent : ℕ)
    (point : DyadicBalancedHull model modelTheory) :
    ‖intDivTwoPow modelTheory numerator exponent point‖ ≤
      (|numerator| : ℝ) / (2 : ℝ) ^ exponent * ‖point‖ := by
  unfold intDivTwoPow
  calc
    ‖numerator • halfPow modelTheory exponent point‖ ≤
        |numerator| * ‖halfPow modelTheory exponent point‖ :=
      by simpa only [Int.norm_eq_abs, Int.cast_abs] using
        (norm_zsmul_le numerator (halfPow modelTheory exponent point))
    _ = (|numerator| : ℝ) / (2 : ℝ) ^ exponent * ‖point‖ := by
      rw [norm_halfPow, div_pow]
      norm_num
      field_simp

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
