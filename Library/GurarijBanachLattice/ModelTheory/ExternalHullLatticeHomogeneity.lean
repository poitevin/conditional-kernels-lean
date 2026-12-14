import GurarijBanachLattice.ModelTheory.ExternalHullLatticeAbs

/-!
# Homogeneity of reconstructed lattice absolute value

The explicit rational `(BL1)` scheme controls lattice absolute value under
every genuine unit-dyadic scalar term.  This file identifies those term
evaluations with scalar multiplication in each fixed-scale copy of the
external carrier, transfers `(BL1)` to the dyadic hull, and extends the
identity first across `[0,1]` by density and continuity and then to all real
scalars.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Hull halving is multiplication by one half for the reconstructed real
scalar action. -/
theorem half_eq_half_smul
    (point : DyadicBalancedHull model modelTheory) :
    half modelTheory point = (1 / 2 : ℝ) • point := by
  rw [real_smul_eq_realScalar,
    realScalar_eq_intDivTwoPow modelTheory (1 / 2 : ℝ) 1 1 (by norm_num)]
  simp only [intDivTwoPow, halfPow_succ, halfPow_zero, one_zsmul]

/-- The primitive midpoint embeds as the average in the reconstructed real
Banach space. -/
theorem ofCarrier_midpoint (left right : model.Carrier) :
    ofCarrier modelTheory (model.midpoint left right) =
      (1 / 2 : ℝ) •
        (ofCarrier modelTheory left + ofCarrier modelTheory right) := by
  rw [← half_eq_half_smul modelTheory]
  change Quotient.mk'' (DyadicScalePoint.mk 0 (model.midpoint left right)) =
    Quotient.mk''
      (DyadicScalePoint.half
        (DyadicScalePoint.add
          (DyadicScalePoint.mk 0 left) (DyadicScalePoint.mk 0 right)))
  apply Quotient.sound'
  rfl

/-- Evaluation of a genuine unit-dyadic scalar term agrees, after embedding
the external carrier, with reconstructed real scalar multiplication. -/
theorem ofCarrier_eval_smulTerm (coefficient : UnitDyadic)
    (point : model.Carrier) :
    ofCarrier modelTheory
        (model.evalTerm (coefficient.smulTerm (.variable 0))
          (fun _ : Fin 1 => point)) =
      (coefficient.value : ℝ) • ofCarrier modelTheory point := by
  induction coefficient with
  | zero =>
      simp only [UnitDyadic.smulTerm, evalTerm, UnitDyadic.value,
        Rat.cast_zero, zero_smul]
      rfl
  | one => simp only [UnitDyadic.smulTerm, UnitDyadic.value,
      evalTerm, Rat.cast_one, one_smul]
  | neg coefficient induction =>
      simp only [UnitDyadic.smulTerm, evalTerm, UnitDyadic.value,
        Rat.cast_neg]
      rw [show ofCarrier modelTheory (model.neg
          (model.evalTerm (coefficient.smulTerm (.variable 0))
            (fun _ : Fin 1 => point))) =
          -ofCarrier modelTheory
            (model.evalTerm (coefficient.smulTerm (.variable 0))
              (fun _ : Fin 1 => point)) by rfl,
        induction]
      module
  | midpoint left right leftInduction rightInduction =>
      simp only [UnitDyadic.smulTerm, evalTerm, UnitDyadic.value,
        Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      rw [ofCarrier_midpoint modelTheory, leftInduction, rightInduction]
      module

/-- Iterated hull halving acts on a representative by iterated radial
contraction without changing its displayed scale. -/
theorem halfPow_mk (halvingExponent : ℕ)
    (representative : DyadicScalePoint model) :
    halfPow modelTheory halvingExponent (Quotient.mk'' representative) =
      Quotient.mk''
        (DyadicScalePoint.mk representative.exponent
          (radialContractionPow model halvingExponent representative.point)) := by
  induction halvingExponent with
  | zero => rfl
  | succ halvingExponent induction =>
      rw [halfPow_succ, induction]
      rw [radialContractionPow_succ]
      rfl

/-- A fixed-scale external point is its scale-zero copy multiplied by the
corresponding power of two. -/
theorem atScale_eq_pow_smul_ofCarrier (exponent : ℕ)
    (point : model.Carrier) :
    atScale modelTheory exponent point =
      ((2 : ℝ) ^ exponent) • ofCarrier modelTheory point := by
  have halfPowEq :
      halfPow modelTheory exponent (atScale modelTheory exponent point) =
        ofCarrier modelTheory point := by
    change halfPow modelTheory exponent
        (Quotient.mk'' (DyadicScalePoint.mk exponent point)) =
      Quotient.mk'' (DyadicScalePoint.mk 0 point)
    rw [halfPow_mk modelTheory]
    change Quotient.mk''
        (DyadicScalePoint.mk exponent
          (radialContractionPow model exponent point)) =
      Quotient.mk'' (DyadicScalePoint.mk 0 point)
    apply Quotient.sound'
    rfl
  calc
    atScale modelTheory exponent point =
        (2 ^ exponent : ℕ) •
          halfPow modelTheory exponent
            (atScale modelTheory exponent point) :=
      (twoPow_nsmul_halfPow modelTheory exponent _).symm
    _ = (2 ^ exponent : ℕ) • ofCarrier modelTheory point := by rw [halfPowEq]
    _ = ((2 : ℝ) ^ exponent) • ofCarrier modelTheory point := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      norm_num

/-- A genuine unit-dyadic scalar term computes scalar multiplication inside
every fixed-scale copy of the external carrier. -/
theorem atScale_eval_smulTerm (coefficient : UnitDyadic) (exponent : ℕ)
    (point : model.Carrier) :
    atScale modelTheory exponent
        (model.evalTerm (coefficient.smulTerm (.variable 0))
          (fun _ : Fin 1 => point)) =
      (coefficient.value : ℝ) • atScale modelTheory exponent point := by
  rw [atScale_eq_pow_smul_ofCarrier modelTheory,
    ofCarrier_eval_smulTerm modelTheory,
    atScale_eq_pow_smul_ofCarrier modelTheory]
  module

/-- The arbitrary `(BL1)` instance, extracted from the concrete rational
theory, evaluates to dyadic homogeneity on the external carrier. -/
theorem latticeAbs_eval_smulTerm
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (coefficient : UnitDyadic)
    (point : model.Carrier) :
    model.latticeAbs
        (model.evalTerm (coefficient.smulTerm (.variable 0))
          (fun _ : Fin 1 => point)) =
      model.evalTerm
        (coefficient.magnitude.smulTerm
          (.latticeAbs (.variable 0)))
        (fun _ : Fin 1 => point) := by
  have axiomMem : bl1Sentence coefficient ∈
      rationalRealBanachLatticeAxiomTheory :=
    Or.inr (Or.inl ⟨coefficient, rfl⟩)
  have identity := evalTerm_eq_of_termEqualitySentence_mem modelTheory
    axiomMem (fun _ : Fin 1 => point)
  simpa only [bl1Sentence, bl1LeftTerm, bl1RightTerm, evalTerm] using identity

/-- Replacing the variable in a scalar term by lattice absolute value is
semantically the same as evaluating that scalar term at the absolute value. -/
theorem eval_smulTerm_latticeAbs (coefficient : UnitDyadic)
    (point : model.Carrier) :
    model.evalTerm
        (coefficient.smulTerm (.latticeAbs (.variable 0)))
        (fun _ : Fin 1 => point) =
      model.evalTerm (coefficient.smulTerm (.variable 0))
        (fun _ : Fin 1 => model.latticeAbs point) := by
  induction coefficient with
  | zero => rfl
  | one => rfl
  | neg coefficient induction =>
      simp only [UnitDyadic.smulTerm, evalTerm]
      rw [induction]
  | midpoint left right leftInduction rightInduction =>
      simp only [UnitDyadic.smulTerm, evalTerm]
      rw [leftInduction, rightInduction]

/-- Hull lattice absolute value has the homogeneity asserted by `(BL1)` for
every signed unit-dyadic coefficient. -/
theorem latticeAbs_smul_unitDyadic (coefficient : UnitDyadic)
    (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory ((coefficient.value : ℝ) • point) =
      |(coefficient.value : ℝ)| • latticeAbs modelTheory point := by
  refine Quotient.ind' ?_ point
  rintro ⟨exponent, carrierPoint⟩
  change latticeAbs modelTheory
      ((coefficient.value : ℝ) •
        atScale modelTheory exponent carrierPoint) =
    |(coefficient.value : ℝ)| •
      atScale modelTheory exponent (model.latticeAbs carrierPoint)
  rw [← atScale_eval_smulTerm modelTheory]
  change atScale modelTheory exponent
      (model.latticeAbs
        (model.evalTerm (coefficient.smulTerm (.variable 0))
          (fun _ : Fin 1 => carrierPoint))) = _
  rw [latticeAbs_eval_smulTerm modelTheory,
    eval_smulTerm_latticeAbs,
    atScale_eval_smulTerm modelTheory]
  rw [UnitDyadic.value_magnitude]
  norm_cast

/-- Positive homogeneity first extends from unit dyadics to every real
coefficient in the closed unit interval by density and continuity. -/
theorem latticeAbs_smul_of_nonneg_of_le_one (coefficient : ℝ)
    (coefficientNonnegative : 0 ≤ coefficient)
    (coefficientLeOne : coefficient ≤ 1)
    (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory (coefficient • point) =
      coefficient • latticeAbs modelTheory point := by
  let coefficientInUnitInterval : Set.Icc (0 : ℝ) 1 :=
    ⟨coefficient, coefficientNonnegative, coefficientLeOne⟩
  let left : Set.Icc (0 : ℝ) 1 → DyadicBalancedHull model modelTheory :=
    fun scalar => latticeAbs modelTheory ((scalar : ℝ) • point)
  let right : Set.Icc (0 : ℝ) 1 → DyadicBalancedHull model modelTheory :=
    fun scalar => (scalar : ℝ) • latticeAbs modelTheory point
  have leftContinuous : Continuous left :=
    (latticeAbs_lipschitz modelTheory).continuous.comp
      (continuous_subtype_val.smul continuous_const)
  have rightContinuous : Continuous right :=
    continuous_subtype_val.smul continuous_const
  have equalFunctions : left = right := by
    apply Continuous.ext_on UnitDyadic.dense_unitIntervalValues
      leftContinuous rightContinuous
    intro dyadic dyadicMem
    obtain ⟨exponent, numerator, bound, valueEq⟩ := dyadicMem
    let presented := UnitDyadic.ofNatDivPow exponent numerator bound
    have presentedValue : (presented.value : ℝ) = (dyadic : ℝ) := by
      calc
        (presented.value : ℝ) =
            (((numerator : ℚ) / (2 : ℚ) ^ exponent : ℚ) : ℝ) := by
          rw [show presented.value =
              (numerator : ℚ) / (2 : ℚ) ^ exponent by
            exact UnitDyadic.value_ofNatDivPow exponent numerator bound]
        _ = (numerator : ℝ) / (2 : ℝ) ^ exponent := by
          push_cast
          norm_num
        _ = (dyadic : ℝ) := valueEq.symm
    have homogeneity :=
      latticeAbs_smul_unitDyadic modelTheory presented point
    change latticeAbs modelTheory ((dyadic : ℝ) • point) =
      (dyadic : ℝ) • latticeAbs modelTheory point
    rw [← presentedValue]
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ presented.value by
      rw [presentedValue]
      exact dyadic.2.1)] using homogeneity
  exact congrFun equalFunctions coefficientInUnitInterval

/-- Hull lattice absolute value is homogeneous for every nonnegative real
scalar. -/
theorem latticeAbs_smul_of_nonneg (coefficient : ℝ)
    (coefficientNonnegative : 0 ≤ coefficient)
    (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory (coefficient • point) =
      coefficient • latticeAbs modelTheory point := by
  obtain ⟨denominator, coefficientLtDenominator⟩ :=
    exists_nat_gt coefficient
  have denominatorPositive : (0 : ℝ) < denominator :=
    lt_of_le_of_lt coefficientNonnegative coefficientLtDenominator
  have inverseNonnegative : (0 : ℝ) ≤ 1 / denominator := by positivity
  have inverseLeOne : (1 : ℝ) / denominator ≤ 1 := by
    rw [div_le_one denominatorPositive]
    have denominatorNonzero : denominator ≠ 0 := by
      intro denominatorZero
      subst denominator
      norm_num at denominatorPositive
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr denominatorNonzero)
  have ratioNonnegative : (0 : ℝ) ≤ coefficient / denominator := by
    positivity
  have ratioLeOne : coefficient / (denominator : ℝ) ≤ 1 := by
    rw [div_le_one denominatorPositive]
    exact coefficientLtDenominator.le
  have inverseHomogeneity :=
    latticeAbs_smul_of_nonneg_of_le_one modelTheory
      ((1 : ℝ) / denominator) inverseNonnegative inverseLeOne
      ((denominator : ℝ) • point)
  have inverseHomogeneity' :
      latticeAbs modelTheory point =
        ((1 : ℝ) / denominator) •
          latticeAbs modelTheory ((denominator : ℝ) • point) := by
    simpa only [smul_smul, div_mul_cancel₀ _ denominatorPositive.ne',
      one_smul] using inverseHomogeneity
  have naturalHomogeneity :
      latticeAbs modelTheory ((denominator : ℝ) • point) =
        (denominator : ℝ) • latticeAbs modelTheory point := by
    calc
      latticeAbs modelTheory ((denominator : ℝ) • point) =
          (denominator : ℝ) • ((1 : ℝ) / denominator) •
            latticeAbs modelTheory ((denominator : ℝ) • point) := by
        rw [← mul_smul]
        field_simp
        rw [one_smul]
      _ = (denominator : ℝ) • latticeAbs modelTheory point := by
        rw [← inverseHomogeneity']
  have ratioHomogeneity :=
    latticeAbs_smul_of_nonneg_of_le_one modelTheory
      (coefficient / denominator) ratioNonnegative ratioLeOne
      ((denominator : ℝ) • point)
  calc
    latticeAbs modelTheory (coefficient • point) =
        latticeAbs modelTheory
          ((coefficient / denominator) •
            ((denominator : ℝ) • point)) := by
      rw [smul_smul]
      congr 2
      exact (div_mul_cancel₀ coefficient denominatorPositive.ne').symm
    _ = (coefficient / denominator) •
          latticeAbs modelTheory ((denominator : ℝ) • point) :=
      ratioHomogeneity
    _ = (coefficient / denominator) •
          ((denominator : ℝ) • latticeAbs modelTheory point) := by
      rw [naturalHomogeneity]
    _ = coefficient • latticeAbs modelTheory point := by
      rw [smul_smul, div_mul_cancel₀ coefficient denominatorPositive.ne']

/-- The signed real homogeneity formula follows from positive homogeneity
and evenness. -/
theorem latticeAbs_smul (coefficient : ℝ)
    (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory (coefficient • point) =
      |coefficient| • latticeAbs modelTheory point := by
  by_cases coefficientNonnegative : 0 ≤ coefficient
  · simpa only [abs_of_nonneg coefficientNonnegative] using
      latticeAbs_smul_of_nonneg modelTheory coefficient
        coefficientNonnegative point
  · have coefficientNonpositive : coefficient ≤ 0 :=
      le_of_not_ge coefficientNonnegative
    calc
      latticeAbs modelTheory (coefficient • point) =
          latticeAbs modelTheory (-((-coefficient) • point)) := by
        congr 1
        module
      _ = latticeAbs modelTheory ((-coefficient) • point) :=
        latticeAbs_neg modelTheory _
      _ = (-coefficient) • latticeAbs modelTheory point :=
        latticeAbs_smul_of_nonneg modelTheory (-coefficient)
          (neg_nonneg.mpr coefficientNonpositive) point
      _ = |coefficient| • latticeAbs modelTheory point := by
        rw [abs_of_nonpos coefficientNonpositive]

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
