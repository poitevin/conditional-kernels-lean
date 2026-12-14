import GurarijBanachLattice.Foundations.UnitBallTerm

/-!
# Dyadic scalar terms

The bounded language has no scalar-multiplication symbol.  Its dyadic
scalars in `[-1,1]` are instead generated from `0`, `1`, negation, and
midpoint.  This file records that coefficient syntax, proves its numerical
value is a signed integer divided by a power of two and lies in the unit
interval, and realizes its action as a genuine `UnitBallTerm`.
-/

namespace GurarijBanachLattice

noncomputable section

/-- A signed dyadic coefficient in the unit interval, presented by the
operations available in the bounded language. -/
inductive UnitDyadic where
  | zero
  | one
  | neg (coefficient : UnitDyadic)
  | midpoint (left right : UnitDyadic)
  deriving DecidableEq

namespace UnitDyadic

/-- The rational value represented by a bounded dyadic coefficient. -/
@[simp]
def value : UnitDyadic → ℚ
  | .zero => 0
  | .one => 1
  | .neg coefficient => -coefficient.value
  | .midpoint left right => (left.value + right.value) / 2

/-- A denominator exponent computed from the coefficient syntax. -/
@[simp]
def exponent : UnitDyadic → ℕ
  | .zero => 0
  | .one => 0
  | .neg coefficient => coefficient.exponent
  | .midpoint left right => left.exponent + right.exponent + 1

/-- A signed numerator over the computed power-of-two denominator. -/
@[simp]
def numerator : UnitDyadic → ℤ
  | .zero => 0
  | .one => 1
  | .neg coefficient => -coefficient.numerator
  | .midpoint left right =>
      left.numerator * 2 ^ right.exponent +
        right.numerator * 2 ^ left.exponent

/-- Every represented value is literally an integer divided by a power of
two. -/
theorem value_eq_numerator_div_pow (coefficient : UnitDyadic) :
    coefficient.value =
      (coefficient.numerator : ℚ) / (2 : ℚ) ^ coefficient.exponent := by
  induction coefficient with
  | zero => norm_num
  | one => norm_num
  | neg coefficient induction =>
      simp only [value, numerator, exponent, Int.cast_neg, induction]
      ring
  | midpoint left right leftInduction rightInduction =>
      simp only [value, numerator, exponent, leftInduction, rightInduction,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      field_simp
      ring

/-- The coefficient syntax stays inside the closed unit interval. -/
theorem abs_value_le_one (coefficient : UnitDyadic) :
    |coefficient.value| ≤ 1 := by
  induction coefficient with
  | zero => norm_num
  | one => norm_num
  | neg coefficient induction => simpa only [value, abs_neg] using induction
  | midpoint left right leftInduction rightInduction =>
      rw [value, abs_div]
      norm_num
      calc
        |left.value + right.value| / 2 ≤
            (|left.value| + |right.value|) / 2 := by
          gcongr
          exact abs_add_le _ _
        _ ≤ 1 := by linarith

/-- The canonical coefficient `2⁻ⁿ`, obtained by repeatedly taking the
midpoint with zero. -/
@[simp]
def invTwoPow : ℕ → UnitDyadic
  | 0 => .one
  | n + 1 => .midpoint (invTwoPow n) .zero

@[simp]
theorem value_invTwoPow (n : ℕ) :
    (invTwoPow n).value = (1 / 2 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n induction =>
      simp only [invTwoPow, value, induction, add_zero, pow_succ]
      ring

/-- A bounded nonnegative numerator over a power of two, constructed
recursively from zero, one, and midpoint. -/
def ofNatDivPow : (exponent numerator : ℕ) →
    numerator ≤ 2 ^ exponent → UnitDyadic
  | 0, 0, _ => .zero
  | 0, _ + 1, _ => .one
  | exponent + 1, numerator, bound =>
      if lowerHalf : numerator ≤ 2 ^ exponent then
        .midpoint (ofNatDivPow exponent numerator lowerHalf) .zero
      else
        .midpoint .one
          (ofNatDivPow exponent (numerator - 2 ^ exponent) (by
            rw [pow_succ] at bound
            omega))

/-- The recursively constructed nonnegative coefficient has the requested
numerical value. -/
theorem value_ofNatDivPow (exponent numerator : ℕ)
    (bound : numerator ≤ 2 ^ exponent) :
    (ofNatDivPow exponent numerator bound).value =
      (numerator : ℚ) / (2 : ℚ) ^ exponent := by
  induction exponent generalizing numerator with
  | zero =>
      cases numerator with
      | zero => simp [ofNatDivPow]
      | succ numerator =>
          have : numerator = 0 := by
            norm_num at bound
            omega
          subst numerator
          norm_num [ofNatDivPow]
  | succ exponent induction =>
      simp only [ofNatDivPow]
      split_ifs with lowerHalf
      · rw [value, induction]
        simp only [value, add_zero, pow_succ]
        ring
      · have upperHalf : numerator - 2 ^ exponent ≤ 2 ^ exponent := by
          rw [pow_succ] at bound
          omega
        have base_le : 2 ^ exponent ≤ numerator := by omega
        rw [value, induction _ upperHalf]
        simp only [value, pow_succ]
        push_cast [base_le]
        field_simp
        ring

/-- Dyadic coefficients `numerator / 2 ^ exponent` in `[0,1]` approximate
every real coefficient in that interval. -/
theorem exists_natDivPow_close {coefficient : ℝ}
    (coefficientNonnegative : 0 ≤ coefficient)
    (coefficientLeOne : coefficient ≤ 1) {epsilon : ℝ}
    (epsilonPositive : 0 < epsilon) :
    ∃ exponent numerator : ℕ, ∃ _bound : numerator ≤ 2 ^ exponent,
      |(numerator : ℝ) / (2 : ℝ) ^ exponent - coefficient| < epsilon := by
  obtain ⟨exponent, exponentBound⟩ :=
    exists_pow_lt_of_lt_one epsilonPositive (by norm_num : (1 / 2 : ℝ) < 1)
  let numerator : ℕ := ⌊coefficient * (2 : ℝ) ^ exponent⌋₊
  have powerPositive : (0 : ℝ) < (2 : ℝ) ^ exponent := by positivity
  have productNonnegative :
      0 ≤ coefficient * (2 : ℝ) ^ exponent :=
    mul_nonneg coefficientNonnegative powerPositive.le
  have numeratorLeProduct :
      (numerator : ℝ) ≤ coefficient * (2 : ℝ) ^ exponent :=
    Nat.floor_le productNonnegative
  have numeratorBound : numerator ≤ 2 ^ exponent := by
    have castBound :
        (numerator : ℝ) ≤ ((2 ^ exponent : ℕ) : ℝ) := by
      calc
        (numerator : ℝ) ≤ coefficient * (2 : ℝ) ^ exponent :=
          numeratorLeProduct
        _ ≤ (2 : ℝ) ^ exponent := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right coefficientLeOne powerPositive.le
        _ = ((2 ^ exponent : ℕ) : ℝ) := by norm_num
    exact_mod_cast castBound
  refine ⟨exponent, numerator, numeratorBound, ?_⟩
  have quotientLe :
      (numerator : ℝ) / (2 : ℝ) ^ exponent ≤ coefficient :=
    (div_le_iff₀ powerPositive).2
      (by simpa [mul_comm] using numeratorLeProduct)
  have productLt :
      coefficient * (2 : ℝ) ^ exponent < (numerator : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have differenceLt :
      coefficient - (numerator : ℝ) / (2 : ℝ) ^ exponent <
        (1 / 2 : ℝ) ^ exponent := by
    have differenceEq :
        coefficient - (numerator : ℝ) / (2 : ℝ) ^ exponent =
          (coefficient * (2 : ℝ) ^ exponent - numerator) /
            (2 : ℝ) ^ exponent := by
      field_simp
    rw [differenceEq, one_div, inv_pow]
    have inverseEq : ((2 : ℝ) ^ exponent)⁻¹ =
        1 / (2 : ℝ) ^ exponent := (one_div _).symm
    rw [inverseEq, div_lt_div_iff_of_pos_right powerPositive]
    linarith
  rw [abs_of_nonpos (sub_nonpos.2 quotientLe)]
  simpa only [neg_sub] using differenceLt.trans exponentBound

/-- The set of nonnegative dyadic coefficients represented with a
power-of-two denominator. -/
def unitIntervalValues : Set (Set.Icc (0 : ℝ) 1) :=
  {coefficient | ∃ exponent numerator : ℕ,
    numerator ≤ 2 ^ exponent ∧
      coefficient.1 = (numerator : ℝ) / (2 : ℝ) ^ exponent}

/-- Nonnegative dyadic coefficients are dense in the real unit interval. -/
theorem dense_unitIntervalValues : Dense unitIntervalValues := by
  rw [Metric.dense_iff]
  intro coefficient radius radiusPositive
  obtain ⟨exponent, numerator, bound, close⟩ :=
    exists_natDivPow_close coefficient.2.1 coefficient.2.2 radiusPositive
  have powerPositive : (0 : ℝ) < (2 : ℝ) ^ exponent := by positivity
  have quotientNonnegative :
      0 ≤ (numerator : ℝ) / (2 : ℝ) ^ exponent := by positivity
  have quotientLeOne :
      (numerator : ℝ) / (2 : ℝ) ^ exponent ≤ 1 := by
    rw [div_le_one powerPositive]
    exact_mod_cast bound
  let approximation : Set.Icc (0 : ℝ) 1 :=
    ⟨(numerator : ℝ) / (2 : ℝ) ^ exponent,
      quotientNonnegative, quotientLeOne⟩
  refine ⟨approximation, ?_, exponent, numerator, bound, rfl⟩
  change dist ((approximation : Set.Icc (0 : ℝ) 1) : ℝ)
      coefficient.1 < radius
  rw [Real.dist_eq]
  simpa only [abs_sub_comm, approximation] using close

/-- A signed bounded numerator over a power of two.  Pattern matching on the
integer keeps the proof-relevant magnitude bound computationally explicit. -/
def ofIntDivPow : (numerator : ℤ) → (exponent : ℕ) →
    numerator.natAbs ≤ 2 ^ exponent → UnitDyadic
  | .ofNat numerator, exponent, bound =>
      ofNatDivPow exponent numerator bound
  | .negSucc numerator, exponent, bound =>
      .neg (ofNatDivPow exponent (numerator + 1) bound)

/-- The signed construction realizes exactly the presented integer divided
by the presented power of two. -/
theorem value_ofIntDivPow (numerator : ℤ) (exponent : ℕ)
    (bound : numerator.natAbs ≤ 2 ^ exponent) :
    (ofIntDivPow numerator exponent bound).value =
      (numerator : ℚ) / (2 : ℚ) ^ exponent := by
  cases numerator with
  | ofNat numerator =>
      simp only [ofIntDivPow]
      exact value_ofNatDivPow exponent numerator bound
  | negSucc numerator =>
      simp only [ofIntDivPow, value, value_ofNatDivPow]
      push_cast
      ring

/-- Every numerical dyadic coefficient in the closed unit interval has a
presentation generated by zero, one, negation, and midpoint. -/
theorem exists_value_eq_int_div_pow (numerator : ℤ) (exponent : ℕ)
    (bound : |numerator| ≤ (2 : ℤ) ^ exponent) :
    ∃ coefficient : UnitDyadic,
      coefficient.value = (numerator : ℚ) / (2 : ℚ) ^ exponent := by
  have magnitudeBound : numerator.natAbs ≤ 2 ^ exponent := by
    have integerMagnitudeBound :
        (numerator.natAbs : ℤ) ≤ ((2 ^ exponent : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using bound
    exact_mod_cast integerMagnitudeBound
  exact ⟨ofIntDivPow numerator exponent magnitudeBound,
    value_ofIntDivPow numerator exponent magnitudeBound⟩

/-- Replace a unit-ball term by the genuine term denoting multiplication by
the represented dyadic coefficient. -/
@[simp]
def smulTerm {n : ℕ} (coefficient : UnitDyadic)
    (term : UnitBallTerm n) : UnitBallTerm n :=
  match coefficient with
  | .zero => .zero
  | .one => term
  | .neg coefficient => .neg (coefficient.smulTerm term)
  | .midpoint left right =>
      .midpoint (left.smulTerm term) (right.smulTerm term)

/-- The genuine two-point term for the dyadic segment coefficient
`numerator / 2 ^ exponent`.  This follows the same binary recursion as
`ofNatDivPow`, replacing coefficient zero and one by the right and left
endpoints respectively. -/
def natDivPowSegmentTerm {n : ℕ} : (exponent numerator : ℕ) →
    numerator ≤ 2 ^ exponent → UnitBallTerm n → UnitBallTerm n →
      UnitBallTerm n
  | 0, 0, _, _, right => right
  | 0, _ + 1, _, left, _ => left
  | exponent + 1, numerator, bound, left, right =>
      if lowerHalf : numerator ≤ 2 ^ exponent then
        .midpoint
          (natDivPowSegmentTerm exponent numerator lowerHalf left right)
          right
      else
        .midpoint left
          (natDivPowSegmentTerm exponent (numerator - 2 ^ exponent) (by
            rw [pow_succ] at bound
            omega) left right)

variable {n : ℕ}
variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- The constructed genuine term has exactly the advertised scalar value. -/
theorem smulTerm_eval_val (coefficient : UnitDyadic) (term : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((coefficient.smulTerm term).eval assignment).1 =
      (coefficient.value : ℝ) • (term.eval assignment).1 := by
  induction coefficient with
  | zero => simp
  | one => simp
  | neg coefficient induction =>
      simp only [smulTerm, UnitBallTerm.eval, ClosedUnitBall.neg_val,
        value, induction]
      push_cast
      module
  | midpoint left right leftInduction rightInduction =>
      simp only [smulTerm, UnitBallTerm.eval, ClosedUnitBall.midpoint_val,
        value, leftInduction, rightInduction]
      push_cast
      module

/-- The dyadic segment term has the advertised affine value. -/
theorem natDivPowSegmentTerm_eval_val (exponent numerator : ℕ)
    (bound : numerator ≤ 2 ^ exponent) (left right : UnitBallTerm n)
    (assignment : Fin n → ClosedUnitBall E) :
    ((natDivPowSegmentTerm exponent numerator bound left right).eval
        assignment).1 =
      ((numerator : ℝ) / (2 : ℝ) ^ exponent) •
          (left.eval assignment).1 +
        (1 - (numerator : ℝ) / (2 : ℝ) ^ exponent) •
          (right.eval assignment).1 := by
  induction exponent generalizing numerator with
  | zero =>
      cases numerator with
      | zero => simp [natDivPowSegmentTerm]
      | succ numerator =>
          have : numerator = 0 := by
            norm_num at bound
            omega
          subst numerator
          simp [natDivPowSegmentTerm]
  | succ exponent induction =>
      simp only [natDivPowSegmentTerm]
      split_ifs with lowerHalf
      · rw [UnitBallTerm.eval, ClosedUnitBall.midpoint_val,
          induction numerator lowerHalf]
        rw [pow_succ]
        module
      · have upperHalf : numerator - 2 ^ exponent ≤ 2 ^ exponent := by
          rw [pow_succ] at bound
          omega
        have base_le : 2 ^ exponent ≤ numerator := by omega
        rw [UnitBallTerm.eval, ClosedUnitBall.midpoint_val,
          induction _ upperHalf]
        rw [pow_succ]
        push_cast [base_le]
        have hleft :
            (1 / 2 : ℝ) *
                (1 + ((numerator : ℝ) - (2 : ℝ) ^ exponent) /
                  (2 : ℝ) ^ exponent) =
              (numerator : ℝ) / ((2 : ℝ) ^ exponent * 2) := by
          field_simp
          ring
        have hright :
            (1 / 2 : ℝ) *
                (1 - ((numerator : ℝ) - (2 : ℝ) ^ exponent) /
                  (2 : ℝ) ^ exponent) =
              1 - (numerator : ℝ) / ((2 : ℝ) ^ exponent * 2) := by
          field_simp
          ring
        calc
          _ = ((1 / 2 : ℝ) *
                  (1 + ((numerator : ℝ) - (2 : ℝ) ^ exponent) /
                    (2 : ℝ) ^ exponent)) • (left.eval assignment).1 +
                ((1 / 2 : ℝ) *
                  (1 - ((numerator : ℝ) - (2 : ℝ) ^ exponent) /
                    (2 : ℝ) ^ exponent)) •
                  (right.eval assignment).1 := by module
          _ = _ := by rw [hleft, hright]

end UnitDyadic

/-- An unrestricted signed dyadic coefficient, presented numerically as an
integer divided by a power of two. -/
structure DyadicCoefficient where
  numerator : ℤ
  exponent : ℕ
  deriving DecidableEq

namespace DyadicCoefficient

/-- The rational value of an unrestricted numerical dyadic coefficient. -/
def value (coefficient : DyadicCoefficient) : ℚ :=
  (coefficient.numerator : ℚ) / (2 : ℚ) ^ coefficient.exponent

end DyadicCoefficient

/-- A numerical presentation of a dyadic coefficient in the closed unit
interval.  Unlike `UnitDyadic`, this stores an arbitrary integer numerator
and power-of-two denominator together with the exact boundedness condition. -/
structure NumericalUnitDyadic where
  numerator : ℤ
  exponent : ℕ
  bound : |numerator| ≤ (2 : ℤ) ^ exponent
  deriving DecidableEq

namespace NumericalUnitDyadic

/-- The rational value of a numerical bounded-dyadic presentation. -/
def value (coefficient : NumericalUnitDyadic) : ℚ :=
  (coefficient.numerator : ℚ) / (2 : ℚ) ^ coefficient.exponent

/-- The magnitude bound in the natural-number form consumed by the
recursive coefficient normalizer. -/
theorem natAbs_le_pow (coefficient : NumericalUnitDyadic) :
    coefficient.numerator.natAbs ≤ 2 ^ coefficient.exponent := by
  have integerMagnitudeBound :
      (coefficient.numerator.natAbs : ℤ) ≤
        ((2 ^ coefficient.exponent : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
      coefficient.bound
  exact_mod_cast integerMagnitudeBound

/-- Normalize a numerical presentation into syntax generated by zero, one,
negation, and midpoint. -/
def toUnitDyadic (coefficient : NumericalUnitDyadic) : UnitDyadic :=
  UnitDyadic.ofIntDivPow coefficient.numerator coefficient.exponent
    coefficient.natAbs_le_pow

/-- Normalization preserves the advertised rational value exactly. -/
@[simp]
theorem value_toUnitDyadic (coefficient : NumericalUnitDyadic) :
    coefficient.toUnitDyadic.value = coefficient.value := by
  exact UnitDyadic.value_ofIntDivPow coefficient.numerator
    coefficient.exponent coefficient.natAbs_le_pow

end NumericalUnitDyadic

end

end GurarijBanachLattice
