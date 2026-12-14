import ConditionalKernelsNondividing.TermRealizers

/-!
Rational-valued realizers for the actual many-ball lattice language.
Casting to the reals commutes with every function symbol and typed term.
This makes the coefficients of componentwise term evaluations explicit.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

/-- Evaluate a many-ball lattice function symbol on rational values,
forgetting its ball bounds. -/
def rationalFunction {k : ℕ} {domain : Fin k → BallRadius} {r : BallRadius}
    (symbol : BanachLatticeFunction domain r) : (Fin k → ℚ) → ℚ := by
  cases symbol with
  | zero => exact fun _ => 0
  | inclusion => exact fun v => v 0
  | smul q => exact fun v => q * v 0
  | add => exact fun v => v 0 + v 1
  | inf => exact fun v => v 0 ⊓ v 1
  | sup => exact fun v => v 0 ⊔ v 1
  | abs => exact fun v => |v 0|

/-- Rational evaluation agrees exactly with the existing real function
realizer, including infimum, supremum and absolute value. -/
theorem rationalFunction_cast {k : ℕ} {domain : Fin k → BallRadius} {r : BallRadius}
    (symbol : BanachLatticeFunction domain r) (v : Fin k → ℚ) :
    (rationalFunction symbol v : ℝ) = realFunction symbol (fun i => (v i : ℝ)) := by
  cases symbol <;> simp [rationalFunction, realFunction, Rat.cast_min, Rat.cast_max]

variable {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n} {r : BallRadius}

/-- Evaluate a typed Nakano lattice term on rational coordinate values. -/
def rationalTermRealizer : {r : BallRadius} →
    Term (nakanoSignature parameters) Γ r → (Fin n → ℚ) → ℚ
  | _, .variable (.ofIndex i) => fun v => v i
  | _, .func symbol args => fun v =>
      rationalFunction symbol (fun i => rationalTermRealizer (args i) v)

/-- Every typed term preserves rational values under its actual real
realizer. The original term and its original many-ball syntax are used. -/
theorem rationalTermRealizer_cast (t : Term (nakanoSignature parameters) Γ r)
    (v : Fin n → ℚ) :
    (rationalTermRealizer t v : ℝ) = termRealizer t (fun i => (v i : ℝ)) := by
  refine Term.rec (motive := fun _ t => (rationalTermRealizer t v : ℝ) =
    termRealizer t (fun i => (v i : ℝ))) ?_ ?_ t
  · intro _ var
    cases var
    rfl
  · intro _ _ _ symbol args ih
    change (rationalFunction symbol (fun i => rationalTermRealizer (args i) v) : ℝ) =
      realFunction symbol (fun i => termRealizer (args i) (fun j => (v j : ℝ)))
    rw [rationalFunction_cast]
    simp_rw [ih]

/-- On two disjoint nonnegative scalar rays, a term is the rational
combination whose coefficients are its evaluations on the two rational
coordinate arrays. -/
theorem termRealizer_disjoint_nonneg_rays
    (t : Term (nakanoSignature parameters) Γ r) (v w : Fin n → ℚ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a = 0 ∨ b = 0) :
    termRealizer t (fun i => (v i : ℝ) * a + (w i : ℝ) * b) =
      (rationalTermRealizer t v : ℝ) * a + (rationalTermRealizer t w : ℝ) * b := by
  rcases hab with rfl | rfl
  · have h := termRealizer_smul t (fun i => (w i : ℝ)) hb
    change termRealizer t (fun i => b * (w i : ℝ)) =
      b * termRealizer t (fun i => (w i : ℝ)) at h
    simpa only [mul_zero, zero_mul, zero_add, rationalTermRealizer_cast, mul_comm] using h
  · have h := termRealizer_smul t (fun i => (v i : ℝ)) ha
    change termRealizer t (fun i => a * (v i : ℝ)) =
      a * termRealizer t (fun i => (v i : ℝ)) at h
    simpa only [mul_zero, zero_mul, add_zero, rationalTermRealizer_cast, mul_comm] using h

end ConditionalKernelsNondividing
