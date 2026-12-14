import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Signed real powers used to change a Nakano exponent. Positive powers
preserve zero and sign and compose by multiplication of their exponents. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

/-- For a positive exponent this is the odd extension of the real power. -/
def signedExponentPower (t x : ℝ) : ℝ :=
  if x < 0 then -|x| ^ t else |x| ^ t

theorem abs_signedExponentPower (t x : ℝ) :
    |signedExponentPower t x| = |x| ^ t := by
  unfold signedExponentPower
  split_ifs <;> simp only [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) t)]

theorem signedExponentPower_zero {t : ℝ} (ht : 0 < t) :
    signedExponentPower t 0 = 0 := by
  simp [signedExponentPower, Real.zero_rpow ht.ne']

theorem signedExponentPower_one (x : ℝ) : signedExponentPower 1 x = x := by
  unfold signedExponentPower
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx]
  · simp [hx, abs_of_nonneg (le_of_not_gt hx)]

theorem signedExponentPower_abs (t x : ℝ) :
    signedExponentPower t |x| = |signedExponentPower t x| := by
  rw [abs_signedExponentPower]
  simp [signedExponentPower, not_lt_of_ge (abs_nonneg x)]

/-- Applying successive positive powers multiplies the exponents. -/
theorem signedExponentPower_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    signedExponentPower t (signedExponentPower s x) = signedExponentPower (s * t) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hp : 0 < |x| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) s
    simp only [signedExponentPower, hx, if_true, neg_lt_zero.mpr hp, abs_neg,
      abs_of_pos hp]
    rw [← Real.rpow_mul (abs_nonneg x)]
  · simp only [signedExponentPower_zero hs, signedExponentPower_zero ht,
      signedExponentPower_zero (mul_pos hs ht)]
  · have hp : 0 < |x| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') s
    simp only [signedExponentPower, not_lt_of_ge hx.le, if_false, not_lt_of_ge hp.le,
      abs_of_pos hp]
    rw [← Real.rpow_mul (abs_nonneg x)]

/-- Positive signed powers preserve the real order. -/
theorem signedExponentPower_monotone {t : ℝ} (ht : 0 < t) :
    Monotone (signedExponentPower t) := by
  intro x y hxy
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · simp only [signedExponentPower, hx, hy, if_true]
      apply neg_le_neg
      exact Real.rpow_le_rpow (abs_nonneg y)
        (by rw [abs_of_neg hy, abs_of_neg hx]; exact neg_le_neg hxy) ht.le
    · simp only [signedExponentPower, hx, hy, if_true, if_false]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg x) t)).trans
        (Real.rpow_nonneg (abs_nonneg y) t)
  · have hy : ¬ y < 0 := not_lt_of_ge ((le_of_not_gt hx).trans hxy)
    simp only [signedExponentPower, hx, hy, if_false]
    exact Real.rpow_le_rpow (abs_nonneg x)
      (by rw [abs_of_nonneg (le_of_not_gt hx), abs_of_nonneg (le_of_not_gt hy)]; exact hxy) ht.le

/-- Positive scalar multiplication has the expected power homogeneity. -/
theorem signedExponentPower_mul_nonneg {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (x : ℝ) :
    signedExponentPower t (c * x) = c ^ t * signedExponentPower t x := by
  by_cases hc0 : c = 0
  · subst c
    simp only [zero_mul, signedExponentPower_zero ht, Real.zero_rpow ht.ne']
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    by_cases hx : x < 0
    · have hcx : c * x < 0 := mul_neg_of_pos_of_neg hcpos hx
      simp only [signedExponentPower, hcx, hx, if_true, abs_mul, abs_of_nonneg hc,
        Real.mul_rpow hc (abs_nonneg x), mul_neg]
    · have hcx : ¬ c * x < 0 := not_lt_of_ge (mul_nonneg hc (le_of_not_gt hx))
      simp only [signedExponentPower, hcx, hx, if_false, abs_mul, abs_of_nonneg hc,
        Real.mul_rpow hc (abs_nonneg x)]

/-- The signed power of measurable functions is measurable even when the
positive exponent varies with the point. -/
theorem measurable_signedExponentPower {Ω : Type*} [MeasurableSpace Ω]
    {t f : Ω → ℝ} (ht : Measurable t) (hf : Measurable f) :
    Measurable (fun ω => signedExponentPower (t ω) (f ω)) := by
  have habs : Measurable (fun ω => |f ω|) := continuous_abs.measurable.comp hf
  have hp := habs.pow ht
  exact Measurable.ite (measurableSet_lt hf measurable_const) hp.neg hp

/-- Positive and negative parts remove the discontinuous sign factor. -/
theorem signedExponentPower_eq_pos_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    signedExponentPower t x = (max x 0) ^ t - (max (-x) 0) ^ t := by
  by_cases hx : 0 ≤ x
  · simp [signedExponentPower, not_lt_of_ge hx, abs_of_nonneg hx,
      max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), Real.zero_rpow ht.ne']
  · have hxn : x < 0 := lt_of_not_ge hx
    simp [signedExponentPower, hxn, abs_of_neg hxn, max_eq_right hxn.le,
      max_eq_left (neg_nonneg.mpr hxn.le), Real.zero_rpow ht.ne']

/-- Signed powers are jointly continuous at every positive exponent,
including when their scalar input is zero. -/
theorem continuousOn_signedExponentPower :
    ContinuousOn (fun z : ℝ × ℝ => signedExponentPower z.1 z.2) {z | 0 < z.1} := by
  have hp : ContinuousOn (fun z : ℝ × ℝ => (max z.2 0) ^ z.1) {z | 0 < z.1} :=
    (continuous_snd.max continuous_const).continuousOn.rpow continuous_fst.continuousOn
      (fun z hz => Or.inr hz)
  have hn : ContinuousOn (fun z : ℝ × ℝ => (max (-z.2) 0) ^ z.1) {z | 0 < z.1} :=
    (continuous_snd.neg.max continuous_const).continuousOn.rpow continuous_fst.continuousOn
      (fun z hz => Or.inr hz)
  exact (hp.sub hn).congr (fun z hz => signedExponentPower_eq_pos_sub hz z.2)

end
end NakanoLattices
