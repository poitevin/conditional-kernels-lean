import NakanoLattices.MeasureAlgebras.BooleanSimpleApproximation
import Mathlib.Topology.Order.MonotoneConvergence

/-! The signed dyadic ratio approximants used in the one-vector extension. -/

namespace NakanoLattices

open Filter Set
open scoped Topology

noncomputable section

/-- Round the absolute value down on the dyadic grid, cap at the mesh
index, and retain the sign. -/
def signedDyadicRatio (n : ℕ) (t : ℝ) : ℝ :=
  dyadicLowerApprox n t - dyadicLowerApprox n (-t)

theorem measurable_signedDyadicRatio (n : ℕ) : Measurable (signedDyadicRatio n) :=
  (measurable_dyadicLowerApprox n).sub ((measurable_dyadicLowerApprox n).comp measurable_neg)

private theorem dyadicLowerApprox_formula (n : ℕ) (t : ℝ) :
    dyadicLowerApprox n t = min (n : ℝ) ((⌊(2 : ℝ) ^ n * max 0 t⌋₊ : ℝ) / (2 : ℝ) ^ n) := rfl

private theorem dyadicLowerApprox_zero_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    dyadicLowerApprox n t = 0 := by
  simp [dyadicLowerApprox_formula, max_eq_left ht]

private theorem dyadicLowerApprox_nonneg (n : ℕ) (t : ℝ) : 0 ≤ dyadicLowerApprox n t := by
  rw [dyadicLowerApprox_formula]
  positivity

theorem signedDyadicRatio_eq_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    signedDyadicRatio n t = (⌊(2 : ℝ) ^ n * min t (n : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ n := by
  rw [signedDyadicRatio, dyadicLowerApprox_zero_of_nonpos n (neg_nonpos.mpr ht), sub_zero]
  rw [dyadicLowerApprox_formula, max_eq_right ht]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  by_cases h : t ≤ (n : ℝ)
  · rw [min_eq_left h, min_eq_right]
    exact (div_le_iff₀ hp).mpr ((Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left h hp.le) |>.trans_eq (mul_comm _ _))
  · have hn : (n : ℝ) ≤ t := (lt_of_not_ge h).le
    rw [min_eq_right hn]
    have hc : ⌊(2 : ℝ) ^ n * (n : ℝ)⌋₊ = 2 ^ n * n := by
      exact_mod_cast Nat.floor_natCast (2 ^ n * n)
    rw [hc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ hp.ne']
    apply min_eq_left
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have hk : 2 ^ n * n ≤ ⌊(2 : ℝ) ^ n * t⌋₊ :=
      Nat.le_floor (by exact_mod_cast mul_le_mul_of_nonneg_left hn hp.le)
    exact_mod_cast hk

@[simp] theorem signedDyadicRatio_neg (n : ℕ) (t : ℝ) :
    signedDyadicRatio n (-t) = -signedDyadicRatio n t := by rw [signedDyadicRatio, neg_neg, signedDyadicRatio, neg_sub]

theorem abs_signedDyadicRatio_le (n : ℕ) (t : ℝ) : |signedDyadicRatio n t| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [signedDyadicRatio, dyadicLowerApprox_zero_of_nonpos n (neg_nonpos.mpr h), sub_zero,
      abs_of_nonneg (dyadicLowerApprox_nonneg n t), abs_of_nonneg h]
    simpa [max_eq_right h] using (dyadicLowerApprox_isLUB t).1 (mem_range_self n)
  · rw [← abs_neg t, ← abs_neg (signedDyadicRatio n t), ← signedDyadicRatio_neg]
    have hn := neg_nonneg.mpr h
    rw [signedDyadicRatio, dyadicLowerApprox_zero_of_nonpos n (neg_nonpos.mpr hn), sub_zero,
      abs_of_nonneg (dyadicLowerApprox_nonneg n (-t)), abs_of_nonneg hn]
    simpa [max_eq_right hn] using (dyadicLowerApprox_isLUB (-t)).1 (mem_range_self n)

theorem abs_sub_signedDyadicRatio_le (n : ℕ) (t : ℝ) : |t - signedDyadicRatio n t| ≤ |t| := by
  have hpos (s : ℝ) (hs : 0 ≤ s) : |s - signedDyadicRatio n s| ≤ |s| := by
    have hq : 0 ≤ signedDyadicRatio n s := by
      rw [signedDyadicRatio, dyadicLowerApprox_zero_of_nonpos n (neg_nonpos.mpr hs), sub_zero]
      exact dyadicLowerApprox_nonneg _ _
    have hle : signedDyadicRatio n s ≤ s := by
      simpa [abs_of_nonneg hq, abs_of_nonneg hs] using abs_signedDyadicRatio_le n s
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hs]
    exact sub_le_self _ hq
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · simpa only [signedDyadicRatio_neg, neg_sub_neg, abs_sub_comm, abs_neg] using hpos (-t) (neg_nonneg.mpr ht)

theorem tendsto_signedDyadicRatio (t : ℝ) : Tendsto (fun n => signedDyadicRatio n t) atTop (𝓝 t) := by
  have h (s : ℝ) := tendsto_atTop_isLUB (dyadicLowerApprox_monotone s) (dyadicLowerApprox_isLUB s)
  have heq : max 0 t - max 0 (-t) = t := by
    rcases le_total 0 t with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), zero_sub, neg_neg]
  simpa only [signedDyadicRatio, heq] using (h t).sub (h (-t))

theorem finite_range_signedDyadicRatio (n : ℕ) : (range (signedDyadicRatio n)).Finite := by
  let g (x : Fin (2 ^ n * n + 1)) : ℝ := (x.1 : ℝ) / (2 : ℝ) ^ n
  have hpositive (t : ℝ) (ht : 0 ≤ t) : signedDyadicRatio n t ∈ range g := by
    let k := ⌊(2 : ℝ) ^ n * min t (n : ℝ)⌋₊
    have hle : k ≤ 2 ^ n * n := by
      have hf : (k : ℝ) ≤ (2 : ℝ) ^ n * min t (n : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast hf.trans (mul_le_mul_of_nonneg_left (min_le_right t (n : ℝ)) (by positivity))
    exact ⟨⟨k, Nat.lt_succ_of_le hle⟩, (signedDyadicRatio_eq_of_nonneg n ht).symm⟩
  refine ((finite_range g).union (finite_range (fun i => -g i))).subset ?_
  rintro _ ⟨t, rfl⟩
  rcases le_total 0 t with ht | ht
  · exact Or.inl (hpositive t ht)
  · obtain ⟨i, hi⟩ := hpositive (-t) (neg_nonneg.mpr ht)
    exact Or.inr ⟨i, by simpa only [signedDyadicRatio_neg, neg_neg] using congrArg Neg.neg hi⟩

end

end NakanoLattices
