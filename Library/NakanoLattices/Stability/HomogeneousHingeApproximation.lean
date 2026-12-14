import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Piecewise linear approximation of a homogeneous two-variable function by
finite sums of hinges of the form `min (a * s) (b * t)`. -/

namespace NakanoLattices

open Set

noncomputable section

private def hat (x : ℝ) (i : ℕ) : ℝ :=
  max 0 (x - (i : ℝ) + 1) - 2 * max 0 (x - i) + max 0 (x - i - 1)

private theorem hat_eq (x : ℝ) (i : ℕ) : hat x i = max 0 (1 - |x - i|) := by
  dsimp [hat]
  by_cases h : 0 ≤ x - (i : ℝ)
  · rw [abs_of_nonneg h, max_eq_right h, max_eq_right (by linarith : 0 ≤ x - (i : ℝ) + 1)]
    by_cases hs : 1 ≤ x - (i : ℝ)
    · rw [max_eq_right (by linarith : 0 ≤ x - (i : ℝ) - 1), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith : x - (i : ℝ) - 1 ≤ 0), max_eq_right (by linarith)]
      ring
  · have h' : x - (i : ℝ) ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h', max_eq_left h', max_eq_left (by linarith : x - (i : ℝ) - 1 ≤ 0)]
    have he : 1 - -(x - (i : ℝ)) = x - (i : ℝ) + 1 := by ring
    rw [he]
    ring

private theorem sum_range_sub_adjacent (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (f i - f (i + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_hats_eq_one (N : ℕ) (x : ℝ) (h : x ∈ Icc 0 (N : ℝ)) :
    ∑ i ∈ Finset.range (N + 1), hat x i = 1 := by
  let f (i : ℕ) := max 0 (x - (i : ℝ) + 1) - max 0 (x - i)
  have he (i : ℕ) : hat x i = f i - f (i + 1) := by
    unfold hat f
    push_cast
    rw [show x - ((i : ℝ) + 1) + 1 = x - i by ring,
      show x - ((i : ℝ) + 1) = x - i - 1 by ring]
    ring
  simp only [he, sum_range_sub_adjacent]
  simp only [f, Nat.cast_zero, Nat.cast_add, Nat.cast_one, sub_zero]
  rw [max_eq_right h.1, max_eq_right (by linarith [h.1] : 0 ≤ x + 1),
    max_eq_left (by linarith [h.2] : x - ((N : ℝ) + 1) + 1 ≤ 0),
    max_eq_left (by linarith [h.2] : x - ((N : ℝ) + 1) ≤ 0)]
  ring

/-- A mesh that works for the modulus of continuity gives a uniform linear
interpolant. Including the endpoints makes the weights sum to one. -/
theorem abs_sub_hat_sum_le (g : ℝ → ℝ) {ε δ : ℝ} {N : ℕ}
    (hN : 0 < N) (hmesh : 1 / (N : ℝ) ≤ δ)
    (hclose : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| < δ → |g x - g y| ≤ ε) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |g x - ∑ i ∈ Finset.range (N + 1), g (i / (N : ℝ)) * hat ((N : ℝ) * x) i| ≤ ε := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := sum_hats_eq_one N ((N : ℝ) * x)
    ⟨mul_nonneg hn.le hx.1, (mul_le_mul_of_nonneg_left hx.2 hn.le).trans_eq (mul_one _)⟩
  let w i := hat ((N : ℝ) * x) i
  change (∑ i ∈ Finset.range (N + 1), w i) = 1 at hsum
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; rw [hat_eq]; exact le_max_left _ _
  have hterm (i : ℕ) (hi : i ∈ Finset.range (N + 1)) :
      |(g x - g (i / (N : ℝ))) * w i| ≤ ε * w i := by
    by_cases hz : w i = 0
    · simp [hz]
    rw [abs_mul, abs_of_nonneg (hw i)]
    apply mul_le_mul_of_nonneg_right _ (hw i)
    have hiN : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hy : (i / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).mpr hiN⟩
    apply hclose x hx _ hy
    have hpos := lt_of_le_of_ne (hw i) (Ne.symm hz)
    dsimp [w] at hpos
    rw [hat_eq, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos] at hpos
    calc
      _ = |(N : ℝ) * x - i| / N := by
        rw [show x - i / (N : ℝ) = ((N : ℝ) * x - i) / N from by field_simp,
          abs_div, abs_of_pos hn]
      _ < 1 / (N : ℝ) := div_lt_div_of_pos_right hpos hn
      _ ≤ δ := hmesh
  change |g x - ∑ i ∈ Finset.range (N + 1), g (i / (N : ℝ)) * w i| ≤ ε
  conv_lhs => rw [← mul_one (g x), ← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, hsum, mul_one]))

private theorem mul_hat_eq_min {a b : ℝ} (hab : 0 < a + b) (N i : ℕ) :
    (a + b) * hat ((N : ℝ) * (a / (a + b))) i =
      -(min (((N : ℝ) - i + 1) * a) (((i : ℝ) - 1) * b)) +
      2 * min (((N : ℝ) - i) * a) ((i : ℝ) * b) -
      min (((N : ℝ) - i - 1) * a) (((i : ℝ) + 1) * b) := by
  have hmul (j : ℝ) :
      (a + b) * max 0 ((N : ℝ) * (a / (a + b)) - j) =
        ((N : ℝ) - j) * a - min (((N : ℝ) - j) * a) (j * b) := by
    rw [mul_max_of_nonneg _ _ hab.le, mul_zero]
    have he : (a + b) * ((N : ℝ) * (a / (a + b)) - j) = ((N : ℝ) - j) * a - j * b := by
      field_simp
      ring
    rw [he]
    by_cases h : ((N : ℝ) - j) * a ≤ j * b
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · have h' := le_of_not_ge h
      rw [max_eq_right (sub_nonneg.mpr h'), min_eq_right h']
  unfold hat
  rw [show (N : ℝ) * (a / (a + b)) - i + 1 = (N : ℝ) * (a / (a + b)) - ((i : ℝ) - 1) by ring,
    show (N : ℝ) * (a / (a + b)) - i - 1 = (N : ℝ) * (a / (a + b)) - ((i : ℝ) + 1) by ring,
    mul_add, mul_sub, mul_left_comm (a + b) 2, hmul, hmul, hmul]
  ring_nf

def hingeSlopeOffset (k : Fin 3) : ℝ := ![-1, 0, 1] k

def hingeCoefficient (k : Fin 3) : ℝ := ![-1, 2, -1] k

/-- A common mesh for a family with a common modulus of continuity gives
one list of nonnegative slopes for its homogeneous interpolants. -/
theorem abs_sub_hinge_sum_le (g : ℝ → ℝ) {ε δ : ℝ} {N : ℕ}
    (hN : 0 < N) (hmesh : 1 / (N : ℝ) ≤ δ) (h₀ : g 0 = 0) (h₁ : g 1 = 0)
    (hclose : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| < δ → |g x - g y| ≤ ε)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    |(a + b) * g (a / (a + b)) - ∑ i ∈ Finset.Ioo 0 N, ∑ k : Fin 3,
      (hingeCoefficient k * g (i / (N : ℝ))) *
        min (((N : ℝ) - ((i : ℝ) + hingeSlopeOffset k)) * a)
          (((i : ℝ) + hingeSlopeOffset k) * b)| ≤ ε * (a + b) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hab.le, (div_le_one hab).2 (le_add_of_nonneg_right hb)⟩
  have happ := abs_sub_hat_sum_le g hN hmesh hclose hx
  have hscaled : |(g (a / (a + b)) -
      ∑ i ∈ Finset.range (N + 1), g (i / (N : ℝ)) * hat ((N : ℝ) * (a / (a + b))) i) * (a + b)| ≤
      ε * (a + b) := by
    rw [abs_mul, abs_of_pos hab]
    exact mul_le_mul_of_nonneg_right happ hab.le
  rw [sub_mul, Finset.sum_mul] at hscaled
  have he : (∑ i ∈ Finset.range (N + 1),
      g (i / (N : ℝ)) * hat ((N : ℝ) * (a / (a + b))) i * (a + b)) =
      ∑ i ∈ Finset.Ioo 0 N, g (i / (N : ℝ)) * ((a + b) * hat ((N : ℝ) * (a / (a + b))) i) := by
    rw [Finset.sum_subset (show Finset.Ioo 0 N ⊆ Finset.range (N + 1) from fun i hi =>
      Finset.mem_range.mpr ((Finset.mem_Ioo.mp hi).2.trans_le (Nat.le_succ _)))]
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · intro i hi hi'
      have hend : i = 0 ∨ i = N := by
        have := Finset.mem_range.mp hi
        simp only [Finset.mem_Ioo] at hi'
        omega
      rcases hend with rfl | rfl
      · simp [h₀]
      · simp [hn.ne', h₁]
  rw [he] at hscaled
  simp_rw [mul_hat_eq_min hab N] at hscaled
  rw [mul_comm (a + b) (g (a / (a + b)))]
  refine le_trans ?_ hscaled
  apply le_of_eq
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  simp only [hingeSlopeOffset, hingeCoefficient, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring_nf

theorem hinge_slopes_nonneg {N i : ℕ} (hi : i ∈ Finset.Ioo 0 N) (k : Fin 3) :
    0 ≤ (i : ℝ) + hingeSlopeOffset k ∧ 0 ≤ (N : ℝ) - ((i : ℝ) + hingeSlopeOffset k) := by
  have hlow : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ioo.mp hi).1
  have hupp : (i : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_Ioo.mp hi).2
  have hlow' : 1 ≤ i := (Finset.mem_Ioo.mp hi).1
  have hupp' : i ≤ N := (Finset.mem_Ioo.mp hi).2.le
  fin_cases k <;> constructor <;> norm_num [hingeSlopeOffset] <;> first | assumption | linarith

end
end NakanoLattices
