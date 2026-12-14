import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite bound for separated triangles of bounded Hilbert pairings. -/

namespace NakanoLattices

open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def splitSize : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * splitSize k + 1

private theorem norm_midpoint_sq (x y : H) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖x - y‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_add_sq_real, norm_sub_sq_real]
  ring

private theorem exists_pairing_average (R : ℝ) (hR : 0 < R) (l u : ℝ) (hgap : l < u)
    (k : ℕ) (a b : Fin (splitSize k) → H)
    (ha : ∀ i, ‖a i‖ ≤ R) (hb : ∀ i, ‖b i‖ ≤ R)
    (hlow : ∀ i j, i ≤ j → ⟪a i, b j⟫_ℝ ≤ l)
    (hhigh : ∀ i j, j < i → u ≤ ⟪a i, b j⟫_ℝ) :
    ∃ v : H, ‖v‖ ^ 2 + (k : ℝ) * ((u - l) / R) ^ 2 / 4 ≤ R ^ 2 ∧
      (∀ w s, (∀ i, ⟪a i, w⟫_ℝ ≤ s) → ⟪v, w⟫_ℝ ≤ s) ∧
      (∀ w s, (∀ i, s ≤ ⟪a i, w⟫_ℝ) → s ≤ ⟪v, w⟫_ℝ) := by
  induction k with
  | zero =>
    refine ⟨a ⟨0, by decide⟩, ?_, fun w s h => h _, fun w s h => h _⟩
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    gcongr
    exact ha _
  | succ k ih =>
    let left (i : Fin (splitSize k)) : Fin (splitSize (k + 1)) :=
      ⟨i, by simp only [splitSize]; omega⟩
    let mid : Fin (splitSize (k + 1)) := ⟨splitSize k, by simp only [splitSize]; omega⟩
    let right (i : Fin (splitSize k)) : Fin (splitSize (k + 1)) :=
      ⟨splitSize k + 1 + i, by simp only [splitSize]; omega⟩
    obtain ⟨x, hx, hxUpper, hxLower⟩ := ih (a ∘ left) (b ∘ left)
      (fun i => ha _) (fun i => hb _) (fun i j hij => hlow _ _ hij) (fun i j hij => hhigh _ _ hij)
    obtain ⟨y, hy, hyUpper, hyLower⟩ := ih (a ∘ right) (b ∘ right)
      (fun i => ha _) (fun i => hb _)
      (fun i j hij => hlow _ _ (Nat.add_le_add_left hij _))
      (fun i j hij => hhigh _ _ (Nat.add_lt_add_left hij _))
    have hxmid : ⟪x, b mid⟫_ℝ ≤ l := hxUpper _ _ fun i => hlow _ _ i.isLt.le
    have hymid : u ≤ ⟪y, b mid⟫_ℝ := hyLower _ _ fun i => hhigh _ _ (by change splitSize k < splitSize k + 1 + i.val; omega)
    have hpair : u - l ≤ ⟪y - x, b mid⟫_ℝ := by rw [inner_sub_left]; linarith
    have hnorm : (u - l) / R ≤ ‖y - x‖ := by
      apply (div_le_iff₀ hR).2
      exact hpair.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
    have hsquare : ((u - l) / R) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hgap.le) hR.le) hnorm 2
    refine ⟨(2 : ℝ)⁻¹ • (x + y), ?_, ?_, ?_⟩
    · rw [norm_midpoint_sq, Nat.cast_succ]
      linarith
    · intro w s hs
      rw [real_inner_smul_left, inner_add_left]
      linarith [hxUpper w s (fun i => hs _), hyUpper w s (fun i => hs _)]
    · intro w s hs
      rw [real_inner_smul_left, inner_add_left]
      linarith [hxLower w s (fun i => hs _), hyLower w s (fun i => hs _)]

/-- A separated finite order pattern of bounded real inner products has bounded size.
The bound is independent of the Hilbert space. -/
theorem exists_size_no_bounded_pairing_pattern (R l u : ℝ) (hR : 0 < R) (hgap : l < u) :
    ∃ n : ℕ, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ¬ ∃ a b : Fin n → H,
      (∀ i, ‖a i‖ ≤ R) ∧ (∀ j, ‖b j‖ ≤ R) ∧
      (∀ i j, i ≤ j → ⟪a i, b j⟫_ℝ ≤ l) ∧ (∀ i j, j < i → u ≤ ⟪a i, b j⟫_ℝ) := by
  let d := ((u - l) / R) ^ 2 / 4
  have hd : 0 < d := div_pos (pow_pos (div_pos (sub_pos.mpr hgap) hR) _) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (R ^ 2 / d)
  refine ⟨splitSize k, ?_⟩
  rintro H _ _ ⟨a, b, ha, hb, hlo, hhi⟩
  obtain ⟨v, hv, _, _⟩ := exists_pairing_average R hR l u hgap k a b ha hb hlo hhi
  have hlarge := (div_lt_iff₀ hd).mp hk
  dsimp [d] at hlarge
  nlinarith [sq_nonneg ‖v‖]

end
end NakanoLattices
