import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic

/-! The signed dyadic cells for ratios bounded by one. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The middle cell, followed by a sign and a nonzero coefficient index. -/
abbrev SignedDyadicCellIndex (j : ℕ) := Option (Bool × Fin ((2 : ℕ) ^ j))

/-- The rational endpoint at the start of a positive dyadic cell. -/
def dyadicEndpoint (j k : ℕ) : ℚ := ((k : ℚ) + 1) / (2 : ℚ) ^ j

/-- The manuscript's middle, right-closed negative, and left-closed positive cells. -/
def signedDyadicCell (j : ℕ) : SignedDyadicCellIndex j → Set ℝ
  | none => Ioo (-(1 / (2 : ℝ) ^ j)) (1 / (2 : ℝ) ^ j)
  | some (false, k) => Ioc (-(dyadicEndpoint j (k.1 + 1) : ℝ)) (-(dyadicEndpoint j k.1 : ℝ))
  | some (true, k) => Ico (dyadicEndpoint j k.1 : ℝ) (dyadicEndpoint j (k.1 + 1) : ℝ)

def signedDyadicCellCoefficient (j : ℕ) : SignedDyadicCellIndex j → ℝ
  | none => 0
  | some (false, k) => -(dyadicEndpoint j k.1 : ℝ)
  | some (true, k) => (dyadicEndpoint j k.1 : ℝ)

@[simp] theorem dyadicEndpoint_cast (j k : ℕ) :
    (dyadicEndpoint j k : ℝ) = ((k : ℝ) + 1) / (2 : ℝ) ^ j := by
  simp [dyadicEndpoint]

theorem measurableSet_signedDyadicCell (j : ℕ) (i : SignedDyadicCellIndex j) :
    MeasurableSet (signedDyadicCell j i) := by
  cases i with
  | none => exact measurableSet_Ioo
  | some i =>
    rcases i with ⟨s, k⟩
    cases s
    · exact measurableSet_Ioc
    · exact measurableSet_Ico

private theorem mem_positive_cell {j : ℕ} (k : Fin ((2 : ℕ) ^ j)) (t : ℝ) :
    t ∈ signedDyadicCell j (some (true, k)) ↔
      (k.1 : ℝ) + 1 ≤ t * 2 ^ j ∧ t * 2 ^ j < (k.1 : ℝ) + 2 := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  simp only [signedDyadicCell, Set.mem_Ico, dyadicEndpoint_cast, div_le_iff₀ hp, lt_div_iff₀ hp,
    Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

private theorem mem_negative_cell {j : ℕ} (k : Fin ((2 : ℕ) ^ j)) (t : ℝ) :
    t ∈ signedDyadicCell j (some (false, k)) ↔
      -t ∈ signedDyadicCell j (some (true, k)) := by
  simp only [signedDyadicCell, Set.mem_Ioc, Set.mem_Ico, neg_lt, le_neg]
  exact and_comm

private theorem mem_middle_cell (j : ℕ) (t : ℝ) :
    t ∈ signedDyadicCell j none ↔ -(1 : ℝ) < t * 2 ^ j ∧ t * 2 ^ j < 1 := by
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  simp only [signedDyadicCell, mem_Ioo, ← neg_div, div_lt_iff₀ hp, lt_div_iff₀ hp]

/-- Each ratio in the Boolean-full coordinate domain lies in one of the cells. -/
theorem exists_mem_signedDyadicCell (j : ℕ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    ∃ i, t ∈ signedDyadicCell j i := by
  let N : ℝ := 2 ^ j
  have hN : 0 < N := by dsimp [N]; positivity
  have hpositive (x : ℝ) (hx₁ : 1 ≤ x * N) (hx₂ : x ≤ 1) :
      ∃ k, x ∈ signedDyadicCell j (some (true, k)) := by
    let n := ⌊x * N⌋₊
    have hnp : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hx₁)
    have hnx : (n : ℝ) ≤ x * N := Nat.floor_le (zero_le_one.trans hx₁)
    have hnN : n ≤ (2 : ℕ) ^ j := by
      have hle : (n : ℝ) ≤ (2 : ℝ) ^ j :=
        hnx.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hx₂ hN.le)
      exact_mod_cast hle
    let k : Fin ((2 : ℕ) ^ j) := ⟨n - 1, by omega⟩
    have hk : (k.1 : ℝ) + 1 = n := by
      dsimp [k]
      rw [Nat.cast_sub hnp, Nat.cast_one, sub_add_cancel]
    refine ⟨k, (mem_positive_cell k x).mpr ⟨hk ▸ hnx, ?_⟩⟩
    have hlt := Nat.lt_floor_add_one (x * N)
    linarith only [hlt, hk]
  by_cases hp : 1 ≤ t * N
  · obtain ⟨k, hk⟩ := hpositive t hp ht.2
    exact ⟨some (true, k), hk⟩
  · by_cases hn : 1 ≤ -t * N
    · obtain ⟨k, hk⟩ := hpositive (-t) hn (by linarith [ht.1])
      exact ⟨some (false, k), (mem_negative_cell k t).mpr hk⟩
    · exact ⟨none, (mem_middle_cell j t).mpr ⟨by linarith only [neg_mul t N, lt_of_not_ge hn], lt_of_not_ge hp⟩⟩

/-- Cells are disjoint before taking their Boolean values. -/
theorem signedDyadicCell_pairwise (j : ℕ) :
    Pairwise fun i k => Disjoint (signedDyadicCell j i) (signedDyadicCell j k) := by
  have hpos (i k : Fin ((2 : ℕ) ^ j)) (hne : i ≠ k) (t : ℝ)
      (hi : t ∈ signedDyadicCell j (some (true, i)))
      (hk : t ∈ signedDyadicCell j (some (true, k))) : False := by
    have hi := (mem_positive_cell i t).mp hi
    have hk := (mem_positive_cell k t).mp hk
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (i.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast (show i.1 + 1 ≤ k.1 from h)
      linarith only [hi.2, hk.1, h']
    · have h' : (k.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast (show k.1 + 1 ≤ i.1 from h)
      linarith only [hk.2, hi.1, h']
  intro i k hik
  apply Set.disjoint_left.mpr
  intro t hi hk
  rcases i with _ | ⟨s, i⟩ <;> rcases k with _ | ⟨u, k⟩
  · exact hik rfl
  · have hi := (mem_middle_cell j t).mp hi
    cases u
    · have hk := (mem_positive_cell k (-t)).mp ((mem_negative_cell k t).mp hk)
      have hkn : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
      linarith only [hi.1, hk.1, hkn, neg_mul t ((2 : ℝ) ^ j)]
    · have hk := (mem_positive_cell k t).mp hk
      have hkn : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
      linarith only [hi.2, hk.1, hkn]
  · have hk := (mem_middle_cell j t).mp hk
    cases s
    · have hi := (mem_positive_cell i (-t)).mp ((mem_negative_cell i t).mp hi)
      have hin : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      linarith only [hk.1, hi.1, hin, neg_mul t ((2 : ℝ) ^ j)]
    · have hi := (mem_positive_cell i t).mp hi
      have hin : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      linarith only [hk.2, hi.1, hin]
  · cases s <;> cases u
    · exact hpos i k (fun h => hik (by rw [h])) (-t)
        ((mem_negative_cell i t).mp hi) ((mem_negative_cell k t).mp hk)
    · have hi := (mem_positive_cell i (-t)).mp ((mem_negative_cell i t).mp hi)
      have hk := (mem_positive_cell k t).mp hk
      have hin : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      have hkn : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
      linarith only [hi.1, hk.1, hin, hkn, neg_mul t ((2 : ℝ) ^ j)]
    · have hi := (mem_positive_cell i t).mp hi
      have hk := (mem_positive_cell k (-t)).mp ((mem_negative_cell k t).mp hk)
      have hin : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      have hkn : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
      linarith only [hi.1, hk.1, hin, hkn, neg_mul t ((2 : ℝ) ^ j)]
    · exact hpos i k (fun h => hik (by rw [h])) t hi hk

/-- Rounding on a cell decreases absolute value and changes the value by
no more than one mesh, including on the two outer cells. -/
theorem signedDyadicCell_bounds (j : ℕ) {i : SignedDyadicCellIndex j} {t : ℝ}
    (h : t ∈ signedDyadicCell j i) :
    |signedDyadicCellCoefficient j i| ≤ |t| ∧
      |signedDyadicCellCoefficient j i - t| ≤ 1 / (2 : ℝ) ^ j := by
  have hnonneg (k : Fin ((2 : ℕ) ^ j)) : 0 ≤ (dyadicEndpoint j k.1 : ℝ) := by
    rw [dyadicEndpoint_cast]
    positivity
  have hwidth (k : Fin ((2 : ℕ) ^ j)) :
      (dyadicEndpoint j (k.1 + 1) : ℝ) = (dyadicEndpoint j k.1 : ℝ) + 1 / (2 : ℝ) ^ j := by
    rw [dyadicEndpoint_cast, dyadicEndpoint_cast, Nat.cast_add, Nat.cast_one, ← add_div]
  have hpos (k : Fin ((2 : ℕ) ^ j)) (x : ℝ) (hx : x ∈ signedDyadicCell j (some (true, k))) :
      |(dyadicEndpoint j k.1 : ℝ)| ≤ |x| ∧
        |(dyadicEndpoint j k.1 : ℝ) - x| ≤ 1 / (2 : ℝ) ^ j := by
    obtain ⟨hl, hr⟩ := (show x ∈ Ico (dyadicEndpoint j k.1 : ℝ) (dyadicEndpoint j (k.1 + 1) : ℝ) from hx)
    rw [abs_of_nonneg (hnonneg k), abs_of_nonneg ((hnonneg k).trans hl), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hl)]
    exact ⟨hl, (sub_le_iff_le_add.mpr (by rw [add_comm, ← hwidth k]; exact hr.le))⟩
  rcases i with _ | ⟨s, k⟩
  · refine ⟨by simp [signedDyadicCellCoefficient], ?_⟩
    change t ∈ Ioo (-(1 / (2 : ℝ) ^ j)) (1 / (2 : ℝ) ^ j) at h
    simpa only [signedDyadicCellCoefficient, zero_sub, abs_neg] using (abs_le.mpr ⟨h.1.le, h.2.le⟩)
  · cases s
    · have hp := hpos k (-t) ((mem_negative_cell k t).mp h)
      change |-(dyadicEndpoint j k.1 : ℝ)| ≤ |t| ∧
        |-(dyadicEndpoint j k.1 : ℝ) - t| ≤ 1 / (2 : ℝ) ^ j
      rw [abs_neg, show -(dyadicEndpoint j k.1 : ℝ) - t = -(↑(dyadicEndpoint j k.1) - -t) by ring, abs_neg]
      exact ⟨by simpa only [abs_neg] using hp.1, hp.2⟩
    · exact hpos k t h

theorem tendsto_dyadicMesh :
    Tendsto (fun j : ℕ => 1 / (2 : ℝ) ^ j) atTop (𝓝 0) := by
  simpa only [div_pow, one_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))

end

end NakanoLattices
