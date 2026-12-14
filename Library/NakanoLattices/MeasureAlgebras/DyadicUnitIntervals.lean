import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The half-open dyadic cells with endpoints tending upward to one. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

/-- The upper endpoint of the union of the first `n` cells. -/
def unitDyadicEndpoint (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

@[simp] theorem unitDyadicEndpoint_zero : unitDyadicEndpoint 0 = 0 := by
  simp [unitDyadicEndpoint]

theorem unitDyadicEndpoint_lt_one (n : ℕ) : unitDyadicEndpoint n < 1 :=
  sub_lt_self _ (by positivity)

theorem unitDyadicEndpoint_strictMono : StrictMono unitDyadicEndpoint := by
  intro i j hij
  exact sub_lt_sub_left
    (pow_lt_pow_right_of_lt_one₀ (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num) hij) _

theorem unitDyadicEndpoint_nonneg (n : ℕ) : 0 ≤ unitDyadicEndpoint n :=
  unitDyadicEndpoint_zero ▸ unitDyadicEndpoint_strictMono.monotone (Nat.zero_le n)

theorem exists_lt_unitDyadicEndpoint {x : ℝ} (hx : x < 1) :
    ∃ n, x < unitDyadicEndpoint n := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, by unfold unitDyadicEndpoint; linarith⟩

/-- The cell of length `2⁻⁽ⁿ⁺¹⁾`, with index starting at zero. -/
def unitDyadicCell (n : ℕ) : Set ℝ := Ico (unitDyadicEndpoint n) (unitDyadicEndpoint (n + 1))

theorem measurableSet_unitDyadicCell (n : ℕ) : MeasurableSet (unitDyadicCell n) :=
  measurableSet_Ico

theorem unitDyadicCell_subset (n : ℕ) : unitDyadicCell n ⊆ Ico 0 1 :=
  fun _ h => ⟨(unitDyadicEndpoint_nonneg n).trans h.1, h.2.trans (unitDyadicEndpoint_lt_one _)⟩

theorem unitDyadicCell_pairwise : Pairwise (fun i j => Disjoint (unitDyadicCell i) (unitDyadicCell j)) := by
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (unitDyadicCell i) (unitDyadicCell j) :=
    Set.disjoint_left.mpr fun _ hi hj =>
      hi.2.not_ge ((unitDyadicEndpoint_strictMono.monotone (Nat.succ_le_of_lt hij)).trans hj.1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

theorem iUnion_unitDyadicCell : (⋃ n, unitDyadicCell n) = Ico 0 1 := by
  apply subset_antisymm (iUnion_subset unitDyadicCell_subset)
  intro x hx
  have hex := exists_lt_unitDyadicEndpoint hx.2
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have hf := Nat.find_spec hex
    rw [h, unitDyadicEndpoint_zero] at hf
    exact hf.not_ge hx.1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hl : unitDyadicEndpoint n ≤ x := le_of_not_gt (Nat.find_min hex (by rw [hn]; omega))
  have hr := Nat.find_spec hex
  rw [hn] at hr
  exact mem_iUnion.mpr ⟨n, hl, hr⟩

theorem volume_unitDyadicCell (n : ℕ) :
    volume (unitDyadicCell n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [unitDyadicCell, Real.volume_Ico]
  congr 1
  unfold unitDyadicEndpoint
  rw [pow_succ]
  ring

end
end NakanoLattices
