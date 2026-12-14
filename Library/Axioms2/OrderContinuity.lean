import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The modular estimate for disjoint sequences in `lem:direct-order-continuity`. -/

namespace Axioms2

open Filter Finset
open scoped Topology

/-- The consequences of OL1, OL2 and OL4 used in the manuscript force every
order-bounded disjoint sequence of positive elements to be norm null. -/
theorem tendsto_norm_zero_of_disjoint {E : Type*}
    [SeminormedAddCommGroup E] [Lattice E] [AddLeftMono E]
    (Θ : E → ℝ) (r s : ℝ) (hzero : Θ 0 = 0) (hnonneg : ∀ y, 0 ≤ Θ y)
    (hthreshold : ∀ (ε : ℝ), 0 < ε → ∀ y, ε ≤ ‖y‖ → min (ε ^ r) (ε ^ s) ≤ Θ y)
    (hmono : ∀ ⦃y z : E⦄, 0 ≤ y → y ≤ z → Θ y ≤ Θ z)
    (hadd : ∀ ⦃y z : E⦄, 0 ≤ y → 0 ≤ z → y ⊓ z = 0 → Θ (y + z) = Θ y + Θ z)
    {x : ℕ → E} {u : E} (hx : ∀ j, 0 ≤ x j) (hu : ∀ j, x j ≤ u)
    (hdisjoint : Pairwise fun i j => x i ⊓ x j = 0) :
    Tendsto (fun j => ‖x j‖) atTop (𝓝 0) := by
  letI : DistribLattice E := AddCommGroup.toDistribLattice E
  have hinf (n k : ℕ) (hnk : n ≤ k) : (∑ j ∈ range n, x j) ⊓ x k = 0 := by
    induction n generalizing k with
    | zero => simpa using inf_eq_left.mpr (hx k)
    | succ n ih =>
      have hsup := inf_add_sup (∑ j ∈ range n, x j) (x n)
      rw [ih n le_rfl, zero_add] at hsup
      rw [sum_range_succ, ← hsup, inf_sup_right, ih k (Nat.le_of_succ_le hnk),
        hdisjoint (Nat.ne_of_lt (Nat.lt_of_succ_le hnk)), sup_idem]
  have hsum (n : ℕ) :
      (∑ j ∈ range n, x j) ≤ u ∧ Θ (∑ j ∈ range n, x j) = ∑ j ∈ range n, Θ (x j) := by
    induction n with
    | zero => simpa [hzero] using (hx 0).trans (hu 0)
    | succ n ih =>
      have hsup := inf_add_sup (∑ j ∈ range n, x j) (x n)
      rw [hinf n n le_rfl, zero_add] at hsup
      rw [sum_range_succ, sum_range_succ]
      exact ⟨hsup ▸ sup_le ih.1 (hu n),
        (hadd (Finset.sum_nonneg fun j _ => hx j) (hx n) (hinf n n le_rfl)).trans
          (congrArg (· + Θ (x n)) ih.2)⟩
  have hlim : Tendsto (fun j => Θ (x j)) atTop (𝓝 0) := by
    apply Summable.tendsto_atTop_zero
    apply summable_of_sum_range_le (fun j => hnonneg (x j)) (c := Θ u)
    intro n
    rw [← (hsum n).2]
    exact hmono (Finset.sum_nonneg fun j _ => hx j) (hsum n).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hpos : 0 < min (ε ^ r) (ε ^ s) :=
    lt_min (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _)
  filter_upwards [Metric.tendsto_nhds.mp hlim _ hpos] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (x j))] at hj
  have hjε := lt_of_not_ge fun hle => hj.not_ge (hthreshold ε hε (x j) hle)
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hjε

end Axioms2
