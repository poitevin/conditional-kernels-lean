import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-! Lemma 11.3. The minimum metric on orbits and successive choices
of representatives for a fast Cauchy subsequence. -/

namespace NakanoLattices.MetricImaginaries.CompactOrbits

open Filter MulAction Set
open scoped Topology

set_option autoImplicit false
noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
  {X : Type*} [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

private theorem exists_minimizer (x y : X) :
    ∃ h : G, ∀ k : G, dist x (h • y) ≤ dist x (k • y) := by
  have hc : Continuous (fun k : G => dist x (k • y)) :=
    continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨h, _, hh⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨h, fun k => hh (mem_univ k)⟩

/-- A minimizing group element, with the first representative held fixed. -/
def align (x y : X) : G := (exists_minimizer G x y).choose

def minimumDistance (x y : X) : ℝ := dist x (align G x y • y)

theorem minimumDistance_le (x y : X) (h : G) :
    minimumDistance G x y ≤ dist x (h • y) :=
  (exists_minimizer G x y).choose_spec h

theorem minimumDistance_le_dist (x y : X) : minimumDistance G x y ≤ dist x y := by
  simpa only [one_smul] using minimumDistance_le G x y 1

variable [IsIsometricSMul G X]

private theorem move_le (x y : X) (g k : G) :
    minimumDistance G x y ≤ minimumDistance G (g • x) (k • y) := by
  let h := align G (g • x) (k • y)
  calc
    _ ≤ dist x ((g⁻¹ * (h * k)) • y) := minimumDistance_le G x y _
    _ = dist (g • x) (h • k • y) := by
      rw [← dist_smul g x, mul_smul, smul_inv_smul, mul_smul]
    _ = _ := rfl

theorem move (x y : X) (g k : G) :
    minimumDistance G (g • x) (k • y) = minimumDistance G x y := by
  refine le_antisymm ?_ (move_le G x y g k)
  simpa only [inv_smul_smul] using move_le G (g • x) (k • y) g⁻¹ k⁻¹

private theorem symm_le (x y : X) : minimumDistance G y x ≤ minimumDistance G x y := by
  let h := align G x y
  calc
    _ ≤ dist y (h⁻¹ • x) := minimumDistance_le G y x _
    _ = dist x (h • y) := by rw [← dist_smul h y, smul_inv_smul, dist_comm]
    _ = _ := rfl

theorem triangle (x y z : X) :
    minimumDistance G x z ≤ minimumDistance G x y + minimumDistance G y z := by
  let h := align G x y
  let k := align G y z
  calc
    _ ≤ dist x ((h * k) • z) := minimumDistance_le G x z _
    _ ≤ dist x (h • y) + dist (h • y) (h • k • z) := by
      rw [mul_smul]
      exact dist_triangle _ _ _
    _ = _ := by rw [dist_smul]; rfl

def orbitDistance : orbitRel.Quotient G X → orbitRel.Quotient G X → ℝ :=
  Quotient.lift₂ (minimumDistance G) fun x y x' y' hx hy => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hx)
    obtain ⟨k, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hy)
    exact move G x' y' g k

/-- The actual set of orbits, with the minimum metric. -/
scoped instance orbitMetric (X : Type*) [MetricSpace X] [MulAction G X] [ContinuousSMul G X]
    [IsIsometricSMul G X] : MetricSpace (orbitRel.Quotient G X) where
  dist := orbitDistance G
  dist_self p := Quotient.inductionOn p fun x =>
    le_antisymm ((minimumDistance_le_dist G x x).trans_eq (dist_self x)) dist_nonneg
  dist_comm p q := Quotient.inductionOn₂ p q fun x y =>
    le_antisymm (symm_le G y x) (symm_le G x y)
  dist_triangle p q r := Quotient.inductionOn₃ p q r (triangle G)
  eq_of_dist_eq_zero := by
    intro p q
    refine Quotient.inductionOn₂ p q fun x y h => ?_
    have he : dist x (align G x y • y) = 0 := h
    exact Quotient.sound (orbitRel_apply.mpr
      (mem_orbit_iff.mpr ⟨align G x y, (dist_eq_zero.mp he).symm⟩))

abbrev project (x : X) : orbitRel.Quotient G X := Quotient.mk (orbitRel G X) x

theorem distance_formula (x y : X) :
    IsLeast {r | ∃ h : G, dist x (h • y) = r} (dist (project G x) (project G y)) := by
  refine ⟨⟨align G x y, rfl⟩, ?_⟩
  rintro _ ⟨h, rfl⟩
  exact minimumDistance_le G x y h

/-- The first representative can be prescribed. Successive distances agree
exactly with the distances between the prescribed orbits. -/
theorem aligned_representatives (e : ℕ → orbitRel.Quotient G X)
    (x₀ : X) (hx₀ : project G x₀ = e 0) :
    ∃ x : ℕ → X, x 0 = x₀ ∧ (∀ n, project G (x n) = e n) ∧
      ∀ n, dist (x n) (x (n + 1)) = dist (e n) (e (n + 1)) := by
  let x : ℕ → X := Nat.rec x₀ fun n z => align G z (e (n + 1)).out • (e (n + 1)).out
  have hx (n) : project G (x n) = e n := by
    cases n with
    | zero => exact hx₀
    | succ n =>
      refine Eq.trans ?_ (e (n + 1)).out_eq
      exact Quotient.sound (orbitRel_apply.mpr
        (mem_orbit_iff.mpr ⟨align G (x n) (e (n + 1)).out, rfl⟩))
  refine ⟨x, rfl, hx, fun n => ?_⟩
  exact congrArg₂ dist (hx n) (e (n + 1)).out_eq

/-- Indexing the book's sequence from zero, step n has bound 2⁻⁽ⁿ⁺¹⁾
and the whole remaining tail has bound 2⁻ⁿ. -/
theorem geometric_tail (x : ℕ → X)
    (hx : ∀ n, dist (x n) (x (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1))
    (m n : ℕ) (hmn : m ≤ n) :
    dist (x m) (x n) ≤ (∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ (i + 1)) ∧
      (∑ i ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ (i + 1)) ≤ (1 / 2 : ℝ) ^ m := by
  refine ⟨dist_le_Ico_sum_of_dist_le hmn fun {k} _ _ => hx k, ?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [show ∀ i, m + i + 1 = m + 1 + i from fun i => by omega, pow_add _ (m + 1)]
  rw [← Finset.mul_sum]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (m + 1) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = _ := by rw [pow_succ, mul_assoc]; norm_num

/-- Lemma 11.3. Pass to a fast subsequence, align the representatives,
then use the identity group element to project the limit. -/
theorem complete (X : Type*) [MetricSpace X] [CompleteSpace X] [MulAction G X]
    [ContinuousSMul G X] [IsIsometricSMul G X] : CompleteSpace (orbitRel.Quotient G X) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨f, hf, hf'⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / 2 : ℝ) ^ (n + 1)) (fun n => by positivity)
  let e := u ∘ f
  obtain ⟨x, _, hx, he⟩ := aligned_representatives G e (e 0).out (e 0).out_eq
  have hstep (n : ℕ) : dist (x n) (x (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [he, dist_comm]
    exact (hf' n _ (hf.monotone (Nat.le_succ n))).le
  have hc : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0' (fun n => (1 / 2 : ℝ) ^ n) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    intro m n hmn
    obtain ⟨h₁, h₂⟩ := geometric_tail x hstep m n hmn
    exact h₁.trans h₂
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨project G z, tendsto_nhds_of_cauchySeq_of_subseq hu hf.tendsto_atTop ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn
  change dist (e n) (project G z) < ε
  rw [← hx]
  exact (minimumDistance_le_dist G (x n) z).trans_lt hn

end
end NakanoLattices.MetricImaginaries.CompactOrbits
