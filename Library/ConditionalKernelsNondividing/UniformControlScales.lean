import ContinuousLogic.UniformContinuity
import Mathlib.Data.Finset.Basic

/-! Structure-independent control scales and finite positive tolerance
selection for approximation across varying target prestructures. -/

namespace ContinuousLogic

open Filter
open scoped NNReal

/-- A prescribed distance control supplies one weak input bound for a
strict output error, independently of every map or target structure it controls. -/
theorem DistanceControl.exists_pos_scale (control : DistanceControl)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ≥0, (d : ℝ) ≤ δ → (control d : ℝ) < ε := by
  have hzero : ContinuousAt control.toFun 0 := by
    simpa [ContinuousAt, control.map_zero'] using control.tendsto_zero'
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hzero ε hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro d hd
  have hinput : dist d (0 : ℝ≥0) < δ := by
    change dist (d : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg d)]
    exact hd.trans_lt (half_lt_self hδ)
  have h := hclose hinput
  rw [control.map_zero] at h
  change dist (control d : ℝ) 0 < ε at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
  exact h

/-- Finitely many positive tolerances have a positive common lower bound,
including an empty index set. -/
theorem exists_pos_forall_le_finset {I : Type*} (S : Finset I) (tolerance : I → ℝ)
    (hpos : ∀ i ∈ S, 0 < tolerance i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ S, δ ≤ tolerance i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨δ, hδ, hbound⟩ := ih (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
    refine ⟨min (tolerance i) δ, lt_min (hpos i (Finset.mem_insert_self _ _)) hδ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hbound j hj)

end ContinuousLogic
