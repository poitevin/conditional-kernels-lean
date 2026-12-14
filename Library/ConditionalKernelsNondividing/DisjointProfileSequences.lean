import ConditionalKernelsNondividing.LocalizedDisjointProfiles
import Mathlib.Data.Rat.Denumerable

/-! One positive unit sequence realizes every countable constant-power
test in the limit, with lattice overlaps tending to zero. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped Topology

private theorem tendsto_of_tail_profile_error
    {u : ℕ → ℝ} {v : ℝ} (i : ℕ)
    (h : ∀ k, i ≤ k → |u k - v| < 1 / ((k : ℝ) + 1)) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop i] with k hk
  simpa only [Real.norm_eq_abs] using (h k hk).le

theorem exists_seq_unit_powerProfile_disjointness_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {p : Exponent Ω} {μ : Measure Ω}
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K) {t : ℝ} (ht : t ∈ K)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (f : ι → p.Space μ) :
    ∃ v : ℕ → p.Space μ,
      (∀ k, 0 ≤ v k) ∧ (∀ k, ‖v k‖ = 1) ∧ (∀ k, p.modular μ (v k).1 = 1) ∧
      (∀ i, Tendsto (fun k => p.realModular μ (c i • v k)) atTop (𝓝 (c i ^ t))) ∧
      ∀ j, Tendsto (fun k => ‖|f j| ⊓ |v k|‖) atTop (𝓝 0) := by
  classical
  have hex (k : ℕ) := exists_unit_powerProfile_small_disjointnessDefects
    D hμ hessential ht (fun i : Fin (k + 1) => c i) (fun i => hc i) f
      (show 0 < 1 / ((k : ℝ) + 1) by positivity)
      (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  choose v hv hnorm hmod htests hdefects using hex
  refine ⟨v, hv, hnorm, hmod, ?_, ?_⟩
  · intro i
    apply tendsto_of_tail_profile_error i
    intro k hk
    exact htests k ⟨i, Nat.lt_succ_of_le hk⟩
  · intro j
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hdefects k j)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- The one sequence supplies every rational modular test used by the
actual language, while each finite named-vector overlap tends to zero. -/
theorem exists_seq_unit_rat_powerProfile_disjointness_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {p : Exponent Ω} {μ : Measure Ω}
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K) {t : ℝ} (ht : t ∈ K)
    (f : ι → p.Space μ) :
    ∃ v : ℕ → p.Space μ,
      (∀ k, 0 ≤ v k) ∧ (∀ k, ‖v k‖ = 1) ∧ (∀ k, p.modular μ (v k).1 = 1) ∧
      (∀ r : ℚ, 0 < r →
        Tendsto (fun k => p.realModular μ ((r : ℝ) • v k)) atTop (𝓝 ((r : ℝ) ^ t))) ∧
      ∀ j, Tendsto (fun k => ‖|f j| ⊓ |v k|‖) atTop (𝓝 0) := by
  classical
  let c (i : ℕ) : ℝ :=
    if 0 < Denumerable.ofNat ℚ i then (Denumerable.ofNat ℚ i : ℝ) else 1
  have hc (i : ℕ) : 0 < c i := by
    dsimp [c]
    split_ifs with h
    · exact_mod_cast h
    · exact zero_lt_one
  obtain ⟨v, hv, hnorm, hmod, htests, hdefects⟩ :=
    exists_seq_unit_powerProfile_disjointness_tendsto D hμ hessential ht c hc f
  refine ⟨v, hv, hnorm, hmod, ?_, hdefects⟩
  intro r hr
  have hcr : c ((Denumerable.eqv ℚ) r) = (r : ℝ) := by
    dsimp [c, Denumerable.eqv]
    rw [Denumerable.ofNat_encode, if_pos hr]
  simpa only [hcr] using htests ((Denumerable.eqv ℚ) r)

end ConditionalKernelsNondividing
