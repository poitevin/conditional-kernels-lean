import ConditionalKernelsNondividing.WindowModularProfiles

/-! Localized unit vectors approximate finitely many tests of any
essential constant exponent, with small named-vector restrictions. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

/-- Finitely many positive scalar powers have one common exponent
window on which both endpoint values approximate their central values. -/
theorem exists_powerProfile_window {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, a < t ∧ t < b ∧
      ∀ i, |c i ^ a - c i ^ t| ≤ ε ∧ |c i ^ b - c i ^ t| ≤ ε := by
  have heach (i : Fin n) : ∀ᶠ x in 𝓝 t, |c i ^ x - c i ^ t| < ε := by
    have h : Tendsto (fun x : ℝ => |c i ^ x - c i ^ t|) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        (((Real.continuous_const_rpow (hc i).ne').tendsto t).sub
          (tendsto_const_nhds (x := c i ^ t))).abs
    exact h.eventually_lt_const hε
  have hall : ∀ᶠ x in 𝓝 t, ∀ i, |c i ^ x - c i ^ t| < ε := by
    have h := (eventually_all_finset (Finset.univ : Finset (Fin n))).mpr (fun i _ => heach i)
    exact h.mono fun x hx i => hx i (Finset.mem_univ i)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hall
  have hleft : dist (t - d / 2) t < d := by
    rw [Real.dist_eq, show t - d / 2 - t = -(d / 2) by ring, abs_neg,
      abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  have hright : dist (t + d / 2) t < d := by
    rw [Real.dist_eq, show t + d / 2 - t = d / 2 by ring, abs_of_pos (half_pos hd)]
    exact half_lt_self hd
  exact ⟨t - d / 2, t + d / 2, by linarith, by linarith,
    fun i => ⟨(hball hleft i).le, (hball hright i).le⟩⟩

/-- A finite family of constant-exponent modular tests can be
approximated in one localized positive unit vector. Its support has
arbitrarily small measure and arbitrarily small restrictions of all
the named vectors. No saturation or QE is used. -/
theorem exists_localized_unit_approx_powerProfile
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {p : Exponent Ω} {μ : Measure Ω}
    (D : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    {K : Set ℝ} (hessential : p.HasEssentialRange μ K) {t : ℝ} (ht : t ∈ K)
    {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (f : ι → p.Space μ)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ s : Set Ω, ∃ hs : MeasurableSet s, ∃ v : p.Space μ,
      0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ᵐ ω ∂μ, v.1 ω ≠ 0 → ω ∈ s) ∧ μ s < η ∧
      (∀ i, |p.realModular μ (c i • v) - c i ^ t| < ε) ∧
      ∀ j, ‖Exponent.Space.indicatorPart p (f j) s hs‖ ≤ τ := by
  obtain ⟨a, b, hat, htb, htests⟩ := exists_powerProfile_window c hc t (half_pos hε)
  obtain ⟨s, hs, v, hv, hvnorm, hvmod, hvsupport, hmass, hwindow, hrestr⟩ :=
    exists_unit_exponentWindow_small_familyRestrictions D hμ hessential ht hat htb f hτ hη
  have hvrange : ∀ᵐ ω ∂μ, v.1 ω ≠ 0 → a ≤ p ω ∧ p ω ≤ b := by
    filter_upwards [hvsupport] with ω hω hvω
    exact ⟨(hwindow ω (hω hvω)).1.le, (hwindow ω (hω hvω)).2.le⟩
  refine ⟨s, hs, v, hv, hvnorm, hvmod, hvsupport, hmass, ?_, hrestr⟩
  intro i
  exact (abs_realModular_smul_sub_le_of_window v hvmod (hc i) hvrange
    (htests i).1 (htests i).2).trans_lt (half_lt_self hε)

end ConditionalKernelsNondividing
