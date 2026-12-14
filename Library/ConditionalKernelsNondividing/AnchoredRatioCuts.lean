import ConditionalKernelsNondividing.ProjectiveMultiples

/-! Anchored ratio cuts are norm limits of lattice expressions. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

theorem ae_nonneg_of_nakano_nonneg {a : p.Space μ} (ha : 0 ≤ a) :
    ∀ᵐ ω ∂μ, 0 ≤ a.1 ω := by
  have ha' := AEEqFun.coeFn_le.mpr (show (0 : Ω →ₘ[μ] ℝ) ≤ a.1 from ha)
  filter_upwards [ha', AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hω hzero
  simpa only [hzero, Pi.zero_apply] using hω

private theorem ae_cutApprox (a v : p.Space μ) (n : ℕ) :
    ((a ⊓ (n : ℝ) • (v ⊔ 0) : p.Space μ).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => min (a.1 ω) ((n : ℝ) * max (v.1 ω) 0) := by
  change (a.1 ⊓ (n : ℝ) • (v.1 ⊔ 0) : Ω →ₘ[μ] ℝ) =ᵐ[μ] _
  filter_upwards [AEEqFun.coeFn_inf a.1 ((n : ℝ) • (v.1 ⊔ 0)),
    AEEqFun.coeFn_smul (n : ℝ) (v.1 ⊔ 0), AEEqFun.coeFn_sup v.1 0,
    AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hinf hsmul hsup hzero
  rw [hinf, hsmul, Pi.smul_apply, smul_eq_mul, hsup, hzero, Pi.zero_apply]

/-- On a nonnegative anchor, clipped positive multiples converge in norm
to the indicator part of the positive support of the second vector. -/
theorem tendsto_positiveCut (a v : p.Space μ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => a ⊓ (n : ℝ) • (v ⊔ 0)) atTop
      (𝓝 (Exponent.Space.indicatorPart p a {ω | 0 < v.1 ω}
        (measurableSet_lt measurable_const v.1.measurable))) := by
  let S : Set Ω := {ω | 0 < v.1 ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const v.1.measurable
  let cut := Exponent.Space.indicatorPart p a S hS
  let u (n : ℕ) : p.Space μ := a ⊓ (n : ℝ) • (v ⊔ 0)
  let D (n : ℕ) : Set Ω := {ω | 0 < v.1 ω ∧ (n : ℝ) * v.1 ω < a.1 ω}
  have hD (n : ℕ) : MeasurableSet (D n) :=
    hS.inter (measurableSet_lt (measurable_const.mul v.1.measurable) a.1.measurable)
  have hanti : Antitone D := by
    intro n k hnk ω hω
    have h : 0 < v.1 ω ∧ (k : ℝ) * v.1 ω < a.1 ω := hω
    exact ⟨h.1, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) h.1.le).trans_lt h.2⟩
  have hempty : (⋂ n, D n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hv : 0 < v.1 ω := (show 0 < v.1 ω ∧ _ from mem_iInter.mp hω 0).1
    obtain ⟨n, hn⟩ := exists_nat_ge (a.1 ω / v.1 ω)
    have hcut : 0 < v.1 ω ∧ (n : ℝ) * v.1 ω < a.1 ω := mem_iInter.mp hω n
    exact hcut.2.not_ge ((div_le_iff₀ hv).mp hn)
  let d (n : ℕ) := Exponent.Space.indicatorPart p a (D n) (hD n)
  have hsmall : Tendsto d atTop (𝓝 0) := tendsto_indicatorPart_of_antitone a hD hanti hempty
  have herror (n : ℕ) : ‖u n - cut‖ ≤ ‖d n‖ := by
    apply norm_le_norm_of_abs_le_abs
    change |(u n - cut).1| ≤ |(d n).1|
    rw [← AEEqFun.coeFn_le]
    filter_upwards [ae_nonneg_of_nakano_nonneg ha, ae_cutApprox a v n,
      aeIndicator_coeFn S hS a.1, aeIndicator_coeFn (D n) (hD n) a.1,
      AEEqFun.coeFn_sub (u n).1 cut.1, AEEqFun.coeFn_abs (u n - cut).1,
      AEEqFun.coeFn_abs (d n).1] with ω haω huω hcutω hdω hsub habs hright
    change cut.1 ω = _ at hcutω
    change (d n).1 ω = _ at hdω
    change (u n).1 ω = _ at huω
    change ((u n - cut).1 : Ω →ₘ[μ] ℝ) ω = _ at hsub
    rw [habs, hright, hsub, Pi.sub_apply, huω, hcutω, hdω]
    by_cases hv : 0 < v.1 ω
    · rw [max_eq_left hv.le, indicator_of_mem (show ω ∈ S from hv)]
      by_cases hlt : (n : ℝ) * v.1 ω < a.1 ω
      · rw [min_eq_right hlt.le, indicator_of_mem (show ω ∈ D n from ⟨hv, hlt⟩),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le), abs_of_nonneg haω]
        exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hv.le)
      · rw [min_eq_left (le_of_not_gt hlt), sub_self, abs_zero]
        exact abs_nonneg _
    · rw [max_eq_right (le_of_not_gt hv), mul_zero, min_eq_right haω,
        indicator_of_notMem (show ω ∉ S from hv), sub_zero, abs_zero]
      exact abs_nonneg _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm : Tendsto (fun n => ‖d n‖) atTop (𝓝 0) := by simpa only [norm_zero] using hsmall.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall herror)

/-- The part of `a` on the strict upper cut of the ratio `b / a`. -/
noncomputable def anchorRatioCut (a b : p.Space μ) (c : ℝ) : p.Space μ :=
  Exponent.Space.indicatorPart p a {ω | c < b.1 ω / a.1 ω}
    (measurableSet_lt measurable_const (b.1.measurable.div a.1.measurable))

/-- A ratio cut is the norm limit of lattice expressions in the anchor
and the numerator. -/
theorem tendsto_anchorRatioCut (a b : p.Space μ) (c : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => a ⊓ (n : ℝ) • ((b - c • a) ⊔ 0)) atTop
      (𝓝 (anchorRatioCut a b c)) := by
  let v : p.Space μ := b - c • a
  let s : Set Ω := {ω | 0 < v.1 ω}
  have hs : MeasurableSet s := measurableSet_lt measurable_const v.1.measurable
  let t : Set Ω := {ω | c < b.1 ω / a.1 ω}
  have ht : MeasurableSet t := measurableSet_lt measurable_const (b.1.measurable.div a.1.measurable)
  have heq : Exponent.Space.indicatorPart p a s hs = anchorRatioCut a b c := by
    apply Subtype.ext
    apply AEEqFun.ext
    change (aeIndicator s hs a.1 : Ω → ℝ) =ᵐ[μ] aeIndicator t ht a.1
    filter_upwards [ae_nonneg_of_nakano_nonneg ha, aeIndicator_coeFn s hs a.1,
      aeIndicator_coeFn t ht a.1, AEEqFun.coeFn_sub b.1 (c • a.1),
      AEEqFun.coeFn_smul c a.1] with ω haω hsω htω hvω hsmul
    rw [hsω, htω]
    by_cases hz : a.1 ω = 0
    · simp [Set.indicator_apply, hz]
    · have hpos := lt_of_le_of_ne haω (Ne.symm hz)
      have hmem : ω ∈ s ↔ ω ∈ t := by
        change 0 < v.1 ω ↔ c < b.1 ω / a.1 ω
        change v.1 ω = _ at hvω
        rw [hvω, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, lt_div_iff₀ hpos]
        exact sub_pos
      by_cases hω : ω ∈ s
      · rw [indicator_of_mem hω, indicator_of_mem (hmem.mp hω)]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt hmem.mpr hω)]
  rw [← heq]
  exact tendsto_positiveCut a v ha

variable {Y : Type*} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}

/-- A lattice-linear Nakano isometry transports each anchored ratio cut
to the corresponding cut of the image vectors. -/
theorem map_anchorRatioCut (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (a b : p.Space μ) (c : ℝ) (ha : 0 ≤ a) :
    J (anchorRatioCut a b c) = anchorRatioCut (J a) (J b) c := by
  have hJa : 0 ≤ J a := by
    apply sup_eq_right.mp
    rw [← J.map_zero, ← J.map_sup, sup_eq_right.mpr ha]
  have hL := J.toLinearIsometry.isometry.continuous.continuousAt.tendsto.comp
    (tendsto_anchorRatioCut a b c ha)
  have hR := tendsto_anchorRatioCut (J a) (J b) c hJa
  apply tendsto_nhds_unique _ hR
  refine hL.congr fun n => ?_
  simp only [Function.comp_apply, J.map_inf, J.map_smul, J.map_sup, J.map_sub, J.map_zero]

/-- On an anchor band, the components of the rational upper cuts determine
the vector. -/
theorem eq_of_anchorRatioCuts_eq {a f g : p.Space μ}
    (hf : f ∈ principalBand a) (hg : g ∈ principalBand a)
    (hcuts : ∀ c : ℚ, anchorRatioCut a f c = anchorRatioCut a g c) : f = g := by
  have hcutsAE (c : ℚ) : ∀ᵐ ω ∂μ, a.1 ω ≠ 0 →
      ((c : ℝ) < f.1 ω / a.1 ω ↔ (c : ℝ) < g.1 ω / a.1 ω) := by
    let s : Set Ω := {ω | (c : ℝ) < f.1 ω / a.1 ω}
    let t : Set Ω := {ω | (c : ℝ) < g.1 ω / a.1 ω}
    have hs : MeasurableSet s := measurableSet_lt measurable_const (f.1.measurable.div a.1.measurable)
    have ht : MeasurableSet t := measurableSet_lt measurable_const (g.1.measurable.div a.1.measurable)
    have heq : aeIndicator s hs a.1 = aeIndicator t ht a.1 := congrArg Subtype.val (hcuts c)
    filter_upwards [aeIndicator_coeFn s hs a.1, aeIndicator_coeFn t ht a.1] with ω hsω htω hpos
    have hω : s.indicator (a.1 : Ω → ℝ) ω = t.indicator (a.1 : Ω → ℝ) ω :=
      hsω.symm.trans ((congrArg (fun u : Ω →ₘ[μ] ℝ => u ω) heq).trans htω)
    change ω ∈ s ↔ ω ∈ t
    constructor
    · intro hmem
      by_contra hnot
      exact hpos (by simpa only [indicator_of_mem hmem, indicator_of_notMem hnot] using hω)
    · intro hmem
      by_contra hnot
      exact hpos (by simpa only [indicator_of_mem hmem, indicator_of_notMem hnot] using hω.symm)
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [ae_all_iff.mpr hcutsAE, mem_principalBand_iff_ae_vanishes.mp hf,
    mem_principalBand_iff_ae_vanishes.mp hg] with ω hω hfω hgω
  by_cases hzero : a.1 ω = 0
  · exact (hfω hzero).trans (hgω hzero).symm
  · exact (div_left_inj' hzero).mp (eq_of_forall_rat_lt_iff_lt fun c => hω c hzero)

end ConditionalKernelsNondividing
