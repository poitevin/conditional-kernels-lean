import ConditionalKernelsNondividing.CoveringAnchor
import ConditionalKernelsNondividing.RatioConvergence

/-! Norm approximation by bounded measurable multiples on a covering anchor. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- The bounded measurable multiples of an anchor in a fixed conditioning
σ-algebra, represented as vectors in the ambient Nakano space. -/
def boundedAnchorMultiples (a : p.Space μ) (m : MeasurableSpace Ω) :
    Set (@Exponent.Space Ω mΩ p μ) := by
  letI : MeasurableSpace Ω := mΩ
  exact {f | ∃ r : Ω → ℝ, Measurable[m] r ∧ (∃ C : ℝ, ∀ ω, |r ω| ≤ C) ∧
    (f.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * r ω}

/-- The principal band consists of the vectors supported on the anchor. -/
theorem mem_principalBand_iff_ae_vanishes {a f : p.Space μ} :
    f ∈ principalBand a ↔ ∀ᵐ ω ∂μ, a.1 ω = 0 → f.1 ω = 0 := by
  rw [mem_principalBand_iff]
  constructor
  · intro h
    let s : Set Ω := {ω | a.1 ω = 0}
    have hs : MeasurableSet s := measurableSet_eq_fun a.1.measurable measurable_const
    let d := Exponent.Space.indicatorPart p f s hs
    have hd : LatticeDisjoint d a := by
      apply latticeDisjoint_iff_ae_eq_zero_or.mpr
      filter_upwards [aeIndicator_coeFn s hs f.1] with ω hω
      by_cases hmem : ω ∈ s
      · exact Or.inr hmem
      · exact Or.inl (hω.trans (indicator_of_notMem hmem _))
    filter_upwards [latticeDisjoint_iff_ae_eq_zero_or.mp (h d hd),
      aeIndicator_coeFn s hs f.1] with ω hdisj hω haω
    rcases hdisj with hfω | hdω
    · exact hfω
    · exact (indicator_of_mem (show ω ∈ s from haω) (f.1 : Ω → ℝ)).symm.trans (hω.symm.trans hdω)
  · intro h d hd
    apply latticeDisjoint_iff_ae_eq_zero_or.mpr
    filter_upwards [h, latticeDisjoint_iff_ae_eq_zero_or.mp hd] with ω hω hdisj
    exact hdisj.elim Or.inr (fun haω => Or.inl (hω haω))

private theorem isClosed_principalBand (a : p.Space μ) : IsClosed (principalBand a) := by
  have heq : principalBand a = ⋂ z : {z : p.Space μ // LatticeDisjoint z a},
      {f | (|f| ⊓ |z.val| : p.Space μ) = 0} := by
    ext f
    exact mem_principalBand_iff.trans (by simp only [mem_iInter, mem_setOf_eq,
      Subtype.forall, LatticeDisjoint])
  rw [heq]
  have hAbs : Continuous (fun f : p.Space μ => |f|) := by
    change Continuous (fun f : p.Space μ => f ⊔ -f)
    exact continuous_id.sup continuous_neg
  exact isClosed_iInter fun _ => isClosed_eq (hAbs.inf continuous_const) continuous_const

private theorem norm_indicatorPart_le (f : p.Space μ) {s : Set Ω} (hs : MeasurableSet s) :
    ‖Exponent.Space.indicatorPart p f s hs‖ ≤ ‖f‖ := by
  apply norm_le_norm_of_abs_le_abs
  change |aeIndicator s hs f.1| ≤ |f.1|
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (aeIndicator s hs f.1), AEEqFun.coeFn_abs f.1,
    aeIndicator_coeFn s hs f.1] with ω hx hf hω
  rw [hx, hf, hω]
  by_cases hmem : ω ∈ s
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, abs_zero]
    exact abs_nonneg _

private theorem smul_indicatorPart (c : ℝ) (f : p.Space μ) {s : Set Ω} (hs : MeasurableSet s) :
    c • Exponent.Space.indicatorPart p f s hs = Exponent.Space.indicatorPart p (c • f) s hs := by
  apply Subtype.ext
  apply AEEqFun.ext
  change (c • aeIndicator s hs f.1 : Ω →ₘ[μ] ℝ) =ᵐ[μ] aeIndicator s hs (c • f.1)
  filter_upwards [AEEqFun.coeFn_smul c (aeIndicator s hs f.1),
    AEEqFun.coeFn_smul c f.1, aeIndicator_coeFn s hs f.1,
    aeIndicator_coeFn s hs (c • f.1)] with ω hl hr hl' hr'
  rw [hl, hr', Pi.smul_apply, hl']
  by_cases hmem : ω ∈ s
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, hr, Pi.smul_apply]
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, smul_zero]

/-- The indicator parts over decreasing measurable sets with empty
intersection tend to zero in the Luxemburg norm. -/
theorem tendsto_indicatorPart_of_antitone (f : p.Space μ) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) (hempty : (⋂ n, s n) = ∅) :
    Tendsto (fun n => Exponent.Space.indicatorPart p f (s n) (hs n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let g : p.Space μ := δ⁻¹ • f
  let ν := anchorMeasure μ p g.1
  letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure g.property
  have hlim : Tendsto (fun n => ν (s n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, hempty, measure_empty] using
      tendsto_measure_iInter_atTop (μ := ν) (fun n => (hs n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top ν (s 0)⟩
  have hevent : ∀ᶠ n in atTop, ν (s n) < 1 :=
    hlim.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, fun n hn => ?_⟩
  let v := Exponent.Space.indicatorPart p f (s n) (hs n)
  have hmod : p.modular μ (δ⁻¹ • v : p.Space μ).1 ≤ 1 := by
    rw [show δ⁻¹ • v = Exponent.Space.indicatorPart p g (s n) (hs n) from
      smul_indicatorPart δ⁻¹ f (hs n), Exponent.Space.coe_indicatorPart, p.modular_indicatorPart]
    exact (hN n hn).le
  have hv : ‖δ⁻¹ • v‖ ≤ 1 := (p.luxemburgGauge_le_one_iff_modular_le_one μ _).mpr hmod
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)] at hv
  have hbound : ‖v‖ ≤ δ := by
    calc
      ‖v‖ = δ * (δ⁻¹ * ‖v‖) := by rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ δ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hδ.le
  simpa only [dist_zero_right] using hbound.trans_lt (half_lt_self hε)

private theorem indicatorPart_sub_of_subset (f : p.Space μ) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) :
    Exponent.Space.indicatorPart p f t ht - Exponent.Space.indicatorPart p f s hs =
      Exponent.Space.indicatorPart p f (t \ s) (ht.diff hs) := by
  apply Subtype.ext
  apply AEEqFun.ext
  change (aeIndicator t ht f.1 - aeIndicator s hs f.1 : Ω →ₘ[μ] ℝ) =ᵐ[μ]
    (aeIndicator (t \ s) (ht.diff hs) f.1 : Ω → ℝ)
  filter_upwards [AEEqFun.coeFn_sub (aeIndicator t ht f.1) (aeIndicator s hs f.1),
    aeIndicator_coeFn t ht f.1, aeIndicator_coeFn s hs f.1,
    aeIndicator_coeFn (t \ s) (ht.diff hs) f.1] with ω hsub hₜ hₛ hdiff
  rw [hsub, Pi.sub_apply, hₜ, hₛ, hdiff]
  by_cases hmem : ω ∈ s
  · simp [hmem, hst hmem]
  · by_cases hmem' : ω ∈ t <;> simp [hmem, hmem']

/-- Indicator parts over an increasing sequence of measurable sets
converge in norm to the indicator part of their union. -/
theorem tendsto_indicatorPart_iUnion (f : p.Space μ) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) (hmono : Monotone s) :
    Tendsto (fun n => Exponent.Space.indicatorPart p f (s n) (hs n)) atTop
      (𝓝 (Exponent.Space.indicatorPart p f (⋃ n, s n) (MeasurableSet.iUnion hs))) := by
  let S := ⋃ n, s n
  have hS : MeasurableSet S := MeasurableSet.iUnion hs
  let u := Exponent.Space.indicatorPart p f S hS
  let t (n : ℕ) := S \ s n
  have ht (n : ℕ) : MeasurableSet (t n) := hS.diff (hs n)
  have hanti : Antitone t := fun _ _ h => diff_subset_diff_right (hmono h)
  have hempty : (⋂ n, t n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hSω : ω ∈ S := (mem_iInter.mp hω 0).1
    obtain ⟨n, hn⟩ := mem_iUnion.mp hSω
    exact (mem_iInter.mp hω n).2 hn
  have hsmall := tendsto_indicatorPart_of_antitone f ht hanti hempty
  have heq (n : ℕ) : u - Exponent.Space.indicatorPart p f (t n) (ht n) =
      Exponent.Space.indicatorPart p f (s n) (hs n) := by
    rw [← indicatorPart_sub_of_subset f (hs n) hS (subset_iUnion s n), sub_sub_cancel]
  have hlim := (tendsto_const_nhds.sub hsmall).congr' (Eventually.of_forall heq)
  simpa only [sub_zero] using hlim

/-- The finite initial unions of a sequence of events approximate its
whole union in the norm of indicator parts. -/
theorem tendsto_indicatorPart_prefixUnion (f : p.Space μ) {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet (s n)) :
    Tendsto (fun n : ℕ => Exponent.Space.indicatorPart p f (⋃ k < n, s k)
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hs k)) atTop
      (𝓝 (Exponent.Space.indicatorPart p f (⋃ n, s n) (MeasurableSet.iUnion hs))) := by
  have hmono : Monotone (fun n : ℕ => ⋃ k < n, s k) := by
    intro n r hnr
    exact iUnion₂_mono' fun k hk => ⟨k, hk.trans_le hnr, subset_rfl⟩
  have hwhole : (⋃ n : ℕ, ⋃ k < n, s k) = ⋃ k, s k := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · rintro ⟨_, k, _, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, k, Nat.lt_succ_self k, hk⟩
  simpa only [hwhole] using
    tendsto_indicatorPart_iUnion (s := fun n : ℕ => ⋃ k < n, s k) f
      (fun n => MeasurableSet.biUnion (Set.to_countable _)
      fun k (_ : k < n) => hs k) hmono

/-- A vector with a measurable ratio on a covering anchor is approximated
by bounded measurable multiples with no increase in norm. -/
theorem exists_tendsto_boundedAnchorMultiples {a f : p.Space μ} {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (ha : ∀ᵐ ω ∂μ, 0 ≤ a.1 ω) (hf : f ∈ principalBand a)
    {r : Ω → ℝ} (hr : Measurable[m] r)
    (hratio : r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω) :
    ∃ u : ℕ → @Exponent.Space Ω mΩ p μ,
      (∀ n, u n ∈ boundedAnchorMultiples (mΩ := mΩ) a m) ∧
      (∀ n, ‖u n‖ ≤ ‖f‖) ∧ Tendsto u atTop (𝓝 f) := by
  letI : MeasurableSpace Ω := mΩ
  let e : Set Ω := {ω | 0 < a.1 ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const a.1.measurable
  have hfilter : ae ((anchorMeasure μ p a.1).restrict e) = ae (μ.restrict e) :=
    ae_anchorMeasure_restrict_pos p.measurable_toFun a.1.measurable p.one_le
  have htrace : ∀ᵐ ω ∂μ.restrict e, r ω = f.1 ω / a.1 ω := by
    rw [← hfilter]
    exact ae_restrict_of_ae hratio
  have hproduct : ∀ᵐ ω ∂μ, f.1 ω = a.1 ω * r ω := by
    filter_upwards [ha, mem_principalBand_iff_ae_vanishes.mp hf,
      (ae_restrict_iff' he).mp htrace] with ω haω hfω hω
    by_cases hpos : 0 < a.1 ω
    · rw [hω hpos, mul_div_cancel₀ _ hpos.ne']
    · have hzero := (le_of_not_gt hpos).antisymm haω
      rw [hzero, zero_mul]
      exact hfω hzero
  let s (n : ℕ) : Set Ω := {ω | |r ω| ≤ (n : ℝ)}
  have hsm (n : ℕ) : MeasurableSet[m] (s n) := by
    letI : MeasurableSpace Ω := m
    exact measurableSet_le (continuous_abs.measurable.comp hr) measurable_const
  have hs (n : ℕ) : MeasurableSet (s n) := hm _ (hsm n)
  let u (n : ℕ) := Exponent.Space.indicatorPart p f (s n) (hs n)
  refine ⟨u, ?_, fun n => norm_indicatorPart_le f (hs n), ?_⟩
  · intro n
    have hmeas : Measurable[m] ((s n).indicator r) := by
      letI : MeasurableSpace Ω := m
      exact hr.indicator (hsm n)
    refine ⟨(s n).indicator r, hmeas, ⟨n, ?_⟩, ?_⟩
    · intro ω
      by_cases hmem : ω ∈ s n
      · rwa [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem, abs_zero]
        positivity
    · filter_upwards [hproduct, aeIndicator_coeFn (s n) (hs n) f.1] with ω hfω hω
      change aeIndicator (s n) (hs n) f.1 ω = a.1 ω * (s n).indicator r ω
      rw [hω]
      by_cases hmem : ω ∈ s n
      · simpa only [indicator_of_mem hmem] using hfω
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
  · have hanti : Antitone (fun n => (s n)ᶜ) := by
      intro n k hnk ω hω hmem
      apply hω
      change |r ω| ≤ (k : ℝ)
      exact (show |r ω| ≤ (n : ℝ) from hmem).trans (Nat.cast_le.mpr hnk)
    have hempty : (⋂ n, (s n)ᶜ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨n, hn⟩ := exists_nat_ge |r ω|
      exact (mem_iInter.mp hω n) hn
    have hlim := tendsto_indicatorPart_of_antitone f (fun n => (hs n).compl) hanti hempty
    have hsub : (fun n => f - Exponent.Space.indicatorPart p f (s n)ᶜ (hs n).compl) = u := by
      funext n
      exact (eq_sub_of_add_eq (Exponent.Space.indicatorPart_add_compl p f (s n) (hs n))).symm
    rw [← hsub]
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim

/-- The norm closure of the bounded multiples consists exactly of the
supported vectors with conditioning-measurable ratios modulo the anchor weight. -/
theorem mem_closure_boundedAnchorMultiples_iff {a f : p.Space μ} {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (ha : ∀ᵐ ω ∂μ, 0 ≤ a.1 ω) :
    f ∈ closure (boundedAnchorMultiples (mΩ := mΩ) a m) ↔
      f ∈ principalBand a ∧ ∃ r : Ω → ℝ, Measurable[m] r ∧
        r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω := by
  letI : MeasurableSpace Ω := mΩ
  have hband : boundedAnchorMultiples a m ⊆ principalBand a := by
    rintro g ⟨r, -, -, hprod⟩
    apply mem_principalBand_iff_ae_vanishes.mpr
    filter_upwards [hprod] with ω hω hzero
    rw [hω, hzero, zero_mul]
  constructor
  · intro hf
    refine ⟨closure_minimal hband (isClosed_principalBand a) hf, ?_⟩
    obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hf
    apply exists_measurable_anchorRatio_of_tendsto a hlim
    intro n
    obtain ⟨r, hr, -, hprod⟩ := hg n
    have hpos : ∀ᵐ ω ∂anchorMeasure μ p a.1, a.1 ω ≠ 0 := by
      rw [anchorMeasure,
        ae_withDensity_iff (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)]
      exact Eventually.of_forall fun ω hw haz => hw (by
        simp [variablePower, haz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))])
    refine ⟨r, hr, ?_⟩
    filter_upwards [hpos, (withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_eq hprod]
      with ω hω hgω
    rw [hgω, mul_comm, mul_div_cancel_right₀ _ hω]
  · rintro ⟨hf, r, hr, hratio⟩
    obtain ⟨u, hu, -, hlim⟩ := exists_tendsto_boundedAnchorMultiples hm ha hf hr hratio
    exact mem_closure_iff_seq_limit.mpr ⟨u, hu, hlim⟩

end ConditionalKernelsNondividing
