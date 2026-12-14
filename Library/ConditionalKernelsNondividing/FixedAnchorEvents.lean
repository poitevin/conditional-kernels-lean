import ConditionalKernelsNondividing.AnchoredRatioCuts

/-! Fixed anchor components form a conditioning σ-algebra. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- For a nonnegative anchor, the indicator of a countable union is the
supremum of the individual indicator parts. -/
theorem isLUB_indicatorPart_iUnion (a : p.Space μ) (ha : 0 ≤ a)
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n)) :
    IsLUB (range fun n => Exponent.Space.indicatorPart p a (s n) (hs n))
      (Exponent.Space.indicatorPart p a (⋃ n, s n) (MeasurableSet.iUnion hs)) := by
  let S := ⋃ n, s n
  have hS : MeasurableSet S := MeasurableSet.iUnion hs
  let f (n : ℕ) := Exponent.Space.indicatorPart p a (s n) (hs n)
  let g := Exponent.Space.indicatorPart p a S hS
  change IsLUB (range f) g
  constructor
  · rintro _ ⟨n, rfl⟩
    apply AEEqFun.coeFn_le.mp
    filter_upwards [ae_nonneg_of_nakano_nonneg ha, aeIndicator_coeFn (s n) (hs n) a.1,
      aeIndicator_coeFn S hS a.1] with ω haω hfω hgω
    change (f n).1 ω ≤ g.1 ω
    change (f n).1 ω = _ at hfω
    change g.1 ω = _ at hgω
    rw [hfω, hgω]
    by_cases hn : ω ∈ s n
    · rw [indicator_of_mem hn, indicator_of_mem (mem_iUnion.mpr ⟨n, hn⟩ : ω ∈ S)]
    · rw [indicator_of_notMem hn]
      by_cases hmem : ω ∈ S
      · rw [indicator_of_mem hmem]
        exact haω
      · rw [indicator_of_notMem hmem]
  · intro y hy
    have hy0 : 0 ≤ y :=
      (show 0 ≤ f 0 from Exponent.Space.indicatorPart_nonneg p ha (s 0) (hs 0)).trans
        (hy (mem_range_self 0))
    have hbound : ∀ n, ∀ᵐ ω ∂μ, ω ∈ s n → a.1 ω ≤ y.1 ω := by
      intro n
      have h := AEEqFun.coeFn_le.mpr (show (f n).1 ≤ y.1 from hy (mem_range_self n))
      filter_upwards [h, aeIndicator_coeFn (s n) (hs n) a.1] with ω hω hfω hn
      change (f n).1 ω = _ at hfω
      rw [hfω, indicator_of_mem hn] at hω
      exact hω
    apply AEEqFun.coeFn_le.mp
    filter_upwards [ae_all_iff.mpr hbound, ae_nonneg_of_nakano_nonneg hy0,
      aeIndicator_coeFn S hS a.1] with ω hω hyω hgω
    change g.1 ω ≤ y.1 ω
    change g.1 ω = _ at hgω
    rw [hgω]
    by_cases hmem : ω ∈ S
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      rw [indicator_of_mem hmem]
      exact hω n hn
    · rw [indicator_of_notMem hmem]
      exact hyω

theorem nakanoIsometry_map_le_iff (J : LatticeLinearIsometry (p.Space μ) (p.Space μ))
    {x y : p.Space μ} : J x ≤ J y ↔ x ≤ y := by
  rw [← inf_eq_left, ← J.map_inf, J.toLinearIsometry.injective.eq_iff, inf_eq_left]

private theorem indicatorPart_empty (a : p.Space μ) :
    Exponent.Space.indicatorPart p a ∅ MeasurableSet.empty = 0 := by
  apply Subtype.ext
  apply AEEqFun.ext
  exact (aeIndicator_coeFn ∅ MeasurableSet.empty a.1).trans
    (by simpa only [indicator_empty] using
      (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)).symm)

/-- Measurable target events whose two pullbacks give anchor components
transported by the onto lattice-linear isometry. -/
@[implicit_reducible] noncomputable def transportedAnchorEvents
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ))
    (hJ : Function.Surjective J) (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a)
    {Z : Type*} [MeasurableSpace Z] {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSpace Z where
  MeasurableSet' s := ∃ hs : MeasurableSet s,
    J (Exponent.Space.indicatorPart p a (f ⁻¹' s) (hf hs)) =
      Exponent.Space.indicatorPart p a (g ⁻¹' s) (hg hs)
  measurableSet_empty := by
    exact ⟨MeasurableSet.empty, by simp only [preimage_empty, indicatorPart_empty, J.map_zero]⟩
  measurableSet_compl s := by
    rintro ⟨hs, hfix⟩
    refine ⟨hs.compl, ?_⟩
    have hleft := congrArg (fun x : p.Space μ => J x)
      (Exponent.Space.indicatorPart_add_compl p a (f ⁻¹' s) (hf hs))
    change J (Exponent.Space.indicatorPart p a (f ⁻¹' s) (hf hs) +
      Exponent.Space.indicatorPart p a (f ⁻¹' sᶜ) (hf hs.compl)) = J a at hleft
    rw [J.map_add, hfix, hJa] at hleft
    exact add_left_cancel (hleft.trans (Exponent.Space.indicatorPart_add_compl p a (g ⁻¹' s) (hg hs)).symm)
  measurableSet_iUnion s hs := by
    choose ht hfix using hs
    have hleft : IsLUB (range fun n => Exponent.Space.indicatorPart p a (f ⁻¹' s n) (hf (ht n)))
        (Exponent.Space.indicatorPart p a (f ⁻¹' ⋃ n, s n) (hf (MeasurableSet.iUnion ht))) := by
      simpa only [preimage_iUnion] using
        isLUB_indicatorPart_iUnion a ha (fun n => f ⁻¹' s n) (fun n => hf (ht n))
    have hright : IsLUB (range fun n => Exponent.Space.indicatorPart p a (g ⁻¹' s n) (hg (ht n)))
        (Exponent.Space.indicatorPart p a (g ⁻¹' ⋃ n, s n) (hg (MeasurableSet.iUnion ht))) := by
      simpa only [preimage_iUnion] using
        isLUB_indicatorPart_iUnion a ha (fun n => g ⁻¹' s n) (fun n => hg (ht n))
    refine ⟨MeasurableSet.iUnion ht, ?_⟩
    let e : p.Space μ ≃o p.Space μ :=
      { Equiv.ofBijective J ⟨J.toLinearIsometry.injective, hJ⟩ with
        map_rel_iff' := nakanoIsometry_map_le_iff J }
    have hmap := e.isLUB_image'.mpr hleft
    rw [← range_comp e] at hmap
    have hseq : (e ∘ fun n => Exponent.Space.indicatorPart p a (f ⁻¹' s n) (hf (ht n))) =
        fun n => Exponent.Space.indicatorPart p a (g ⁻¹' s n) (hg (ht n)) :=
      funext hfix
    rw [hseq] at hmap
    exact hmap.unique hright

/-- The ambient measurable events whose indicator parts of a fixed anchor
are fixed by the same onto lattice-linear isometry. -/
@[implicit_reducible] noncomputable def fixedAnchorEvents
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ))
    (hJ : Function.Surjective J) (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a) :
    MeasurableSpace Ω :=
  transportedAnchorEvents J hJ a ha hJa measurable_id measurable_id

/-- The positive support of the anchor belongs to its fixed σ-algebra. -/
theorem measurableSet_posSupport_fixedAnchorEvents
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ)) (hJ : Function.Surjective J)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a) :
    MeasurableSet[fixedAnchorEvents J hJ a ha hJa] {ω | 0 < a.1 ω} := by
  let e : Set Ω := {ω | 0 < a.1 ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const a.1.measurable
  refine ⟨he, ?_⟩
  have ha' : Exponent.Space.indicatorPart p a e he = a := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [ae_nonneg_of_nakano_nonneg ha, aeIndicator_coeFn e he a.1] with ω h₀ hω
    change aeIndicator e he a.1 ω = a.1 ω
    rw [hω]
    by_cases hpos : ω ∈ e
    · rw [indicator_of_mem hpos]
    · rw [indicator_of_notMem hpos]
      exact le_antisymm h₀ (le_of_not_gt hpos)
  change J (Exponent.Space.indicatorPart p a e he) = Exponent.Space.indicatorPart p a e he
  rw [ha', hJa]

/-- The conditioning algebra is fixed on the anchor if the isometry fixes
the anchor, the parameters, and the supported exponent as a scalar on
the σ-algebra of fixed anchor parts. -/
theorem anchorConditioning_le_fixedAnchorEvents {ι : Type*}
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ)) (hJ : Function.Surjective J)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a)
    (b : ι → p.Space μ) (hJb : ∀ i, J (b i) = b i)
    (hp : Measurable[fixedAnchorEvents J hJ a ha hJa] ({ω | 0 < a.1 ω}.indicator p)) :
    anchorConditioning a.1 p (fun i ω => (b i).1 ω) ≤ fixedAnchorEvents J hJ a ha hJa := by
  apply anchorConditioning_le_iff.mpr
  refine ⟨measurableSet_posSupport_fixedAnchorEvents J hJ a ha hJa, hp, ?_⟩
  intro i
  have hcuts (c : ℝ) : MeasurableSet[fixedAnchorEvents J hJ a ha hJa]
      {ω | c < (b i).1 ω / a.1 ω} := by
    refine ⟨measurableSet_lt measurable_const ((b i).1.measurable.div a.1.measurable), ?_⟩
    change J (anchorRatioCut a (b i) c) = anchorRatioCut a (b i) c
    rw [map_anchorRatioCut J a (b i) c ha, hJa, hJb i]
  letI : MeasurableSpace Ω := fixedAnchorEvents J hJ a ha hJa
  exact measurable_of_Ioi hcuts

/-- An anchored vector is fixed when its ratio is measurable over the
σ-algebra of fixed anchor components, modulo the anchor weight. -/
theorem map_eq_of_measurable_anchorRatio
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ)) (hJ : Function.Surjective J)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a) {f : p.Space μ}
    (hf : f ∈ principalBand a) {r : Ω → ℝ}
    (hr : Measurable[fixedAnchorEvents J hJ a ha hJa] r)
    (hratio : r =ᵐ[anchorMeasure μ p a.1] fun ω => f.1 ω / a.1 ω) : J f = f := by
  have hdisjoint (x y : p.Space μ) : LatticeDisjoint (J x) (J y) ↔ LatticeDisjoint x y := by
    unfold LatticeDisjoint
    rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, ← J.map_zero,
      J.toLinearIsometry.injective.eq_iff, J.map_zero]
  have hfJ : J f ∈ principalBand a := by
    apply mem_principalBand_iff.mpr
    intro z hz
    obtain ⟨y, rfl⟩ := hJ z
    apply (hdisjoint f y).mpr
    apply mem_principalBand_iff.mp hf y
    rw [← hdisjoint y a, hJa]
    exact hz
  let e : Set Ω := {ω | 0 < a.1 ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const a.1.measurable
  have heq := ae_anchorMeasure_restrict_pos (μ := μ)
    p.measurable_toFun a.1.measurable p.one_le
  have htrace : ∀ᵐ ω ∂μ.restrict e, r ω = f.1 ω / a.1 ω := by
    rw [← heq]
    exact ae_restrict_of_ae hratio
  apply eq_of_anchorRatioCuts_eq hfJ hf
  intro c
  let s : Set Ω := {ω | (c : ℝ) < r ω}
  let t : Set Ω := {ω | (c : ℝ) < f.1 ω / a.1 ω}
  have hsfix : MeasurableSet[fixedAnchorEvents J hJ a ha hJa] s := by
    letI : MeasurableSpace Ω := fixedAnchorEvents J hJ a ha hJa
    exact measurableSet_lt measurable_const hr
  obtain ⟨hs, hfix⟩ := hsfix
  change J (Exponent.Space.indicatorPart p a s hs) = Exponent.Space.indicatorPart p a s hs at hfix
  have ht : MeasurableSet t := measurableSet_lt measurable_const (f.1.measurable.div a.1.measurable)
  have hcut : anchorRatioCut a f c = Exponent.Space.indicatorPart p a s hs := by
    apply Subtype.ext
    apply AEEqFun.ext
    change (aeIndicator t ht a.1 : Ω → ℝ) =ᵐ[μ] aeIndicator s hs a.1
    filter_upwards [ae_nonneg_of_nakano_nonneg ha, (ae_restrict_iff' he).mp htrace,
      aeIndicator_coeFn t ht a.1, aeIndicator_coeFn s hs a.1] with ω haω hω htω hsω
    rw [htω, hsω]
    by_cases hpos : ω ∈ e
    · have hmem : ω ∈ t ↔ ω ∈ s := by
        change (c : ℝ) < f.1 ω / a.1 ω ↔ (c : ℝ) < r ω
        rw [hω hpos]
      by_cases h : ω ∈ t
      · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hmem.mpr h)]
    · have hz : a.1 ω = 0 := (le_of_not_gt hpos).antisymm haω
      simp [Set.indicator_apply, hz]
  calc
    anchorRatioCut a (J f) c = J (anchorRatioCut a f c) := by
      rw [map_anchorRatioCut J a f c ha, hJa]
    _ = anchorRatioCut a f c := by rw [hcut, hfix]

end ConditionalKernelsNondividing
