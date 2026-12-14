import ConditionalKernelsNondividing.AnchoredKernelInvariance

/-! Transport of components and joint ratio events along Nakano embeddings. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped Topology

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- The anchor component of the empty event is zero. -/
theorem indicatorPart_empty_eq_zero (a : p.Space μ) :
    Exponent.Space.indicatorPart p a ∅ MeasurableSet.empty = 0 := by
  apply Subtype.ext
  apply AEEqFun.ext
  exact (aeIndicator_coeFn ∅ MeasurableSet.empty a.1).trans
    (by simpa only [indicator_empty] using
      (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)).symm)

private theorem indicatorPart_union_eq_sup (a : p.Space μ) (ha : 0 ≤ a)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Exponent.Space.indicatorPart p a (s ∪ t) (hs.union ht) =
      Exponent.Space.indicatorPart p a s hs ⊔ Exponent.Space.indicatorPart p a t ht := by
  apply Subtype.ext
  apply AEEqFun.ext
  change (aeIndicator (s ∪ t) (hs.union ht) a.1 : Ω → ℝ) =ᵐ[μ]
    (aeIndicator s hs a.1 ⊔ aeIndicator t ht a.1 : Ω →ₘ[μ] ℝ)
  filter_upwards [ae_nonneg_of_nakano_nonneg ha, aeIndicator_coeFn (s ∪ t) (hs.union ht) a.1,
    aeIndicator_coeFn s hs a.1, aeIndicator_coeFn t ht a.1,
    AEEqFun.coeFn_sup (aeIndicator s hs a.1) (aeIndicator t ht a.1)]
    with ω hω hst hₛ hₜ hsup
  rw [hst, hsup]
  change (s ∪ t).indicator (a.1 : Ω → ℝ) ω =
    max (aeIndicator s hs a.1 ω) (aeIndicator t ht a.1 ω)
  rw [hₛ, hₜ]
  by_cases hmemS : ω ∈ s <;> by_cases hmemT : ω ∈ t <;> simp [hmemS, hmemT, hω]

private theorem nakanoIsometry_map_le {J : LatticeLinearIsometry (p.Space μ) (q.Space ν)}
    {a b : p.Space μ} (h : a ≤ b) : J a ≤ J b := by
  apply inf_eq_left.mp
  rw [← J.map_inf, inf_eq_left.mpr h]

/-- A lattice-linear isometry preserves nonnegativity in the Nakano space. -/
theorem nakanoIsometry_map_nonneg {J : LatticeLinearIsometry (p.Space μ) (q.Space ν)}
    {x : p.Space μ} (hx : 0 ≤ x) : 0 ≤ J x := by
  simpa only [J.map_zero] using nakanoIsometry_map_le (J := J) hx

/-- Restricting a nonnegative vector to the positive support of another
vector commutes with a lattice-linear Nakano isometry. -/
theorem map_indicatorPart_posSupport_of_nonneg
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a f : p.Space μ) (hf : 0 ≤ f) :
    J (Exponent.Space.indicatorPart p f {ω | 0 < a.1 ω}
      (measurableSet_lt measurable_const a.1.measurable)) =
      Exponent.Space.indicatorPart q (J f) {y | 0 < (J a).1 y}
        (measurableSet_lt measurable_const (J a).1.measurable) := by
  have hL := J.toLinearIsometry.isometry.continuous.continuousAt.tendsto.comp
    (tendsto_positiveCut f a hf)
  apply tendsto_nhds_unique _ (tendsto_positiveCut (J f) (J a) (nakanoIsometry_map_nonneg hf))
  refine hL.congr fun n => ?_
  simp only [Function.comp_apply, J.map_inf, J.map_smul, J.map_sup, J.map_zero]

/-- The image of a vector in a nonnegative anchor's principal band belongs
to the principal band of the image anchor. -/
theorem map_mem_principalBand (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    {a f : p.Space μ} (ha : 0 ≤ a) (hf : f ∈ principalBand a) : J f ∈ principalBand (J a) := by
  let s : Set Ω := {ω | 0 < a.1 ω}
  have hs : MeasurableSet s := measurableSet_lt measurable_const a.1.measurable
  have hind : Exponent.Space.indicatorPart p |f| s hs = |f| := by
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [aeIndicator_coeFn s hs (|f| : p.Space μ).1,
      AEEqFun.coeFn_abs f.1, ae_nonneg_of_nakano_nonneg ha,
      mem_principalBand_iff_ae_vanishes.mp hf] with ω hc habs haω hfω
    change aeIndicator s hs |f.1| ω = (|f.1| : Ω →ₘ[μ] ℝ) ω
    change aeIndicator s hs |f.1| ω = s.indicator (|f.1| : Ω →ₘ[μ] ℝ) ω at hc
    rw [hc]
    by_cases hω : ω ∈ s
    · rw [indicator_of_mem hω]
    · have hz : a.1 ω = 0 := le_antisymm (le_of_not_gt hω) haω
      rw [indicator_of_notMem hω, habs, hfω hz, abs_zero]
  have hmap := map_indicatorPart_posSupport_of_nonneg J a |f| (abs_nonneg f)
  change J (Exponent.Space.indicatorPart p |f| s hs) = _ at hmap
  rw [hind, J.map_latticeAbs] at hmap
  let t : Set Y := {y | 0 < (J a).1 y}
  have ht : MeasurableSet t := measurableSet_lt measurable_const (J a).1.measurable
  have hcoe := aeIndicator_coeFn t ht (|(J f)| : q.Space ν).1
  change ((Exponent.Space.indicatorPart q |J f| t ht).1 : Y → ℝ) =ᵐ[ν] _ at hcoe
  rw [← hmap] at hcoe
  apply mem_principalBand_iff_ae_vanishes.mpr
  filter_upwards [hcoe, AEEqFun.coeFn_abs (J f).1] with y hy habs hzero
  have hn : y ∉ t := by
    change ¬ 0 < (J a).1 y
    rw [hzero]
    exact lt_irrefl _
  rw [indicator_of_notMem hn] at hy
  change (|(J f).1| : Y →ₘ[ν] ℝ) y = 0 at hy
  exact abs_eq_zero.mp (habs.symm.trans hy)

/-- A component cut from a nonnegative anchor is determined by its positive
support. -/
theorem indicatorPart_posSupport_eq_of_component {a c : p.Space μ}
    (hc : 0 ≤ c) (hca : c ≤ a) (hdisj : c ⊓ (a - c) = 0) :
    Exponent.Space.indicatorPart p a {ω | 0 < c.1 ω}
      (measurableSet_lt measurable_const c.1.measurable) = c := by
  let s : Set Ω := {ω | 0 < c.1 ω}
  have hs : MeasurableSet s := measurableSet_lt measurable_const c.1.measurable
  have hmin : (c.1 ⊓ (a.1 - c.1) : Ω →ₘ[μ] ℝ) = 0 := congrArg Subtype.val hdisj
  have hzero : (fun ω => min (c.1 ω) (a.1 ω - c.1 ω)) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [AEEqFun.coeFn_inf c.1 (a.1 - c.1), AEEqFun.coeFn_sub a.1 c.1,
      AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hinf hsub hz
    have hω := congrArg (fun f : Ω →ₘ[μ] ℝ => f ω) hmin
    change (c.1 ⊓ (a.1 - c.1) : Ω →ₘ[μ] ℝ) ω = (0 : Ω →ₘ[μ] ℝ) ω at hω
    rw [hinf, hsub, hz, Pi.sub_apply, Pi.zero_apply] at hω
    exact hω
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn s hs a.1, hzero, ae_nonneg_of_nakano_nonneg hc,
    AEEqFun.coeFn_le.mpr (show c.1 ≤ a.1 from hca)] with ω hind hminω hcω hle
  change aeIndicator s hs a.1 ω = c.1 ω
  rw [hind]
  by_cases hpos : 0 < c.1 ω
  · rw [indicator_of_mem (show ω ∈ s from hpos)]
    have hdiff : a.1 ω - c.1 ω = 0 := by
      by_contra hf
      have hfpos := lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm hf)
      exact (lt_min hpos hfpos).ne hminω.symm
    exact sub_eq_zero.mp hdiff
  · rw [indicator_of_notMem (show ω ∉ s from hpos)]
    exact (le_antisymm (le_of_not_gt hpos) hcω).symm

/-- The target event represented by an embedded anchor component. -/
def anchorComponentImage (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (a : p.Space μ) (s : Set Ω) (hs : MeasurableSet s) : Set Y :=
  {y | 0 < (J (Exponent.Space.indicatorPart p a s hs)).1 y}

theorem measurableSet_anchorComponentImage (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (a : p.Space μ) (s : Set Ω) (hs : MeasurableSet s) :
    MeasurableSet (anchorComponentImage J a s hs) :=
  measurableSet_lt measurable_const (J (Exponent.Space.indicatorPart p a s hs)).1.measurable

/-- An embedding takes a component of the anchor to the corresponding
component of its image anchor. -/
theorem map_indicatorPart_anchorComponentImage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (s : Set Ω) (hs : MeasurableSet s) :
    J (Exponent.Space.indicatorPart p a s hs) =
      Exponent.Space.indicatorPart q (J a) (anchorComponentImage J a s hs)
        (measurableSet_anchorComponentImage J a s hs) := by
  let c := Exponent.Space.indicatorPart p a s hs
  have hc : 0 ≤ c := Exponent.Space.indicatorPart_nonneg p ha s hs
  have hca : c ≤ a := Exponent.Space.indicatorPart_le p ha s hs
  have hsplit := Exponent.Space.indicatorPart_add_compl p a s hs
  have hcomp : a - c = Exponent.Space.indicatorPart p a sᶜ hs.compl :=
    sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hsplit.symm)
  have hdisj : c ⊓ (a - c) = 0 := by
    rw [hcomp]
    simpa only [c, abs_of_nonneg ha] using Exponent.Space.indicatorPart_abs_inf_compl_eq_zero p a s hs
  symm
  apply indicatorPart_posSupport_eq_of_component (nakanoIsometry_map_nonneg hc)
    (nakanoIsometry_map_le hca)
  rw [← J.map_sub, ← J.map_inf, hdisj, J.map_zero]

/-- Modular-preserving embeddings preserve the anchored weight of each
component. -/
theorem anchorMeasure_anchorComponentImage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) (s : Set Ω) (hs : MeasurableSet s) :
    anchorMeasure ν q (J a).1 (anchorComponentImage J a s hs) = anchorMeasure μ p a.1 s := by
  have h := hmod (Exponent.Space.indicatorPart p a s hs)
  rw [map_indicatorPart_anchorComponentImage J a ha s hs, Exponent.Space.coe_indicatorPart,
    Exponent.Space.coe_indicatorPart, q.modular_indicatorPart, p.modular_indicatorPart] at h
  exact h

/-- Two events give the same anchor component exactly when they agree
almost everywhere for the anchor weight. -/
theorem indicatorPart_eq_iff_ae_anchorMeasure (a : p.Space μ)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Exponent.Space.indicatorPart p a s hs = Exponent.Space.indicatorPart p a t ht ↔
      s =ᵐ[anchorMeasure μ p a.1] t := by
  have hd := variablePower_measurable p.measurable_toFun a.1.measurable p.one_le
  have hd0 (ω : Ω) (hz : a.1 ω = 0) : variablePower p a.1 ω = 0 := by
    simp [variablePower, hz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]
  have hdpos (ω : Ω) (hz : a.1 ω ≠ 0) : variablePower p a.1 ω ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)) (p.nonneg ω)).ne'
  change Exponent.Space.indicatorPart p a s hs = Exponent.Space.indicatorPart p a t ht ↔
    (∀ᵐ ω ∂μ.withDensity (variablePower p a.1), (ω ∈ s) = (ω ∈ t))
  rw [ae_withDensity_iff hd]
  constructor
  · intro h
    have hval : aeIndicator s hs a.1 = aeIndicator t ht a.1 := congrArg Subtype.val h
    have htcoe := aeIndicator_coeFn t ht a.1
    rw [← hval] at htcoe
    have heq := (aeIndicator_coeFn s hs a.1).symm.trans htcoe
    filter_upwards [heq] with ω hω hnonzero
    have hne : a.1 ω ≠ 0 := fun hz => hnonzero (hd0 ω hz)
    by_cases hₛ : ω ∈ s <;> by_cases hₜ : ω ∈ t
    · simp [hₛ, hₜ]
    · exact (hne (by simpa only [indicator_of_mem hₛ, indicator_of_notMem hₜ] using hω)).elim
    · exact (hne (by simpa only [indicator_of_notMem hₛ, indicator_of_mem hₜ] using hω.symm)).elim
    · simp [hₛ, hₜ]
  · intro h
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [h, aeIndicator_coeFn s hs a.1, aeIndicator_coeFn t ht a.1] with ω hω hₛ hₜ
    change aeIndicator s hs a.1 ω = aeIndicator t ht a.1 ω
    rw [hₛ, hₜ]
    by_cases hz : a.1 ω = 0
    · by_cases hsω : ω ∈ s <;> by_cases htω : ω ∈ t <;> simp [hsω, htω, hz]
    · have hmem : ω ∈ s ↔ ω ∈ t := Iff.of_eq (hω (hdpos ω hz))
      by_cases hsω : ω ∈ s
      · rw [indicator_of_mem hsω, indicator_of_mem (hmem.mp hsω)]
      · rw [indicator_of_notMem hsω, indicator_of_notMem (mt hmem.mpr hsω)]

/-- The image-component map identifies two source events only when they
were already equal modulo the source anchor weight. -/
theorem anchorComponentImage_ae_eq_iff
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    anchorComponentImage J a s hs =ᵐ[anchorMeasure ν q (J a).1] anchorComponentImage J a t ht ↔
      s =ᵐ[anchorMeasure μ p a.1] t := by
  rw [← indicatorPart_eq_iff_ae_anchorMeasure (J a) (measurableSet_anchorComponentImage J a s hs)
      (measurableSet_anchorComponentImage J a t ht),
    ← map_indicatorPart_anchorComponentImage J a ha s hs,
    ← map_indicatorPart_anchorComponentImage J a ha t ht,
    J.toLinearIsometry.injective.eq_iff, indicatorPart_eq_iff_ae_anchorMeasure a hs ht]

/-- Countable unions of corresponding anchor events still correspond under
a lattice-linear isometry. The finite unions converge in both spaces. -/
theorem map_indicatorPart_iUnion
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (s : ℕ → Set Ω) (t : ℕ → Set Y)
    (hs : ∀ i, MeasurableSet (s i)) (ht : ∀ i, MeasurableSet (t i))
    (h : ∀ i, J (Exponent.Space.indicatorPart p a (s i) (hs i)) =
      Exponent.Space.indicatorPart q (J a) (t i) (ht i)) :
    J (Exponent.Space.indicatorPart p a (⋃ i, s i) (MeasurableSet.iUnion hs)) =
      Exponent.Space.indicatorPart q (J a) (⋃ i, t i) (MeasurableSet.iUnion ht) := by
  have hJa : 0 ≤ J a := nakanoIsometry_map_nonneg ha
  have hs' (n : ℕ) : MeasurableSet (⋃ k < n, s k) :=
    MeasurableSet.biUnion (Set.to_countable _) fun k _ => hs k
  have ht' (n : ℕ) : MeasurableSet (⋃ k < n, t k) :=
    MeasurableSet.biUnion (Set.to_countable _) fun k _ => ht k
  have hfin (n : ℕ) : J (Exponent.Space.indicatorPart p a (⋃ k < n, s k) (hs' n)) =
      Exponent.Space.indicatorPart q (J a) (⋃ k < n, t k) (ht' n) := by
    induction n with
    | zero =>
      have hs0 : (⋃ k < 0, s k) = ∅ := by simp
      have ht0 : (⋃ k < 0, t k) = ∅ := by simp
      simp only [hs0, ht0, indicatorPart_empty_eq_zero, J.map_zero]
    | succ n ih =>
      simp only [biUnion_lt_succ]
      rw [indicatorPart_union_eq_sup a ha (hs' n) (hs n),
        indicatorPart_union_eq_sup (J a) hJa (ht' n) (ht n),
        J.map_sup, ih, h n]
  have hlim := J.toLinearIsometry.continuous.continuousAt.tendsto.comp
    (tendsto_indicatorPart_prefixUnion a hs)
  exact tendsto_nhds_unique (hlim.congr hfin) (tendsto_indicatorPart_prefixUnion (J a) ht)

/-- The image-component map preserves countable unions modulo the
image-anchor weight. -/
theorem anchorComponentImage_iUnion_ae_eq
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (s : ℕ → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    anchorComponentImage J a (⋃ i, s i) (MeasurableSet.iUnion hs) =ᵐ[anchorMeasure ν q (J a).1]
      ⋃ i, anchorComponentImage J a (s i) (hs i) := by
  have ht (i : ℕ) := measurableSet_anchorComponentImage J a (s i) (hs i)
  apply (indicatorPart_eq_iff_ae_anchorMeasure (J a)
    (measurableSet_anchorComponentImage J a _ (MeasurableSet.iUnion hs)) (MeasurableSet.iUnion ht)).mp
  rw [← map_indicatorPart_anchorComponentImage J a ha]
  exact map_indicatorPart_iUnion J a ha s (fun i => anchorComponentImage J a (s i) (hs i)) hs ht
    (fun i => map_indicatorPart_anchorComponentImage J a ha (s i) (hs i))

/-- Borel events whose two preimages represent corresponding anchor
components. Countable closure requires only continuity of the embedding. -/
@[implicit_reducible] def anchorEventTransport
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {Z : Type*} [MeasurableSpace Z] {f : Ω → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSpace Z where
  MeasurableSet' s := ∃ hs : MeasurableSet s,
    J (Exponent.Space.indicatorPart p a (f ⁻¹' s) (hf hs)) =
      Exponent.Space.indicatorPart q (J a) (g ⁻¹' s) (hg hs)
  measurableSet_empty := by
    exact ⟨MeasurableSet.empty, by simp only [preimage_empty, indicatorPart_empty_eq_zero, J.map_zero]⟩
  measurableSet_compl s := by
    rintro ⟨hs, h⟩
    refine ⟨hs.compl, ?_⟩
    have hleft := congrArg (fun x : p.Space μ => J x)
      (Exponent.Space.indicatorPart_add_compl p a (f ⁻¹' s) (hf hs))
    change J (Exponent.Space.indicatorPart p a (f ⁻¹' s) (hf hs) +
      Exponent.Space.indicatorPart p a (f ⁻¹' sᶜ) (hf hs.compl)) = J a at hleft
    rw [J.map_add, h] at hleft
    exact add_left_cancel (hleft.trans
      (Exponent.Space.indicatorPart_add_compl q (J a) (g ⁻¹' s) (hg hs)).symm)
  measurableSet_iUnion s hs := by
    choose ht h using hs
    refine ⟨MeasurableSet.iUnion ht, ?_⟩
    simpa only [preimage_iUnion] using
      map_indicatorPart_iUnion J a ha (fun i => f ⁻¹' s i) (fun i => g ⁻¹' s i)
        (fun i => hf (ht i)) (fun i => hg (ht i)) h

/-- The normalized tuple is measurable in the ambient presentation. -/
theorem measurable_anchoredRatios {n : ℕ} (a : p.Space μ) (u : Fin n → p.Space μ) :
    Measurable (anchoredRatios a u) :=
  measurable_normalizeTuple a.1.measurable (measurable_pi_iff.mpr fun i => (u i).1.measurable)

/-- All joint Borel ratio cuts transport along an arbitrary lattice-linear
Nakano isometry. -/
theorem map_anchorPart_ratioPreimage_between
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {n : ℕ} (u : Fin n → p.Space μ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    J (Exponent.Space.indicatorPart p a (anchoredRatios a u ⁻¹' s) (measurable_anchoredRatios a u hs)) =
      Exponent.Space.indicatorPart q (J a) (anchoredRatios (J a) (J ∘ u) ⁻¹' s)
        (measurable_anchoredRatios (J a) (J ∘ u) hs) := by
  let t := anchorEventTransport J a ha (measurable_anchoredRatios a u)
    (measurable_anchoredRatios (J a) (J ∘ u))
  have hcut (i : Fin n) (r : ℝ) : MeasurableSet[t] {z | r < z i} := by
    refine ⟨(measurable_pi_apply i) measurableSet_Ioi, ?_⟩
    exact map_anchorRatioCut J a (u i) r ha
  have hid : @Measurable (Fin n → ℝ) (Fin n → ℝ) t MeasurableSpace.pi id := by
    apply measurable_pi_iff.mpr
    intro i
    letI : MeasurableSpace (Fin n → ℝ) := t
    exact measurable_of_Ioi (hcut i)
  obtain ⟨_, h⟩ := hid hs
  exact h

/-- Modular-preserving embeddings preserve the full joint law of normalized
ratios for the respective anchor weights. -/
theorem map_anchoredRatios_eq_of_isometry
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) {n : ℕ} (u : Fin n → p.Space μ) :
    (anchorMeasure ν q (J a).1).map (anchoredRatios (J a) (J ∘ u)) =
      (anchorMeasure μ p a.1).map (anchoredRatios a u) := by
  ext s hs
  rw [Measure.map_apply (measurable_anchoredRatios (J a) (J ∘ u)) hs,
    Measure.map_apply (measurable_anchoredRatios a u) hs]
  have h := hmod (Exponent.Space.indicatorPart p a (anchoredRatios a u ⁻¹' s)
    (measurable_anchoredRatios a u hs))
  rw [map_anchorPart_ratioPreimage_between J a ha u hs, Exponent.Space.coe_indicatorPart,
    Exponent.Space.coe_indicatorPart, q.modular_indicatorPart, p.modular_indicatorPart] at h
  exact h

/-- Transporting all the observable's events preserves its law restricted
to any source anchor component. -/
theorem map_restrict_eq_of_anchorEventTransport
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) {Z : Type*} [MeasurableSpace Z] {f : Ω → Z} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : (inferInstance : MeasurableSpace Z) ≤ anchorEventTransport J a ha hf hg)
    (c : Set Ω) (hc : MeasurableSet c) :
    ((anchorMeasure ν q (J a).1).restrict (anchorComponentImage J a c hc)).map g =
      ((anchorMeasure μ p a.1).restrict c).map f := by
  ext s hs
  obtain ⟨_, hpre⟩ := hfg s hs
  have hct := measurableSet_anchorComponentImage J a c hc
  rw [Measure.map_apply hg hs, Measure.map_apply hf hs,
    Measure.restrict_apply (hg hs), Measure.restrict_apply (hf hs)]
  have hmap :
      J (Exponent.Space.indicatorPart p a (f ⁻¹' s ∩ c) ((hf hs).inter hc)) =
        Exponent.Space.indicatorPart q (J a)
          (g ⁻¹' s ∩ anchorComponentImage J a c hc) ((hg hs).inter hct) := by
    rw [indicatorPart_inter_eq_inf a ha (hf hs) hc,
      indicatorPart_inter_eq_inf (J a) (nakanoIsometry_map_nonneg ha) (hg hs) hct,
      J.map_inf, hpre, map_indicatorPart_anchorComponentImage J a ha c hc]
  have h := hmod (Exponent.Space.indicatorPart p a (f ⁻¹' s ∩ c) ((hf hs).inter hc))
  rw [hmap, Exponent.Space.coe_indicatorPart, Exponent.Space.coe_indicatorPart,
    q.modular_indicatorPart, p.modular_indicatorPart] at h
  exact h

/-- The joint ratio law restricted to a source event is preserved on its
image component. This gives the rectangle identity with an arbitrary
conditioning event from the source anchor algebra. -/
theorem map_restrict_anchoredRatios_eq_of_isometry
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) {n : ℕ} (u : Fin n → p.Space μ)
    (c : Set Ω) (hc : MeasurableSet c) :
    ((anchorMeasure ν q (J a).1).restrict (anchorComponentImage J a c hc)).map
        (anchoredRatios (J a) (J ∘ u)) =
      ((anchorMeasure μ p a.1).restrict c).map (anchoredRatios a u) :=
  map_restrict_eq_of_anchorEventTransport J hmod a ha (measurable_anchoredRatios a u)
    (measurable_anchoredRatios (J a) (J ∘ u))
    (fun _ hs => ⟨hs, map_anchorPart_ratioPreimage_between J a ha u hs⟩) c hc

end ConditionalKernelsNondividing
