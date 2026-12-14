import ConditionalKernelsNondividing.AnchorChange
import ConditionalKernelsNondividing.EssentialUnions

/-! Essential unions and the traces of conditioning events on an anchor. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
  {p a : Ω → ℝ}

/-- On the positive support of an anchor, its restricted weight and the
restricted ambient measure have the same almost-everywhere filter. -/
theorem ae_anchorMeasure_restrict_pos
    (hp : Measurable[mΩ] p) (ha : Measurable[mΩ] a) (hp1 : ∀ ω, 1 ≤ p ω) :
    ae ((anchorMeasure μ p a).restrict {ω | 0 < a ω}) = ae (μ.restrict {ω | 0 < a ω}) := by
  letI : MeasurableSpace Ω := mΩ
  let e : Set Ω := {ω | 0 < a ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const ha
  have hpos : ∀ᵐ ω ∂μ.restrict e, 0 < a ω := ae_restrict_mem he
  change ae ((anchorMeasure μ p a).restrict e) = ae (μ.restrict e)
  rw [anchorMeasure, restrict_withDensity he]
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (absolutelyContinuous_anchorMeasure (μ := μ.restrict e) hp ha hp1 hpos).ae_le

/-- Every ambient essential union has a countable subfamily with the same
trace on a finite anchor support. No finiteness of the ambient measure is
required. -/
theorem exists_countable_essentialUnion_anchorTrace
    (hp : Measurable[mΩ] p) (ha : Measurable[mΩ] a) (hp1 : ∀ ω, 1 ≤ p ω)
    [IsFiniteMeasure (anchorMeasure μ p a)]
    {s : ι → Set Ω} (hs : ∀ i, MeasurableSet[mΩ] (s i))
    {u : Set Ω} (hu : IsEssentialUnion μ s u) :
    ∃ J : Set ι, J.Countable ∧
      (u ∩ {ω | 0 < a ω} : Set Ω) =ᵐ[μ] (⋃ i ∈ J, s i ∩ {ω | 0 < a ω} : Set Ω) := by
  letI : MeasurableSpace Ω := mΩ
  let e : Set Ω := {ω | 0 < a ω}
  let ν := (anchorMeasure μ p a).restrict e
  have hν : ae ν = ae (μ.restrict e) := ae_anchorMeasure_restrict_pos hp ha hp1
  have he : MeasurableSet e := measurableSet_lt measurable_const ha
  obtain ⟨J, hJ, hj⟩ := exists_countable_isEssentialUnion (μ := ν) s hs
  have htrace := (hu.restrict he).ae_eq (hj.congr_measure hν)
  refine ⟨J, hJ, ?_⟩
  filter_upwards [(ae_restrict_iff' he).mp htrace] with ω hω
  apply propext
  change (ω ∈ u ∧ ω ∈ e) ↔ ω ∈ (⋃ i ∈ J, s i ∩ e)
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨huω, heω⟩
    have hjoin : (⋃ i ∈ J, s i : Set Ω) ω := (hω heω) ▸ huω
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.mp hjoin
    exact ⟨i, hi, hsi, heω⟩
  · rintro ⟨i, hi, hsi, heω⟩
    have hjoin : (⋃ i ∈ J, s i : Set Ω) ω := mem_iUnion₂.mpr ⟨i, hi, hsi⟩
    exact ⟨Eq.mp (hω heω).symm hjoin, heω⟩

/-- If each event has a conditioning-measurable trace, so does their ambient
essential union. The representative is an actual subset of the anchor
support. This applies to each finite anchor even on an infinite base. -/
theorem exists_measurableSet_essentialUnion_anchorTrace
    (hp : Measurable[mΩ] p) (ha : Measurable[mΩ] a) (hp1 : ∀ ω, 1 ≤ p ω)
    [IsFiniteMeasure (anchorMeasure μ p a)]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (he : MeasurableSet[m] {ω | 0 < a ω})
    {s : ι → Set Ω} {u : Set Ω} (hu : IsEssentialUnion μ s u)
    (hs : ∀ i, ∃ t : Set Ω, MeasurableSet[m] t ∧ s i =ᵐ[μ.restrict {ω | 0 < a ω}] t) :
    ∃ v : Set Ω, MeasurableSet[m] v ∧ v ⊆ {ω | 0 < a ω} ∧
      (u ∩ {ω | 0 < a ω} : Set Ω) =ᵐ[μ] v := by
  letI : MeasurableSpace Ω := mΩ
  let e : Set Ω := {ω | 0 < a ω}
  let ν := (anchorMeasure μ p a).restrict e
  have hν : ae ν = ae (μ.restrict e) := ae_anchorMeasure_restrict_pos hp ha hp1
  have he₀ : MeasurableSet e := hm e he
  have hsup : IsEssentialUnion ν s u := (hu.restrict he₀).congr_measure hν.symm
  have hsν (i : ι) : ∃ t : Set Ω, MeasurableSet[m] t ∧ s i =ᵐ[ν] t := by
    obtain ⟨t, htm, ht⟩ := hs i
    exact ⟨t, htm, by simpa only [Filter.EventuallyEq, hν] using ht⟩
  obtain ⟨v, hv, huv⟩ := exists_measurableSet_essentialUnion (μ := ν) hm hsup hsν
  have huv' : u =ᵐ[μ.restrict e] v := by simpa only [Filter.EventuallyEq, hν] using huv
  refine ⟨v ∩ e, hv.inter he, inter_subset_right, ?_⟩
  filter_upwards [(ae_restrict_iff' he₀).mp huv'] with ω hω
  change (ω ∈ u ∧ ω ∈ e) = (ω ∈ v ∧ ω ∈ e)
  by_cases hmem : ω ∈ e
  · simpa only [hmem, and_true] using hω hmem
  · simp [hmem]

/-- Passing to the ambient order closure preserves measurability of the
trace on a finite anchor, provided each generator has such a trace. -/
theorem exists_measurableSet_anchorTrace_of_mem_essentialOrderClosure
    (hp : Measurable[mΩ] p) (ha : Measurable[mΩ] a) (hp1 : ∀ ω, 1 ≤ p ω)
    [IsFiniteMeasure (anchorMeasure μ p a)]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (he : MeasurableSet[m] {ω | 0 < a ω})
    {C : Set (Set Ω)}
    (hC : ∀ s ∈ C, ∃ v : Set Ω, MeasurableSet[m] v ∧ s =ᵐ[μ.restrict {ω | 0 < a ω}] v)
    {u : Set Ω} (hu : u ∈ essentialOrderClosure μ C) :
    ∃ v : Set Ω, MeasurableSet[m] v ∧ u =ᵐ[μ.restrict {ω | 0 < a ω}] v := by
  letI : MeasurableSpace Ω := mΩ
  let e : Set Ω := {ω | 0 < a ω}
  let D : Set (Set Ω) := {s | ∃ v : Set Ω, MeasurableSet[m] v ∧ s =ᵐ[μ.restrict e] v}
  apply hu D hC
  constructor
  · intro s hs
    obtain ⟨v, hv, h⟩ := hs
    refine ⟨vᶜ, hv.compl, ?_⟩
    filter_upwards [h] with ω hω
    exact congrArg Not hω
  · intro B hB s hs
    obtain ⟨v, hv, -, hsv⟩ := exists_measurableSet_essentialUnion_anchorTrace
      hp ha hp1 hm he hs (fun i => hB i.property)
    refine ⟨v, hv, (ae_restrict_iff' (hm e he)).mpr ?_⟩
    filter_upwards [hsv] with ω hω
    intro hωe
    change (ω ∈ s ∧ ω ∈ e) = (ω ∈ v) at hω
    simpa only [hωe, and_true] using hω

/-- When the generators already realize all the traces of a conditioning
σ-algebra, taking their ambient order closure gives exactly the same
traces on the anchor. -/
theorem essentialOrderClosure_anchorTrace_iff
    (hp : Measurable[mΩ] p) (ha : Measurable[mΩ] a) (hp1 : ∀ ω, 1 ≤ p ω)
    [IsFiniteMeasure (anchorMeasure μ p a)]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (he : MeasurableSet[m] {ω | 0 < a ω})
    {C : Set (Set Ω)}
    (hC : ∀ s ∈ C, ∃ v : Set Ω, MeasurableSet[m] v ∧ s =ᵐ[μ.restrict {ω | 0 < a ω}] v)
    (htrace : ∀ v : Set Ω, MeasurableSet[m] v →
      ∃ s ∈ C, v =ᵐ[μ.restrict {ω | 0 < a ω}] s)
    (u : Set Ω) :
    (∃ s ∈ essentialOrderClosure μ C, u =ᵐ[μ.restrict {ω | 0 < a ω}] s) ↔
      ∃ s ∈ C, u =ᵐ[μ.restrict {ω | 0 < a ω}] s := by
  constructor
  · rintro ⟨s, hs, hus⟩
    obtain ⟨v, hv, hsv⟩ :=
      exists_measurableSet_anchorTrace_of_mem_essentialOrderClosure hp ha hp1 hm he hC hs
    obtain ⟨t, ht, hvt⟩ := htrace v hv
    exact ⟨t, ht, hus.trans (hsv.trans hvt)⟩
  · rintro ⟨s, hs, hus⟩
    exact ⟨s, subset_essentialOrderClosure C hs, hus⟩

end ConditionalKernelsNondividing
