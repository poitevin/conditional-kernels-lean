import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IsLUB

/-! Essential unions of events and countable witnesses in finite measure. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}

/-- An essential union is a least upper bound for almost-everywhere
inclusion. All sets are compared modulo the null sets of the same measure. -/
def IsEssentialUnion (μ : @Measure Ω mΩ) (s : ι → Set Ω) (u : Set Ω) : Prop :=
  (∀ i, s i ≤ᵐ[μ] u) ∧ ∀ v : Set Ω, (∀ i, s i ≤ᵐ[μ] v) → u ≤ᵐ[μ] v

namespace IsEssentialUnion

variable {s t : ι → Set Ω} {u v : Set Ω}

theorem ae_eq (hu : IsEssentialUnion μ s u) (hv : IsEssentialUnion μ s v) : u =ᵐ[μ] v :=
  (hu.2 v hv.1).antisymm (hv.2 u hu.1)

theorem congr_family (hu : IsEssentialUnion μ s u) (h : ∀ i, s i =ᵐ[μ] t i) :
    IsEssentialUnion μ t u :=
  ⟨fun i => (h i).symm.le.trans (hu.1 i), fun v hv => hu.2 v fun i => (h i).le.trans (hv i)⟩

theorem congr_measure {ν : @Measure Ω mΩ} (hu : IsEssentialUnion μ s u) (h : ae μ = ae ν) :
    IsEssentialUnion ν s u := by
  unfold IsEssentialUnion at hu ⊢
  rwa [h] at hu

/-- Restricting to a measurable support preserves an essential union,
including when the ambient measure is infinite. -/
theorem restrict (hu : IsEssentialUnion μ s u) {e : Set Ω} (he : MeasurableSet[mΩ] e) :
    IsEssentialUnion (μ.restrict e) s u := by
  refine ⟨fun i => ae_restrict_of_ae (hu.1 i), ?_⟩
  intro v hv
  have hbound : ∀ i, s i ≤ᵐ[μ] (v ∪ eᶜ : Set Ω) := by
    intro i
    filter_upwards [(ae_restrict_iff' he).mp (hv i)] with ω hω
    intro hs
    by_cases hmem : ω ∈ e
    · exact Or.inl (hω hmem hs)
    · exact Or.inr hmem
  apply (ae_restrict_iff' he).mpr
  filter_upwards [hu.2 (v ∪ eᶜ) hbound] with ω hω
  intro hmem huω
  exact (hω huω).resolve_right fun hn => hn hmem

end IsEssentialUnion

/-- Every measurable family of events in a finite measure space has an
essential union given by a countable subfamily. The index type itself can
be arbitrary, including empty. -/
theorem exists_countable_isEssentialUnion [IsFiniteMeasure μ]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet[mΩ] (s i)) :
    ∃ J : Set ι, J.Countable ∧ IsEssentialUnion μ s (⋃ i ∈ J, s i) := by
  letI : MeasurableSpace Ω := mΩ
  let mass (J : {J : Set ι // J.Countable}) := μ (⋃ i ∈ J.1, s i)
  have hnonempty : (range mass).Nonempty := ⟨mass ⟨∅, countable_empty⟩, mem_range_self _⟩
  obtain ⟨r, -, hlim, hr⟩ := exists_seq_tendsto_sSup hnonempty (OrderTop.bddAbove _)
  choose K hK using hr
  let J : Set ι := ⋃ n, (K n).1
  have hJ : J.Countable := countable_iUnion fun n => (K n).2
  let u := ⋃ i ∈ J, s i
  have hu : MeasurableSet u := MeasurableSet.biUnion hJ fun i _ => hs i
  have hmax : sSup (range mass) ≤ μ u := by
    apply le_of_tendsto' hlim
    intro n
    rw [← hK n]
    exact measure_mono (biUnion_mono (subset_iUnion (fun k => (K k).1) n) fun _ _ => Subset.rfl)
  refine ⟨J, hJ, ?_, ?_⟩
  · intro i
    have hmeasure : μ (u ∪ s i) ≤ sSup (range mass) := by
      apply le_sSup
      refine ⟨⟨insert i J, hJ.insert i⟩, ?_⟩
      change μ (⋃ j ∈ insert i J, s j) = μ (u ∪ s i)
      rw [biUnion_insert, union_comm]
    have hsame : u =ᵐ[μ] (u ∪ s i : Set Ω) :=
      ae_eq_of_subset_of_measure_ge subset_union_left (hmeasure.trans hmax)
        hu.nullMeasurableSet (measure_ne_top _ _)
    exact union_ae_eq_left_iff_ae_subset.mp hsame.symm
  · intro v hv
    filter_upwards [(ae_ball_iff hJ).mpr fun i _ => hv i] with ω hω
    intro huω
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.mp huω
    exact hω i hi hsi

/-- A sub-σ-algebra is closed under ambient essential unions in finite
measure, in the sense of measurable representatives modulo null sets. -/
theorem exists_measurableSet_essentialUnion [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {s : ι → Set Ω} {u : Set Ω}
    (hu : IsEssentialUnion μ s u)
    (hs : ∀ i, ∃ t : Set Ω, MeasurableSet[m] t ∧ s i =ᵐ[μ] t) :
    ∃ v : Set Ω, MeasurableSet[m] v ∧ u =ᵐ[μ] v := by
  choose t htm ht using hs
  obtain ⟨J, hJ, hsup⟩ := exists_countable_isEssentialUnion (μ := μ) t fun i => hm _ (htm i)
  letI : MeasurableSpace Ω := m
  exact ⟨⋃ i ∈ J, t i, MeasurableSet.biUnion hJ fun i _ => htm i, (hu.congr_family ht).ae_eq hsup⟩

/-- A family of event representatives is order closed if it is closed under
complement and every ambient essential union of its members. A family
of sets of events suffices to index arbitrary joins, by passing to the
range of the indexed events. -/
def IsEssentialOrderClosed (μ : @Measure Ω mΩ) (C : Set (Set Ω)) : Prop :=
  (∀ s ∈ C, sᶜ ∈ C) ∧
    ∀ (D : Set (Set Ω)), D ⊆ C →
      ∀ u : Set Ω, IsEssentialUnion μ (fun s : D => s.1) u → u ∈ C

/-- The smallest order-closed family containing the given events. -/
def essentialOrderClosure (μ : @Measure Ω mΩ) (C : Set (Set Ω)) : Set (Set Ω) :=
  {u | ∀ D : Set (Set Ω), C ⊆ D → IsEssentialOrderClosed μ D → u ∈ D}

theorem subset_essentialOrderClosure (C : Set (Set Ω)) : C ⊆ essentialOrderClosure μ C :=
  fun _ hs _ hCD _ => hCD hs

theorem isEssentialOrderClosed_essentialOrderClosure (C : Set (Set Ω)) :
    IsEssentialOrderClosed μ (essentialOrderClosure μ C) := by
  refine ⟨?_, ?_⟩
  · intro s hs D hCD hD
    exact hD.1 s (hs D hCD hD)
  · intro D hD u hu B hCB hB
    exact hB.2 D (fun s hs => hD hs B hCB hB) u hu

/-- Essential order closure contains every representative of an event
that it contains, by taking the essential union of a singleton. -/
theorem mem_essentialOrderClosure_of_ae_eq {C : Set (Set Ω)} {s t : Set Ω}
    (ht : t ∈ essentialOrderClosure μ C) (hst : s =ᵐ[μ] t) :
    s ∈ essentialOrderClosure μ C := by
  apply (isEssentialOrderClosed_essentialOrderClosure C).2 {t} (singleton_subset_iff.mpr ht) s
  refine ⟨?_, fun v hv => hst.le.trans (hv ⟨t, mem_singleton t⟩)⟩
  rintro ⟨v, hv⟩
  rcases mem_singleton_iff.mp hv with rfl
  exact hst.symm.le

end ConditionalKernelsNondividing
