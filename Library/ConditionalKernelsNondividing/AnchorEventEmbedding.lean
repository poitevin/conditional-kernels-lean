import ConditionalKernelsNondividing.AnchorComponentAlgebra

/-! An actual map of weighted event classes induced by a lattice isometry,
with exact native component transport, order reflection and mass preservation. -/

namespace ConditionalKernelsNondividing

open GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- The actual target event class represented by the image component. -/
def anchorEventMap (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    MeasureAlgebra (anchorMeasure ν q (J a).1) :=
  MeasureAlgebra.ofSet (anchorMeasure ν q (J a).1)
    {y | 0 < (J (anchorComponentValue a e)).1 y}
    (measurableSet_lt measurable_const (J (anchorComponentValue a e)).1.measurable)

/-- This is an actual quotient map of events, and its value on every
measurable representative is the pre-existing concrete component image. -/
theorem anchorEventMap_ofSet
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) :
    anchorEventMap J a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s hs) =
      MeasureAlgebra.ofSet (anchorMeasure ν q (J a).1) (anchorComponentImage J a s hs)
        (measurableSet_anchorComponentImage J a s hs) := by
  unfold anchorEventMap
  simp only [anchorComponentValue_ofSet]
  rfl

/-- The quotient embedding takes each native component to its literal image. -/
theorem anchorComponentValue_anchorEventMap
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorComponentValue (J a) (anchorEventMap J a e) = J (anchorComponentValue a e) := by
  rw [anchorEventMap, anchorComponentValue_ofSet]
  have hc := anchorComponentValue_mem a ha e
  apply indicatorPart_posSupport_eq_of_component (nakanoIsometry_map_nonneg hc.1)
  · apply inf_eq_left.mp
    rw [← J.map_inf, inf_eq_left.mpr hc.2.1]
  · rw [← J.map_sub, ← J.map_inf, hc.2.2, J.map_zero]

private theorem latticeIsometry_le_iff
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (f g : p.Space μ) :
    J f ≤ J g ↔ f ≤ g := by
  constructor
  · intro h
    apply inf_eq_left.mp
    apply J.toLinearIsometry.injective
    rw [J.map_inf, inf_eq_left.mpr h]
  · intro h
    apply inf_eq_left.mp
    rw [← J.map_inf, inf_eq_left.mpr h]

/-- The actual event-class map is an ORDER EMBEDDING. No surjectivity,
modular preservation, ambient finite measure or source geometry is needed. -/
def anchorEventOrderEmbedding
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a) :
    MeasureAlgebra (anchorMeasure μ p a.1) ↪o MeasureAlgebra (anchorMeasure ν q (J a).1) :=
  OrderEmbedding.ofMapLEIff (anchorEventMap J a) (by
    intro e f
    rw [← anchorComponentValue_le_iff (J a) (nakanoIsometry_map_nonneg ha),
      anchorComponentValue_anchorEventMap J a ha, anchorComponentValue_anchorEventMap J a ha,
      latticeIsometry_le_iff, anchorComponentValue_le_iff a ha])

/-- Modular preservation gives exact preservation of the actual finite
event-class measure, including a zero anchor. -/
theorem mass_anchorEventMap
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    MeasureAlgebra.mass (anchorMeasure ν q (J a).1) (anchorEventMap J a e) =
      MeasureAlgebra.mass (anchorMeasure μ p a.1) e := by
  rw [mass_anchorComponent_eq_modular (J a), anchorComponentValue_anchorEventMap J a ha, hmod]
  exact (mass_anchorComponent_eq_modular a e).symm

local instance anchorEventEmbeddingSourceFinite (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

local instance anchorEventEmbeddingTargetFinite (b : q.Space ν) :
    IsFiniteMeasure (anchorMeasure ν q b.1) := isFiniteMeasure_anchorMeasure b.property

private theorem anchorComponentImage_congr_sets
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s = t) :
    anchorComponentImage J a s hs = anchorComponentImage J a t ht := by
  subst t
  rfl

/-- Concrete event transport commutes with unions of ANY countable
indexed family, including an empty index type. -/
theorem anchorComponentImage_iUnion_countable_ae_eq
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {ι : Type*} [Countable ι] (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    anchorComponentImage J a (⋃ i, s i) (MeasurableSet.iUnion hs) =ᵐ[anchorMeasure ν q (J a).1]
      ⋃ i, anchorComponentImage J a (s i) (hs i) := by
  classical
  by_cases hne : Nonempty ι
  · letI := hne
    obtain ⟨r, hr⟩ := exists_surjective_nat ι
    have h := anchorComponentImage_iUnion_ae_eq J a ha (fun n => s (r n)) (fun n => hs (r n))
    rw [anchorComponentImage_congr_sets J a _ _ (hr.iUnion_comp s),
      hr.iUnion_comp (fun i => anchorComponentImage J a (s i) (hs i))] at h
    exact h
  · haveI : IsEmpty ι := not_nonempty_iff.mp hne
    rw [anchorComponentImage_congr_sets J a _ MeasurableSet.empty (iUnion_of_empty s), iUnion_of_empty]
    apply (indicatorPart_eq_iff_ae_anchorMeasure (J a)
      (measurableSet_anchorComponentImage J a ∅ MeasurableSet.empty) MeasurableSet.empty).mp
    rw [← map_indicatorPart_anchorComponentImage J a ha, indicatorPart_empty_eq_zero,
      J.map_zero, indicatorPart_empty_eq_zero]

/-- Countable continuity is an identity of ACTUAL event classes. -/
theorem anchorEventMap_iSup_countable
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {ι : Type*} [Countable ι] (e : ι → MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorEventMap J a (⨆ i, e i) = ⨆ i, anchorEventMap J a (e i) := by
  let s (i : ι) := MeasureAlgebra.representative (anchorMeasure μ p a.1) (e i)
  have he (i : ι) : MeasureAlgebra.ofSet (anchorMeasure μ p a.1) (s i).1 (s i).2 = e i :=
    MeasureAlgebra.ofSet_representative _ _
  have hs : MeasureAlgebra.ofSet (anchorMeasure μ p a.1) (⋃ i, (s i).1)
      (MeasurableSet.iUnion fun i => (s i).2) = ⨆ i, e i := by
    rw [MeasureAlgebra.ofSet_iUnion _ (fun i => (s i).1) (fun i => (s i).2)]
    simp only [he]
  rw [← hs, anchorEventMap_ofSet]
  calc
    _ = MeasureAlgebra.ofSet (anchorMeasure ν q (J a).1)
        (⋃ i, anchorComponentImage J a (s i).1 (s i).2)
        (MeasurableSet.iUnion fun i => measurableSet_anchorComponentImage J a (s i).1 (s i).2) := by
      apply (MeasureAlgebra.ofSet_eq_iff _ _ _).mpr
      exact anchorComponentImage_iUnion_countable_ae_eq J a ha (fun i => (s i).1) (fun i => (s i).2)
    _ = ⨆ i, anchorEventMap J a (e i) := by
      rw [MeasureAlgebra.ofSet_iUnion _ _
        (fun i => measurableSet_anchorComponentImage J a (s i).1 (s i).2)]
      simp only [← anchorEventMap_ofSet, he]

/-- The actual quotient embedding preserves EVERY indexed join. A finite
anchor weight supplies a countable cofinal subjoin internally; the source
algebra and the given family need not be countably generated. -/
theorem anchorEventMap_iSup
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    {ι : Type*} (e : ι → MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorEventMap J a (⨆ i, e i) = ⨆ i, anchorEventMap J a (e i) := by
  let s (i : ι) := MeasureAlgebra.representative (anchorMeasure μ p a.1) (e i)
  have he (i : ι) : MeasureAlgebra.ofSet (anchorMeasure μ p a.1) (s i).1 (s i).2 = e i :=
    MeasureAlgebra.ofSet_representative _ _
  obtain ⟨K, hK, hU⟩ := exists_countable_isEssentialUnion (μ := anchorMeasure μ p a.1)
    (fun i => (s i).1) (fun i => (s i).2)
  letI : Countable K := hK.to_subtype
  have hsets : (⋃ i : K, (s i.1).1) = ⋃ i ∈ K, (s i).1 := by
    ext ω
    simp
  have hU' : IsEssentialUnion (anchorMeasure μ p a.1)
      (fun i => (s i).1) (⋃ i : K, (s i.1).1) := by rwa [hsets]
  have hfull := MeasureAlgebra.ofSet_essentialUnion (anchorMeasure μ p a.1)
    (fun i => (s i).1) (fun i => (s i).2) (MeasurableSet.iUnion fun i : K => (s i.1).2) hU'
  have hselected := MeasureAlgebra.ofSet_iUnion (anchorMeasure μ p a.1)
    (fun i : K => (s i.1).1) (fun i => (s i.1).2)
  simp only [he] at hfull hselected
  have hcofinal : (⨆ i, e i) = ⨆ i : K, e i.1 := hfull.symm.trans hselected
  apply le_antisymm
  · calc
      _ = anchorEventMap J a (⨆ i : K, e i.1) := congrArg (anchorEventMap J a) hcofinal
      _ = ⨆ i : K, anchorEventMap J a (e i.1) := anchorEventMap_iSup_countable J a ha _
      _ ≤ ⨆ i, anchorEventMap J a (e i) := iSup_le fun i => le_iSup (fun j => anchorEventMap J a (e j)) i.1
  · exact iSup_le fun i => (anchorEventOrderEmbedding J a ha).monotone (le_iSup e i)

end

end ConditionalKernelsNondividing
