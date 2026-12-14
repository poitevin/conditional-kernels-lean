import ConditionalKernelsNondividing.EssentialUnions
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.MeasureTheory.Measure.AEDisjoint

/-! The actual complete Boolean algebra of measurable events modulo a
finite measure. The carrier agrees with the existing exponent-region API. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Measurable-event classes with their almost-everywhere inclusion order. -/
abbrev MeasureAlgebra :=
  ↥(range (fun E : {E : Set Ω // MeasurableSet E} => Germ.ofFun (l := ae μ) E.1))

namespace MeasureAlgebra

/-- The class of an actual measurable event. -/
def ofSet (s : Set Ω) (hs : MeasurableSet s) : MeasureAlgebra μ :=
  ⟨Germ.ofFun s, ⟨⟨s, hs⟩, rfl⟩⟩

/-- Choose a measurable representative; all public operations respect its class. -/
def representative (e : MeasureAlgebra μ) : {s : Set Ω // MeasurableSet s} := e.property.choose

@[simp] theorem ofSet_representative (e : MeasureAlgebra μ) :
    ofSet μ (representative μ e).1 (representative μ e).2 = e :=
  Subtype.ext e.property.choose_spec

theorem ofSet_eq_iff {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ofSet μ s hs = ofSet μ t ht ↔ s =ᵐ[μ] t := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

theorem ofSet_le_iff {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ofSet μ s hs ≤ ofSet μ t ht ↔ s ≤ᵐ[μ] t := Iff.rfl

variable [IsFiniteMeasure μ]

private theorem exists_lub (D : Set (MeasureAlgebra μ)) : ∃ e, IsLUB D e := by
  let s (i : D) := (representative μ i.1).1
  obtain ⟨J, hJ, hU⟩ := exists_countable_isEssentialUnion (μ := μ) s
    (fun i => (representative μ i.1).2)
  have hu : MeasurableSet (⋃ i ∈ J, s i) :=
    MeasurableSet.biUnion hJ fun i _ => (representative μ i.1).2
  refine ⟨ofSet μ _ hu, ?_, ?_⟩
  · intro e he
    rw [← ofSet_representative μ e, ofSet_le_iff]
    exact hU.1 ⟨e, he⟩
  · intro e he
    rw [← ofSet_representative μ e, ofSet_le_iff]
    apply hU.2
    intro i
    have hi := he i.property
    rwa [← ofSet_representative μ i.1, ← ofSet_representative μ e, ofSet_le_iff] at hi

instance : SupSet (MeasureAlgebra μ) := ⟨fun D => (exists_lub μ D).choose⟩

private theorem isLUB_sSup (D : Set (MeasureAlgebra μ)) : IsLUB D (sSup D) :=
  (exists_lub μ D).choose_spec

instance : CompleteLattice (MeasureAlgebra μ) :=
  completeLatticeOfSup _ (isLUB_sSup μ)

@[simp] theorem ofSet_union (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ofSet μ (s ∪ t) (hs.union ht) = ofSet μ s hs ⊔ ofSet μ t ht := by
  apply le_antisymm
  · rw [← ofSet_representative μ (ofSet μ s hs ⊔ ofSet μ t ht), ofSet_le_iff]
    have h₁ : s ≤ᵐ[μ] (representative μ (ofSet μ s hs ⊔ ofSet μ t ht)).1 := by
      rw [← ofSet_le_iff μ hs (representative μ _).2, ofSet_representative]
      exact le_sup_left
    have h₂ : t ≤ᵐ[μ] (representative μ (ofSet μ s hs ⊔ ofSet μ t ht)).1 := by
      rw [← ofSet_le_iff μ ht (representative μ _).2, ofSet_representative]
      exact le_sup_right
    filter_upwards [h₁, h₂] with ω h₁ h₂
    exact fun h => h.elim h₁ h₂
  · apply sup_le
    · exact (ofSet_le_iff μ hs (hs.union ht)).mpr (Eventually.of_forall fun _ => Or.inl)
    · exact (ofSet_le_iff μ ht (hs.union ht)).mpr (Eventually.of_forall fun _ => Or.inr)

@[simp] theorem ofSet_inter (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ofSet μ (s ∩ t) (hs.inter ht) = ofSet μ s hs ⊓ ofSet μ t ht := by
  apply le_antisymm
  · apply le_inf
    · exact (ofSet_le_iff μ (hs.inter ht) hs).mpr (Eventually.of_forall fun _ => And.left)
    · exact (ofSet_le_iff μ (hs.inter ht) ht).mpr (Eventually.of_forall fun _ => And.right)
  · rw [← ofSet_representative μ (ofSet μ s hs ⊓ ofSet μ t ht), ofSet_le_iff]
    have h₁ : (representative μ (ofSet μ s hs ⊓ ofSet μ t ht)).1 ≤ᵐ[μ] s := by
      rw [← ofSet_le_iff μ (representative μ _).2 hs, ofSet_representative]
      exact inf_le_left
    have h₂ : (representative μ (ofSet μ s hs ⊓ ofSet μ t ht)).1 ≤ᵐ[μ] t := by
      rw [← ofSet_le_iff μ (representative μ _).2 ht, ofSet_representative]
      exact inf_le_right
    filter_upwards [h₁, h₂] with ω h₁ h₂
    exact fun h => ⟨h₁ h, h₂ h⟩

@[simp] theorem ofSet_empty : ofSet μ ∅ MeasurableSet.empty = ⊥ := by
  apply le_antisymm
  · rw [← ofSet_representative μ (⊥ : MeasureAlgebra μ), ofSet_le_iff]
    exact Eventually.of_forall fun _ => False.elim
  · exact bot_le

@[simp] theorem ofSet_univ : ofSet μ univ MeasurableSet.univ = ⊤ := by
  apply le_antisymm le_top
  rw [← ofSet_representative μ (⊤ : MeasureAlgebra μ), ofSet_le_iff]
  exact Eventually.of_forall fun _ _ => trivial

instance : DistribLattice (MeasureAlgebra μ) where
  le_sup_inf e f g := by
    rw [← ofSet_representative μ e, ← ofSet_representative μ f, ← ofSet_representative μ g]
    simp only [← ofSet_inter, ← ofSet_union, ofSet_le_iff]
    apply Eventually.of_forall
    intro ω
    change ((ω ∈ (representative μ e).1 ∨ ω ∈ (representative μ f).1) ∧
      (ω ∈ (representative μ e).1 ∨ ω ∈ (representative μ g).1)) →
        (ω ∈ (representative μ e).1 ∨
          (ω ∈ (representative μ f).1 ∧ ω ∈ (representative μ g).1))
    tauto

instance : ComplementedLattice (MeasureAlgebra μ) where
  exists_isCompl e := by
    let s := representative μ e
    refine ⟨ofSet μ s.1ᶜ s.2.compl, ?_⟩
    rw [← ofSet_representative μ e]
    constructor
    · apply disjoint_iff.mpr
      simp only [← ofSet_inter, s, inter_compl_self, ofSet_empty]
    · apply codisjoint_iff.mpr
      simp only [← ofSet_union, s, union_compl_self, ofSet_univ]

instance : BooleanAlgebra (MeasureAlgebra μ) :=
  DistribLattice.booleanAlgebraOfComplemented _

instance : CompleteBooleanAlgebra (MeasureAlgebra μ) where
  __ := (inferInstance : CompleteLattice (MeasureAlgebra μ))
  __ := (inferInstance : BooleanAlgebra (MeasureAlgebra μ))

@[simp] theorem ofSet_compl (s : Set Ω) (hs : MeasurableSet s) :
    ofSet μ sᶜ hs.compl = (ofSet μ s hs)ᶜ := by
  apply eq_compl_iff_isCompl.mpr
  constructor
  · apply disjoint_iff.mpr
    simp only [← ofSet_inter, compl_inter_self, ofSet_empty]
  · apply codisjoint_iff.mpr
    simp only [← ofSet_union, compl_union_self, ofSet_univ]

/-- Every arbitrary essential union is the actual supremum in the
complete Boolean algebra; no countability premise is imposed on its index. -/
theorem ofSet_essentialUnion {ι : Type*} (s : ι → Set Ω)
    (hs : ∀ i, MeasurableSet (s i)) {u : Set Ω} (hu : MeasurableSet u)
    (hU : IsEssentialUnion μ s u) :
    ofSet μ u hu = ⨆ i, ofSet μ (s i) (hs i) := by
  apply le_antisymm
  · rw [← ofSet_representative μ (⨆ i, ofSet μ (s i) (hs i)), ofSet_le_iff]
    apply hU.2
    intro i
    apply (ofSet_le_iff μ (hs i) (representative μ _).2).mp
    rw [ofSet_representative]
    exact le_iSup (fun i => ofSet μ (s i) (hs i)) i
  · exact iSup_le fun i => (ofSet_le_iff μ (hs i) hu).mpr (hU.1 i)

theorem ofSet_iUnion {ι : Type*} [Countable ι] (s : ι → Set Ω)
    (hs : ∀ i, MeasurableSet (s i)) :
    ofSet μ (⋃ i, s i) (MeasurableSet.iUnion hs) = ⨆ i, ofSet μ (s i) (hs i) := by
  apply ofSet_essentialUnion
  constructor
  · intro i
    exact Eventually.of_forall fun _ h => mem_iUnion.mpr ⟨i, h⟩
  · intro t ht
    filter_upwards [ae_all_iff.mpr ht] with ω hω
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hω i hi

/-- The finite measure of an event class, independent of its representative. -/
def mass (e : MeasureAlgebra μ) : ℝ≥0∞ := μ (representative μ e).1

omit [IsFiniteMeasure μ] in
@[simp] theorem mass_ofSet (s : Set Ω) (hs : MeasurableSet s) :
    mass μ (ofSet μ s hs) = μ s := by
  apply measure_congr
  exact (ofSet_eq_iff μ (representative μ _).2 hs).mp (ofSet_representative μ _)

@[simp] theorem mass_bot : mass μ ⊥ = 0 := by
  rw [← ofSet_empty μ, mass_ofSet, measure_empty]

@[simp] theorem mass_top : mass μ ⊤ = μ univ := by
  rw [← ofSet_univ μ, mass_ofSet]

theorem mass_ne_top (e : MeasureAlgebra μ) : mass μ e ≠ ∞ := measure_ne_top _ _

omit [IsFiniteMeasure μ] in
theorem mass_mono {e f : MeasureAlgebra μ} (h : e ≤ f) : mass μ e ≤ mass μ f := by
  apply measure_mono_ae
  exact (ofSet_le_iff μ (representative μ e).2 (representative μ f).2).mp
    (by simpa only [ofSet_representative] using h)

@[simp] theorem mass_eq_zero_iff (e : MeasureAlgebra μ) : mass μ e = 0 ↔ e = ⊥ := by
  rw [← ofSet_representative μ e, mass_ofSet, ← ofSet_empty μ, ofSet_eq_iff, ae_eq_empty]

/-- Countable additivity holds for actual pairwise-disjoint event classes,
even if their chosen representatives intersect on null sets. -/
theorem mass_iSup {ι : Type*} [Countable ι] (e : ι → MeasureAlgebra μ)
    (hdisj : Pairwise fun i j => Disjoint (e i) (e j)) :
    mass μ (⨆ i, e i) = ∑' i, mass μ (e i) := by
  let s (i : ι) := representative μ (e i)
  have hclass (i : ι) : ofSet μ (s i).1 (s i).2 = e i := ofSet_representative μ (e i)
  have hsup : ofSet μ (⋃ i, (s i).1) (MeasurableSet.iUnion fun i => (s i).2) = ⨆ i, e i := by
    rw [ofSet_iUnion μ (fun i => (s i).1) (fun i => (s i).2)]
    simp only [hclass]
  rw [← hsup, mass_ofSet]
  have hd : Pairwise fun i j => AEDisjoint μ (s i).1 (s j).1 := by
    intro i j hij
    change μ ((s i).1 ∩ (s j).1) = 0
    rw [← mass_ofSet μ _ ((s i).2.inter (s j).2),
      ofSet_inter μ _ _ (s i).2 (s j).2, hclass, hclass,
      (disjoint_iff.mp (hdisj hij)), mass_bot]
  simpa only [mass, s] using measure_iUnion₀ hd (fun i => (s i).2.nullMeasurableSet)

end MeasureAlgebra

end

end ConditionalKernelsNondividing
