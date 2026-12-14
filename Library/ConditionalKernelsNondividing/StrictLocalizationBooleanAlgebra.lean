import ConditionalKernelsNondividing.StrictLocalizationEventProduct
import Mathlib.Order.CompleteBooleanAlgebra

/-! An ACTUAL complete Boolean algebra on the ORIGINAL global
measurable-event classes, constructed from the existing strict
localization. Data stays explicit in D; no conflicting global instance. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Axioms2.StrictLocalization μ)

abbrev strictLocalizationCompleteBooleanAlgebra : CompleteBooleanAlgebra (MeasureAlgebra μ) := by
  letI : ∀ i : D.Index, IsFiniteMeasure (μ.restrict (D.piece i)) := fun i =>
    ⟨by rw [Measure.restrict_apply_univ]; exact D.measure_piece_lt_top i⟩
  let E := strictLocalizationEventOrderIso D
  letI : Max (MeasureAlgebra μ) := ⟨fun a b => E.symm (E a ⊔ E b)⟩
  letI : Min (MeasureAlgebra μ) := ⟨fun a b => E.symm (E a ⊓ E b)⟩
  letI : SupSet (MeasureAlgebra μ) := ⟨fun s => E.symm (⨆ a ∈ s, E a)⟩
  letI : InfSet (MeasureAlgebra μ) := ⟨fun s => E.symm (⨅ a ∈ s, E a)⟩
  letI : Top (MeasureAlgebra μ) := ⟨E.symm ⊤⟩
  letI : Bot (MeasureAlgebra μ) := ⟨E.symm ⊥⟩
  letI : Compl (MeasureAlgebra μ) := ⟨fun a => E.symm (E a)ᶜ⟩
  letI : HImp (MeasureAlgebra μ) := ⟨fun a b => E.symm (E a ⇨ E b)⟩
  letI : SDiff (MeasureAlgebra μ) := ⟨fun a b => E.symm (SDiff.sdiff (E a) (E b))⟩
  exact Function.Injective.completeBooleanAlgebra E E.injective
    (fun {_ _} => E.le_iff_le) (fun {_ _} => E.lt_iff_lt)
    (fun _ _ => E.apply_symm_apply _) (fun _ _ => E.apply_symm_apply _)
    (fun _ => E.apply_symm_apply _) (fun _ => E.apply_symm_apply _)
    (E.apply_symm_apply _) (E.apply_symm_apply _)
    (fun _ => E.apply_symm_apply _) (fun _ _ => E.apply_symm_apply _)
    (fun _ _ => E.apply_symm_apply _)

/-- The constructed complete structure retains EXACTLY the original
almost-everywhere event inclusion order. -/
theorem strictLocalizationBoolean_le_iff (D : Axioms2.StrictLocalization μ) (e f : MeasureAlgebra μ) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    e ≤ f ↔ (MeasureAlgebra.representative μ e).1 ≤ᵐ[μ] (MeasureAlgebra.representative μ f).1 := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  simpa only [MeasureAlgebra.ofSet_representative] using
    MeasureAlgebra.ofSet_le_iff μ (MeasureAlgebra.representative μ e).2 (MeasureAlgebra.representative μ f).2

/-- The constructed global supremum of two actual measurable events
is their ORIGINAL union class. -/
theorem strictLocalizationBoolean_ofSet_union (s t : Set Ω)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ (s ∪ t) (hs.union ht) =
      MeasureAlgebra.ofSet μ s hs ⊔ MeasureAlgebra.ofSet μ t ht := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  letI : ∀ i : D.Index, IsFiniteMeasure (μ.restrict (D.piece i)) := fun i =>
    ⟨by rw [Measure.restrict_apply_univ]; exact D.measure_piece_lt_top i⟩
  let E := strictLocalizationEventOrderIso D
  apply E.injective
  rw [E.map_sup]
  funext i
  change strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ (s ∪ t) (hs.union ht)) =
    strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ s hs) ⊔
      strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ t ht)
  rw [strictLocalizationEventSection_ofSet, strictLocalizationEventSection_ofSet,
    strictLocalizationEventSection_ofSet, MeasureAlgebra.ofSet_union]

theorem strictLocalizationBoolean_ofSet_inter (s t : Set Ω)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ (s ∩ t) (hs.inter ht) =
      MeasureAlgebra.ofSet μ s hs ⊓ MeasureAlgebra.ofSet μ t ht := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  letI : ∀ i : D.Index, IsFiniteMeasure (μ.restrict (D.piece i)) := fun i =>
    ⟨by rw [Measure.restrict_apply_univ]; exact D.measure_piece_lt_top i⟩
  let E := strictLocalizationEventOrderIso D
  apply E.injective
  rw [E.map_inf]
  funext i
  change strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ (s ∩ t) (hs.inter ht)) =
    strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ s hs) ⊓
      strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ t ht)
  rw [strictLocalizationEventSection_ofSet, strictLocalizationEventSection_ofSet,
    strictLocalizationEventSection_ofSet, MeasureAlgebra.ofSet_inter]

theorem strictLocalizationBoolean_ofSet_empty :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty = ⊥ := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  apply le_antisymm
  · rw [← MeasureAlgebra.ofSet_representative μ (⊥ : MeasureAlgebra μ), MeasureAlgebra.ofSet_le_iff]
    exact Filter.Eventually.of_forall fun _ => False.elim
  · exact bot_le

theorem strictLocalizationBoolean_ofSet_univ :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ univ MeasurableSet.univ = ⊤ := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  apply le_antisymm le_top
  rw [← MeasureAlgebra.ofSet_representative μ (⊤ : MeasureAlgebra μ), MeasureAlgebra.ofSet_le_iff]
  exact Filter.Eventually.of_forall fun _ _ => trivial

theorem strictLocalizationBoolean_ofSet_compl (s : Set Ω) (hs : MeasurableSet s) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ sᶜ hs.compl = (MeasureAlgebra.ofSet μ s hs)ᶜ := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  apply eq_compl_iff_isCompl.mpr
  constructor
  · apply disjoint_iff.mpr
    rw [← strictLocalizationBoolean_ofSet_inter D sᶜ s hs.compl hs]
    simpa only [compl_inter_self] using strictLocalizationBoolean_ofSet_empty D
  · apply codisjoint_iff.mpr
    rw [← strictLocalizationBoolean_ofSet_union D sᶜ s hs.compl hs]
    simpa only [compl_union_self] using strictLocalizationBoolean_ofSet_univ D

end
end ConditionalKernelsNondividing
