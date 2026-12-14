import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Set.SymmDiff
import Mathlib.Order.Filter.CountableInter

/-! Equality of event predicates outside a meagre set. Countable
congruence and clopen faithfulness are derived, without a measure space. -/

namespace ConditionalKernelsNondividing

open Filter Set
open scoped symmDiff

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Equality of actual event predicates on a residual set. -/
def ResidualEventEq (s t : Set X) : Prop := s =ᶠ[residual X] t

theorem residualEventEq_refl (s : Set X) : ResidualEventEq s s := EventuallyEq.refl _ _

theorem ResidualEventEq.symm {s t : Set X} (h : ResidualEventEq s t) : ResidualEventEq t s :=
  EventuallyEq.symm h

theorem ResidualEventEq.trans {s t u : Set X} (h : ResidualEventEq s t) (k : ResidualEventEq t u) :
    ResidualEventEq s u := EventuallyEq.trans h k

theorem residualEventEq_iff_isMeagre_symmDiff (s t : Set X) :
    ResidualEventEq s t ↔ IsMeagre (s ∆ t) := by
  have he : {x | s x = t x} = (s ∆ t)ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, mem_symmDiff]
    constructor
    · intro h
      have hi : x ∈ s ↔ x ∈ t := Iff.of_eq h
      tauto
    · intro h
      apply propext
      tauto
  change {x | s x = t x} ∈ residual X ↔ (s ∆ t)ᶜ ∈ residual X
  rw [he]

theorem ResidualEventEq.compl {s t : Set X} (h : ResidualEventEq s t) :
    ResidualEventEq sᶜ tᶜ :=
  h.mono fun _ he => propext (not_congr (Iff.of_eq he))

theorem ResidualEventEq.union {s t u v : Set X} (h : ResidualEventEq s t)
    (k : ResidualEventEq u v) : ResidualEventEq (s ∪ u) (t ∪ v) := by
  filter_upwards [h, k] with x hx kx
  exact propext (or_congr (Iff.of_eq hx) (Iff.of_eq kx))

theorem ResidualEventEq.inter {s t u v : Set X} (h : ResidualEventEq s t)
    (k : ResidualEventEq u v) : ResidualEventEq (s ∩ u) (t ∩ v) := by
  filter_upwards [h, k] with x hx kx
  exact propext (and_congr (Iff.of_eq hx) (Iff.of_eq kx))

theorem ResidualEventEq.iUnion {ι : Type*} [Countable ι] {s t : ι → Set X}
    (h : ∀ i, ResidualEventEq (s i) (t i)) : ResidualEventEq (⋃ i, s i) (⋃ i, t i) := by
  filter_upwards [eventually_countable_forall.mpr h] with x hx
  apply propext
  change (x ∈ ⋃ i, s i) ↔ (x ∈ ⋃ i, t i)
  simp only [mem_iUnion]
  exact exists_congr fun i => Iff.of_eq (hx i)

/-- In a Baire space, TWO CLOPENS equal modulo meagre sets are
literally equal. This prevents distinct original events from collapsing. -/
theorem ResidualEventEq.clopen_eq [BaireSpace X] {s t : Set X}
    (h : ResidualEventEq s t) (hs : IsClopen s) (ht : IsClopen t) : s = t := by
  have hm := (residualEventEq_iff_isMeagre_symmDiff s t).mp h
  have ho : IsOpen (s ∆ t) := by
    rw [Set.symmDiff_def]
    exact (hs.2.inter ht.1.isOpen_compl).union (ht.2.inter hs.1.isOpen_compl)
  apply Set.symmDiff_eq_empty.mp
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  exact not_isMeagre_of_isOpen ho ⟨x, hx⟩ hm

end
end ConditionalKernelsNondividing
