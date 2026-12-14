import ConditionalKernelsNondividing.BooleanStoneJoins
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-! Baire-category facts for the CONSTRUCTED compact Stone space:
join discrepancies are meagre, and no nonzero original event is meagre. -/

namespace ConditionalKernelsNondividing

open Set Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

/-- The discrepancy for ANY existing Boolean join is genuinely nowhere
dense in the actual constructed compact character space. -/
theorem booleanStone_join_discrepancy_isNowhereDense {ι : Type*}
    (a : ι → C) (s : C) (hs : IsLUB (range a) s) :
    IsNowhereDense (booleanStoneEvent s \ ⋃ i, booleanStoneEvent (a i)) :=
  (booleanStone_join_discrepancy_isClosed a s).isNowhereDense_iff.mpr
    (booleanStone_join_discrepancy_interior a s hs)

theorem booleanStone_join_discrepancy_isMeagre {ι : Type*}
    (a : ι → C) (s : C) (hs : IsLUB (range a) s) :
    IsMeagre (booleanStoneEvent s \ ⋃ i, booleanStoneEvent (a i)) :=
  (booleanStone_join_discrepancy_isNowhereDense a s hs).isMeagre

/-- Baire category DERIVES faithfulness modulo meagre sets: no nonzero
original Boolean event can disappear into the eventual sigma ideal. -/
theorem booleanStoneEvent_not_isMeagre {a : C} (ha : a ≠ ⊥) :
    ¬ IsMeagre (booleanStoneEvent a) := by
  obtain ⟨χ, hχa, _⟩ := exists_booleanCharacter_separating
    (show ¬ a ≤ ⊥ from fun h => ha (le_bot_iff.mp h))
  exact not_isMeagre_of_isOpen (booleanStoneEvent_isClopen a).2 ⟨χ, hχa⟩

theorem booleanStoneEvent_isMeagre_iff (a : C) :
    IsMeagre (booleanStoneEvent a) ↔ a = ⊥ := by
  constructor
  · intro h
    by_contra ha
    exact booleanStoneEvent_not_isMeagre ha h
  · rintro rfl
    have hb : booleanStoneEvent (⊥ : C) = ∅ := (booleanStoneHom (C := C)).map_bot'
    rw [hb]
    exact IsMeagre.empty

end
end ConditionalKernelsNondividing
