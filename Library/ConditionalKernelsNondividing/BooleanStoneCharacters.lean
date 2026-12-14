import Mathlib.Order.PrimeSeparator
import Mathlib.Order.Hom.BoundedLattice

/-! First constructive Stone step: Boolean characters separate every
failed order relation. This constructs an INJECTIVE Boolean event map
for ANY Boolean algebra, without assuming a set representation. -/

namespace ConditionalKernelsNondividing

open Set Order

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

/-- The character associated with a prime ideal is one exactly off
that ideal. All Boolean homomorphism laws are proved from primality. -/
def primeIdealBooleanCharacter (I : Order.Ideal C) (hI : Order.Ideal.IsPrime I) :
    BoundedLatticeHom C Bool := by
  classical
  refine
    { toFun := fun a => decide (a ∉ I)
      map_sup' := ?_
      map_inf' := ?_
      map_bot' := ?_
      map_top' := ?_ }
  · intro a b
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;>
      simp [Order.Ideal.sup_mem_iff, ha, hb]
  · intro a b
    have hi : a ⊓ b ∈ I ↔ a ∈ I ∨ b ∈ I :=
      ⟨hI.mem_or_mem, fun h => h.elim (I.lower inf_le_left) (I.lower inf_le_right)⟩
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [hi, ha, hb]
  · simp [hI.toIsProper.top_notMem]
  · simp [I.bot_mem]

/-- A failed Boolean order relation has an ACTUAL separating Boolean
character. This is derived using the existing prime separation theorem,
not a supplied point, ultrafilter or representation assumption. -/
theorem exists_booleanCharacter_separating {a b : C} (hab : ¬ a ≤ b) :
    ∃ χ : BoundedLatticeHom C Bool, χ a = true ∧ χ b = false := by
  classical
  have hd : Disjoint ((Order.PFilter.principal a : Order.PFilter C) : Set C)
      ((Order.Ideal.principal b : Order.Ideal C) : Set C) := by
    apply Set.disjoint_left.mpr
    intro c hac hcb
    exact hab ((Order.PFilter.mem_principal.mp hac).trans (Order.Ideal.mem_principal.mp hcb))
  obtain ⟨I, hI, hbI, hdis⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  have hb : b ∈ I := hbI Order.Ideal.mem_principal_self
  have ha : a ∉ I := fun ha => Set.disjoint_left.mp hdis
    (Order.PFilter.mem_principal.mpr le_rfl) ha
  refine ⟨primeIdealBooleanCharacter I hI, ?_, ?_⟩
  · simp [primeIdealBooleanCharacter, ha]
  · simp [primeIdealBooleanCharacter, hb]

/-- The Stone point carrier consists of actual Boolean characters. -/
abbrev BooleanStonePoint (C : Type*) [BooleanAlgebra C] := BoundedLatticeHom C Bool

/-- The actual point-set event associated to a Boolean element. -/
def booleanStoneEvent (a : C) : Set (BooleanStonePoint C) := {χ | χ a = true}

/-- This point representation reflects the ORIGINAL Boolean order. -/
theorem booleanStoneEvent_subset_iff {a b : C} :
    booleanStoneEvent a ⊆ booleanStoneEvent b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    obtain ⟨χ, ha, hb⟩ := exists_booleanCharacter_separating hab
    have ht := h ha
    change χ b = true at ht
    rw [hb] at ht
    cases ht
  · intro hab χ ha
    have hχ := OrderHomClass.monotone χ hab
    change χ a = true at ha
    change χ b = true
    rw [ha] at hχ
    exact top_le_iff.mp hχ

/-- A CONSTRUCTED Boolean homomorphism into actual point-set events. -/
def booleanStoneHom : BoundedLatticeHom C (Set (BooleanStonePoint C)) where
  toFun := booleanStoneEvent
  map_sup' a b := by
    ext χ
    change χ (a ⊔ b) = true ↔ χ a = true ∨ χ b = true
    rw [map_sup]
    cases χ a <;> cases χ b <;> decide
  map_inf' a b := by
    ext χ
    change χ (a ⊓ b) = true ↔ χ a = true ∧ χ b = true
    rw [map_inf]
    cases χ a <;> cases χ b <;> decide
  map_bot' := by
    ext χ
    change χ ⊥ = true ↔ False
    have hb : χ ⊥ = false := χ.map_bot'
    rw [hb]
    decide
  map_top' := by
    ext χ
    change χ ⊤ = true ↔ True
    have ht : χ ⊤ = true := χ.map_top'
    rw [ht]
    decide

theorem booleanStoneHom_injective : Function.Injective (booleanStoneHom (C := C)) := by
  intro a b h
  apply le_antisymm
  · apply booleanStoneEvent_subset_iff.mp
    change booleanStoneHom a ⊆ booleanStoneHom b
    rw [h]
  · apply booleanStoneEvent_subset_iff.mp
    change booleanStoneHom b ⊆ booleanStoneHom a
    rw [h]

/-- The constructed finite Boolean point representation is an order
embedding, retaining the original order rather than imposing a new one. -/
def booleanStoneOrderEmbedding : C ↪o Set (BooleanStonePoint C) where
  toFun := booleanStoneEvent
  inj' := booleanStoneHom_injective
  map_rel_iff' := booleanStoneEvent_subset_iff

end
end ConditionalKernelsNondividing
