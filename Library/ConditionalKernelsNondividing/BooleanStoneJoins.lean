import ConditionalKernelsNondividing.BooleanStoneBasis

/-! Existing Boolean joins are represented by CLOSURES of unions of
the original clopens. The discrepancy is closed with empty interior.
In particular this supplies the countable-join step toward a sigma quotient. -/

namespace ConditionalKernelsNondividing

open Set Topology TopologicalSpace

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

/-- ANY existing Boolean least upper bound is the closure of the
union of its actual Stone clopens. No representation, complete Boolean
algebra or cardinality hypothesis is supplied. -/
theorem booleanStone_closure_iUnion_of_isLUB {ι : Type*}
    (a : ι → C) (s : C) (hs : IsLUB (range a) s) :
    closure (⋃ i, booleanStoneEvent (a i)) = booleanStoneEvent s := by
  apply le_antisymm
  · apply closure_minimal
    · apply iUnion_subset
      intro i
      exact booleanStoneEvent_subset_iff.mpr (hs.1 ⟨i, rfl⟩)
    · exact (booleanStoneEvent_isClopen s).1
  · intro χ hχs
    by_contra hχ
    obtain ⟨t, ⟨b, rfl⟩, hχb, hb⟩ :=
      booleanStoneEvent_isTopologicalBasis.exists_subset_of_mem_open hχ isClosed_closure.isOpen_compl
    have hle (i : ι) : a i ≤ bᶜ := by
      apply booleanStoneEvent_subset_iff.mp
      rw [booleanStoneEvent_compl]
      intro ψ hψi hψb
      exact hb hψb (subset_closure (mem_iUnion.mpr ⟨i, hψi⟩))
    have hsb : s ≤ bᶜ := hs.2 (by rintro _ ⟨i, rfl⟩; exact hle i)
    have hχbc := booleanStoneEvent_subset_iff.mpr hsb hχs
    rw [booleanStoneEvent_compl] at hχbc
    exact hχbc hχb

/-- The excess of the represented join over the actual union is
CLOSED in the constructed character space. -/
theorem booleanStone_join_discrepancy_isClosed {ι : Type*}
    (a : ι → C) (s : C) :
    IsClosed (booleanStoneEvent s \ ⋃ i, booleanStoneEvent (a i)) := by
  change IsClosed (booleanStoneEvent s ∩ (⋃ i, booleanStoneEvent (a i))ᶜ)
  exact (booleanStoneEvent_isClopen s).1.inter
    (isClosed_compl_iff.mpr (isOpen_iUnion fun i => (booleanStoneEvent_isClopen (a i)).2))

/-- The closed discrepancy has EMPTY INTERIOR: it is nowhere dense.
This is proved from the actual join/closure calculation, not assumed
as a sigma-preservation or representation property. -/
theorem booleanStone_join_discrepancy_interior {ι : Type*}
    (a : ι → C) (s : C) (hs : IsLUB (range a) s) :
    interior (booleanStoneEvent s \ ⋃ i, booleanStoneEvent (a i)) = ∅ := by
  ext χ
  simp only [mem_empty_iff_false, iff_false]
  intro hχ
  have hχD := interior_subset hχ
  have hχclos : χ ∈ closure (⋃ i, booleanStoneEvent (a i)) := by
    rw [booleanStone_closure_iUnion_of_isLUB a s hs]
    exact hχD.1
  obtain ⟨ψ, hψ⟩ := (mem_closure_iff.mp hχclos) _ isOpen_interior hχ
  exact (interior_subset hψ.1).2 hψ.2

end
end ConditionalKernelsNondividing
