import ConditionalKernelsNondividing.BooleanStoneCharacters
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-! The ACTUAL character carrier is a closed subspace of the compact
Boolean cube. Its topology, compactness, Hausdorff property and clopen
event representation are constructed, not assumed Stone-space data. -/

namespace ConditionalKernelsNondividing

open Set Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]

/-- Product-induced topology on the actual Bool-valued characters. -/
instance booleanStonePointTopologicalSpace : TopologicalSpace (BooleanStonePoint C) :=
  TopologicalSpace.induced (fun χ : BooleanStonePoint C => (χ : C → Bool)) inferInstance

theorem booleanStoneCube_isEmbedding :
    IsEmbedding (fun χ : BooleanStonePoint C => (χ : C → Bool)) where
  eq_induced := rfl
  injective := DFunLike.coe_injective

/-- Finite Boolean equations cut out the actual character carrier in
the full cube, including the zero and one equations. -/
theorem booleanStoneCube_range :
    range (fun χ : BooleanStonePoint C => (χ : C → Bool)) =
      {f : C → Bool | f ⊥ = false ∧ f ⊤ = true ∧
        (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ (∀ a b, f (a ⊓ b) = f a ⊓ f b)} := by
  ext f
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨χ.map_bot', χ.map_top', map_sup χ, map_inf χ⟩
  · intro h
    exact ⟨
      { toFun := f
        map_bot' := h.1
        map_top' := h.2.1
        map_sup' := h.2.2.1
        map_inf' := h.2.2.2 }, rfl⟩

/-- The character equations are CLOSED in the genuine compact cube.
No countable-completeness or supplied compactness hypothesis on C. -/
theorem booleanStoneCube_isClosed_range :
    IsClosed (range (fun χ : BooleanStonePoint C => (χ : C → Bool))) := by
  rw [booleanStoneCube_range]
  simp only [setOf_and, setOf_forall]
  refine (isClosed_eq (continuous_apply ⊥) continuous_const).inter
    ((isClosed_eq (continuous_apply ⊤) continuous_const).inter (IsClosed.inter ?_ ?_))
  · apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro b
    apply isClosed_eq (continuous_apply (a ⊔ b))
    change Continuous ((fun z : Bool × Bool => z.1 ⊔ z.2) ∘ (fun f : C → Bool => (f a, f b)))
    exact (continuous_of_discreteTopology (f := fun z : Bool × Bool => z.1 ⊔ z.2)).comp
      ((continuous_apply a).prodMk (continuous_apply b))
  · apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro b
    apply isClosed_eq (continuous_apply (a ⊓ b))
    change Continuous ((fun z : Bool × Bool => z.1 ⊓ z.2) ∘ (fun f : C → Bool => (f a, f b)))
    exact (continuous_of_discreteTopology (f := fun z : Bool × Bool => z.1 ⊓ z.2)).comp
      ((continuous_apply a).prodMk (continuous_apply b))

theorem booleanStoneCube_isClosedEmbedding :
    IsClosedEmbedding (fun χ : BooleanStonePoint C => (χ : C → Bool)) where
  __ := booleanStoneCube_isEmbedding
  isClosed_range := booleanStoneCube_isClosed_range

/-- Compactness comes from the CLOSED Boolean-equation subspace of
the compact product, not from any representation/compactness premise. -/
instance booleanStonePointCompactSpace : CompactSpace (BooleanStonePoint C) :=
  booleanStoneCube_isClosedEmbedding.compactSpace

instance booleanStonePointT2Space : T2Space (BooleanStonePoint C) :=
  booleanStoneCube_isEmbedding.t2Space

theorem continuous_booleanStoneEval (a : C) :
    Continuous (fun χ : BooleanStonePoint C => χ a) :=
  (continuous_apply a).comp booleanStoneCube_isEmbedding.continuous

/-- Every original Boolean event is an ACTUAL clopen of this SAME
constructed compact Hausdorff character space. -/
theorem booleanStoneEvent_isClopen (a : C) : IsClopen (booleanStoneEvent a) := by
  change IsClopen ((fun χ : BooleanStonePoint C => χ a) ⁻¹' {true})
  exact (continuous_bool_rng true).mp (continuous_booleanStoneEval a)

end
end ConditionalKernelsNondividing
