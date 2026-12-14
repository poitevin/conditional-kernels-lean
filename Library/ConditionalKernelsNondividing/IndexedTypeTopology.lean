import ConditionalKernelsNondividing.IndexedStationaryTypes
import Mathlib.Topology.Separation.Hausdorff

/-! The compact logic topology on coherent indexed global types.

All finite ordered restrictions, including repetitions, embed the indexed
type space into a product of compact type spaces. Coherence is a closed
condition in that product. The indexing family has no cardinality bound.
-/

namespace ContinuousLogic.CompleteTypeSpace.IndexedGlobalType

open Set

universe u v w x z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {I : Type z} {sorts : I → L.SortType}

/-- The logic topology is the topology of pointwise finite restrictions. -/
instance : TopologicalSpace (IndexedGlobalType M sorts) :=
  TopologicalSpace.induced (fun q : IndexedGlobalType M sorts => q.finiteType) inferInstance

theorem isEmbedding_finiteTypes :
    Topology.IsEmbedding (fun q : IndexedGlobalType M sorts => q.finiteType) :=
  ⟨⟨rfl⟩, fun _ _ h => IndexedGlobalType.ext sorts (fun n indices => congrFun (congrFun h n) indices)⟩

/-- The coherent profiles are a closed subset of the product of finite type spaces. -/
theorem isClosed_range_finiteTypes :
    IsClosed (range (fun q : IndexedGlobalType M sorts => q.finiteType)) := by
  have hrange : range (fun q : IndexedGlobalType M sorts => q.finiteType) =
      {p | ∀ (m n : ℕ) (indices : Fin n → I) (select : Fin m → Fin n),
        variableRestriction (indexedRenaming sorts indices select) M (fun _ a => a)
          (p n indices) = p m (indices ∘ select)} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩ m n indices select
      exact q.coherent indices select
    · intro hp
      exact ⟨⟨p, fun {m n} indices select => hp m n indices select⟩, rfl⟩
  rw [hrange]
  simp only [setOf_forall]
  refine isClosed_iInter (fun m => isClosed_iInter (fun n =>
    isClosed_iInter (fun indices => isClosed_iInter (fun select => ?_))))
  exact isClosed_eq
    ((continuous_variableRestriction (indexedRenaming sorts indices select) M (fun _ a => a)).comp
      ((continuous_apply indices).comp (continuous_apply n)))
    ((continuous_apply (indices ∘ select)).comp (continuous_apply m))

instance : CompactSpace (IndexedGlobalType M sorts) := by
  apply isCompact_univ_iff.mp
  apply isEmbedding_finiteTypes.isCompact_iff.mpr
  simpa only [image_univ] using (isClosed_range_finiteTypes (M := M) (sorts := sorts)).isCompact

instance : T2Space (IndexedGlobalType M sorts) := isEmbedding_finiteTypes.t2Space

theorem continuous_finiteType (n : ℕ) (indices : Fin n → I) :
    Continuous (fun q : IndexedGlobalType M sorts => q.finiteType n indices) :=
  (continuous_apply indices).comp ((continuous_apply n).comp isEmbedding_finiteTypes.continuous)

/-- Continuity into the indexed space can be checked on every finite selection. -/
theorem continuous_iff_finiteType
    {A : Type*} [TopologicalSpace A] (f : A → IndexedGlobalType M sorts) :
    Continuous f ↔ ∀ n indices, Continuous (fun a => (f a).finiteType n indices) := by
  constructor
  · intro hf n indices
    exact (continuous_finiteType n indices).comp hf
  · intro h
    apply continuous_induced_rng.mpr
    exact continuous_pi (fun n => continuous_pi (h n))

end ContinuousLogic.CompleteTypeSpace.IndexedGlobalType
