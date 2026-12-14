import ConditionalKernelsNondividing.FiniteIndexContexts
import Mathlib.Topology.Category.TopCat.Limits.Konig

/-! Compact gluing of invariant finite extensions.

The compact spaces of invariant extensions over finite coordinate supports
form an inverse system. Nonemptiness of its limit requires no uniqueness or
surjectivity of the restriction maps.
-/

namespace ContinuousLogic.CompleteTypeSpace

open Set CategoryTheory Opposite

noncomputable section

universe u v w x z

namespace CompactIndexedExtension

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} (sorts : I → L.SortType)
    {Base Right : L.SortType → Type*}
    (base : ∀ sort, Base sort → M.Carrier sort)
    (parameter : ∀ sort, Right sort → M.Carrier sort)
    (tuple : ∀ i, M.Carrier (sorts i))

/-- Invariant global extensions of the diagram on one finite support. -/
abbrev SupportSpace (S : Finset I) :=
  {q : OverModel M (finiteIndexContext sorts S) //
    IsInvariantOver base q ∧
    parameterRestriction parameter M (fun _ a => a) q =
      realizedType M parameter (fun j => tuple (IndexedGlobalType.finiteIndices S j))}

instance supportSpace_compactSpace (S : Finset I) :
    CompactSpace (SupportSpace sorts base parameter tuple S) := by
  apply isCompact_iff_compactSpace.mp
  exact ((isClosed_setOf_isInvariantOver base).inter
    (isClosed_eq (continuous_parameterRestriction parameter M (fun _ a => a)) continuous_const)).isCompact

/-- Restrict a finite invariant extension to a smaller coordinate support. -/
def restrict {S T : Finset I} (hST : S ⊆ T)
    (q : SupportSpace sorts base parameter tuple T) : SupportSpace sorts base parameter tuple S := by
  refine ⟨variableRestriction (finiteInclusionRenaming sorts hST) M (fun _ a => a) q.val,
    isInvariantOver_variableRestriction _ q.property.1, ?_⟩
  rw [parameterRestriction_variableRestriction, q.property.2]
  refine (variableRestriction_realizedType (finiteInclusionRenaming sorts hST) M parameter
    (fun j => tuple (IndexedGlobalType.finiteIndices T j))).trans ?_
  congr 1
  funext j
  exact lookup_finiteSelectionRenaming sorts T (IndexedGlobalType.finiteIndices S)
    (fun k => hST ((Fintype.equivFin S).symm k).2) tuple j

theorem restrict_refl (S : Finset I) (q : SupportSpace sorts base parameter tuple S) :
    restrict sorts base parameter tuple (S := S) (by intro i hi; exact hi) q = q := by
  apply Subtype.ext
  change variableRestriction (finiteInclusionRenaming sorts _) M (fun _ a => a) q.val = q.val
  rw [finiteInclusionRenaming_refl, variableRestriction_id]

theorem restrict_comp {S T H : Finset I} (hST : S ⊆ T) (hTH : T ⊆ H)
    (q : SupportSpace sorts base parameter tuple H) :
    restrict sorts base parameter tuple hST (restrict sorts base parameter tuple hTH q) =
      restrict sorts base parameter tuple (hST.trans hTH) q := by
  apply Subtype.ext
  change variableRestriction (finiteInclusionRenaming sorts hST) M (fun _ a => a)
      (variableRestriction (finiteInclusionRenaming sorts hTH) M (fun _ a => a) q.val) = _
  rw [variableRestriction_comp, finiteInclusionRenaming_comp]
  rfl

theorem continuous_restrict {S T : Finset I} (hST : S ⊆ T) :
    Continuous (restrict sorts base parameter tuple hST) := by
  exact ((continuous_variableRestriction (finiteInclusionRenaming sorts hST) M (fun _ a => a)).comp
    continuous_subtype_val).subtype_mk _

/-- The compact inverse system; lifting the factors accommodates arbitrary
index universes in the topological inverse-limit theorem. -/
def diagram : (Finset I)ᵒᵖ ⥤ TopCat.{max u v w x z} where
  obj S := TopCat.of (ULift.{z} (SupportSpace sorts base parameter tuple S.unop))
  map {S T} f := TopCat.ofHom
    ⟨fun q => ULift.up (restrict sorts base parameter tuple (leOfHom f.unop) q.down),
      continuous_uliftUp.comp ((continuous_restrict sorts base parameter tuple (leOfHom f.unop)).comp
        continuous_uliftDown)⟩
  map_id S := by
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro q
    apply ULift.ext
    exact restrict_refl sorts base parameter tuple S.unop q.down
  map_comp f g := by
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro q
    apply ULift.ext
    exact (restrict_comp sorts base parameter tuple (leOfHom g.unop) (leOfHom f.unop) q.down).symm

/-- Nonempty finite invariant-extension spaces admit compatible choices
on every finite support. -/
theorem exists_compatible_supports
    (hfinite : ∀ n (indices : Fin n → I), ∃ q : OverModel M (sorts ∘ indices),
      IsInvariantOver base q ∧
      parameterRestriction parameter M (fun _ a => a) q =
        realizedType M parameter (fun j => tuple (indices j))) :
    ∃ q : ∀ S, SupportSpace sorts base parameter tuple S,
      ∀ {S T} (hST : S ⊆ T), restrict sorts base parameter tuple hST (q T) = q S := by
  classical
  letI (S : Finset I) : Nonempty (SupportSpace sorts base parameter tuple S) := by
    obtain ⟨q, hq⟩ := hfinite _ (IndexedGlobalType.finiteIndices S)
    exact ⟨⟨q, hq⟩⟩
  let F := diagram sorts base parameter tuple
  haveI (S : (Finset I)ᵒᵖ) : Nonempty (F.obj S) := by
    change Nonempty (ULift.{z} (SupportSpace sorts base parameter tuple S.unop))
    infer_instance
  letI (S : (Finset I)ᵒᵖ) : CompactSpace (F.obj S) := by
    change CompactSpace (ULift.{z} (SupportSpace sorts base parameter tuple S.unop))
    infer_instance
  letI (S : (Finset I)ᵒᵖ) : T2Space (F.obj S) := by
    change T2Space (ULift.{z} (SupportSpace sorts base parameter tuple S.unop))
    infer_instance
  obtain ⟨coherentPoint⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system F
  refine ⟨fun S => (coherentPoint.val (op S)).down, ?_⟩
  intro S T hST
  have h := coherentPoint.property (i := op T) (j := op S) (homOfLE hST).op
  exact congrArg (fun q : ULift.{z} (SupportSpace sorts base parameter tuple S) => q.down) h

end CompactIndexedExtension

/-- Existence of invariant global extensions for every finite diagram is
enough to produce one coherent invariant indexed extension. No uniqueness,
stability, saturation, or index cardinality assumption is required. -/
theorem exists_indexedInvariantExtension_of_finite
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} (sorts : I → L.SortType)
    {Base Right : L.SortType → Type*}
    (base : ∀ sort, Base sort → M.Carrier sort)
    (parameter : ∀ sort, Right sort → M.Carrier sort)
    (tuple : ∀ i, M.Carrier (sorts i))
    (hfinite : ∀ n (indices : Fin n → I), ∃ q : OverModel M (sorts ∘ indices),
      IsInvariantOver base q ∧
      parameterRestriction parameter M (fun _ a => a) q =
        realizedType M parameter (fun j => tuple (indices j))) :
    ∃ q : IndexedGlobalType M sorts, ∀ n indices,
      IsInvariantOver base (q.finiteType n indices) ∧
      parameterRestriction parameter M (fun _ a => a) (q.finiteType n indices) =
        realizedType M parameter (fun j => tuple (indices j)) := by
  classical
  obtain ⟨supported, hcompatible⟩ :=
    CompactIndexedExtension.exists_compatible_supports sorts base parameter tuple hfinite
  let support {n : ℕ} (indices : Fin n → I) := Finset.univ.image indices
  have hmem {n : ℕ} (indices : Fin n → I) (j : Fin n) : indices j ∈ support indices :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let finiteQ : ∀ n (indices : Fin n → I), OverModel M (sorts ∘ indices) :=
    fun n indices => variableRestriction (finiteSelectionRenaming sorts (support indices) indices (hmem indices))
      M (fun _ a => a) (supported (support indices)).val
  have hQ (n : ℕ) (indices : Fin n → I) :
      IsInvariantOver base (finiteQ n indices) ∧
      parameterRestriction parameter M (fun _ a => a) (finiteQ n indices) =
        realizedType M parameter (fun j => tuple (indices j)) := by
    refine ⟨isInvariantOver_variableRestriction _ (supported (support indices)).property.1, ?_⟩
    change parameterRestriction parameter M (fun _ a => a)
      (variableRestriction _ M (fun _ a => a) (supported (support indices)).val) = _
    rw [parameterRestriction_variableRestriction, (supported (support indices)).property.2]
    refine (variableRestriction_realizedType
      (finiteSelectionRenaming sorts (support indices) indices (hmem indices)) M parameter
      (fun j => tuple (IndexedGlobalType.finiteIndices (support indices) j))).trans ?_
    congr 1
    funext j
    exact lookup_finiteSelectionRenaming sorts (support indices) indices (hmem indices) tuple j
  refine ⟨{ finiteType := finiteQ, coherent := ?_ }, hQ⟩
  intro m n indices select
  have hsub : support (indices ∘ select) ⊆ support indices := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨select j, Finset.mem_univ _, rfl⟩
  have hrestriction := congrArg Subtype.val (hcompatible hsub)
  change variableRestriction (finiteInclusionRenaming sorts hsub) M (fun _ a => a)
      (supported (support indices)).val = (supported (support (indices ∘ select))).val at hrestriction
  change variableRestriction (indexedRenaming sorts indices select) M (fun _ a => a)
      (variableRestriction (finiteSelectionRenaming sorts (support indices) indices (hmem indices))
        M (fun _ a => a) (supported (support indices)).val) =
    variableRestriction
      (finiteSelectionRenaming sorts (support (indices ∘ select)) (indices ∘ select) (hmem (indices ∘ select)))
      M (fun _ a => a) (supported (support (indices ∘ select))).val
  rw [← hrestriction, variableRestriction_comp, variableRestriction_comp,
    finiteSelectionRenaming_reindex, finiteSelectionRenaming_comp]

end

end ContinuousLogic.CompleteTypeSpace
