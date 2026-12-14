import ConditionalKernelsNondividing.IndexedTypeTopology
import ConditionalKernelsNondividing.TypeAutomorphismAction

/-! Genuine automorphisms act continuously on coherent indexed global types.

The finite type action commutes with every finite selection. Acting on all
finite restrictions therefore preserves coherence, including repetitions,
and defines a continuous action on the whole compact indexed type space.
-/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}

/-- Variable restriction commutes with the actual automorphism action. -/
theorem variableRestriction_automorphism_smul
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    (rename : Context.Renaming Γ Δ) (σ : Isomorphism M M) (q : OverModel M Δ) :
    variableRestriction rename M (fun _ a => a) (σ • q) =
      σ • variableRestriction rename M (fun _ a => a) q := by
  apply CompleteTypeSpace.ext
  intro φ
  change (σ • q).1 (φ.reindexVariables rename) =
    (σ • variableRestriction rename M (fun _ a => a) q).1 φ
  rw [automorphism_smul_apply, automorphism_smul_apply]
  exact congrArg q.1 (φ.reindexVariables_reindexParameters rename (fun sort a => σ⁻¹ sort a))

namespace IndexedGlobalType

variable {I : Type z} {sorts : I → L.SortType}

/-- Act on all finite restrictions of an indexed type. -/
def automorphismMap (σ : Isomorphism M M) (q : IndexedGlobalType M sorts) : IndexedGlobalType M sorts where
  finiteType n indices := σ • q.finiteType n indices
  coherent indices select := by
    rw [variableRestriction_automorphism_smul, q.coherent]

instance automorphismMulAction : MulAction (Isomorphism M M) (IndexedGlobalType M sorts) where
  smul := automorphismMap
  one_smul := by
    intro q
    apply IndexedGlobalType.ext sorts
    intro n indices
    change (1 : Isomorphism M M) • q.finiteType n indices = q.finiteType n indices
    exact one_smul _ _
  mul_smul := by
    intro σ τ q
    apply IndexedGlobalType.ext sorts
    intro n indices
    change (σ * τ) • q.finiteType n indices = σ • (τ • q.finiteType n indices)
    exact mul_smul _ _ _

@[simp]
theorem finiteType_automorphism_smul (σ : Isomorphism M M) (q : IndexedGlobalType M sorts)
    (n : ℕ) (indices : Fin n → I) :
    (σ • q).finiteType n indices = σ • q.finiteType n indices := rfl

instance automorphismContinuousConstSMul :
    ContinuousConstSMul (Isomorphism M M) (IndexedGlobalType M sorts) := by
  constructor
  intro σ
  apply (continuous_iff_finiteType (fun q : IndexedGlobalType M sorts => σ • q)).mpr
  intro n indices
  change Continuous (fun q : IndexedGlobalType M sorts => σ • q.finiteType n indices)
  exact (continuous_const_smul σ).comp (continuous_finiteType n indices)

instance fixingSubgroupContinuousConstSMul (A : ∀ sort, Set (M.Carrier sort)) :
    ContinuousConstSMul (Isomorphism.fixingSubgroup A) (IndexedGlobalType M sorts) :=
  ⟨fun σ => continuous_const_smul σ.val⟩

/-- The coherent indexed global type of an actual tuple in the source. -/
def realized (tuple : ∀ i, M.Carrier (sorts i)) : IndexedGlobalType M sorts where
  finiteType n indices := realizedType M (fun _ a => a) (fun j => tuple (indices j))
  coherent indices select := by
    rw [variableRestriction_realizedType]
    rfl

@[simp]
theorem realized_finiteType (tuple : ∀ i, M.Carrier (sorts i)) (n : ℕ) (indices : Fin n → I) :
    (realized tuple).finiteType n indices =
      realizedType M (fun _ a => a) (fun j => tuple (indices j)) := rfl

@[simp]
theorem automorphism_smul_realized (σ : Isomorphism M M) (tuple : ∀ i, M.Carrier (sorts i)) :
    σ • realized tuple = realized (fun i => σ (sorts i) (tuple i)) := by
  apply IndexedGlobalType.ext sorts
  intro n indices
  exact automorphism_smul_realizedType σ (fun j => tuple (indices j))

end IndexedGlobalType

end

end ContinuousLogic.CompleteTypeSpace
