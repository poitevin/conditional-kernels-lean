import ConditionalKernelsNondividing.IndexedStationaryTypes

/-! Empty object contexts have a unique complete type over any named parameters. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {Names : L.SortType → Type z} {parameter : ∀ s, Names s → M.Carrier s}
    {Γ : Context L 0}

/-- Every complete type in an empty object context is the realized empty
type. No inhabited sort or model-theoretic hypotheses are required. -/
theorem eq_realizedType_empty (q : CompleteTypeSpace M parameter Γ) :
    q = realizedType M parameter (fun j => Fin.elim0 j) := by
  let empty : M.Assignment Γ := fun j => Fin.elim0 j
  have htuple (tuple : M.Assignment Γ) : tuple = empty := by
    funext j
    exact Fin.elim0 j
  have hrange : Set.range (realizedCompleteTypeProfile M parameter :
      M.Assignment Γ → CompleteTypeProfile L Names Γ) = {realizedCompleteTypeProfile M parameter empty} := by
    ext profile
    constructor
    · rintro ⟨tuple, rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg (realizedCompleteTypeProfile M parameter) (htuple tuple))
    · intro hp
      exact ⟨empty, (Set.mem_singleton_iff.mp hp).symm⟩
  have hq := q.property
  change q.1 ∈ closure (Set.range (realizedCompleteTypeProfile M parameter :
    M.Assignment Γ → CompleteTypeProfile L Names Γ)) at hq
  rw [hrange, closure_singleton] at hq
  exact Subtype.ext (Set.mem_singleton_iff.mp hq)

instance subsingleton_empty : Subsingleton (CompleteTypeSpace M parameter Γ) where
  allEq first second := (eq_realizedType_empty first).trans (eq_realizedType_empty second).symm

/-- Global empty types are invariant over every named base. -/
theorem isInvariantOver_empty {Base : L.SortType → Type z}
    (base : ∀ s, Base s → M.Carrier s) (q : OverModel M Γ) : IsInvariantOver base q := by
  intro σ _ φ
  have heq : pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q := Subsingleton.elim _ _
  have hv := congrFun (congrArg Subtype.val heq) φ
  rw [pullbackAlong_val] at hv
  exact hv

end

end ContinuousLogic.CompleteTypeSpace
