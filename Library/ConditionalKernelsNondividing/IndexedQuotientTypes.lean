import ConditionalKernelsNondividing.IndexedTypeRealization
import ConditionalKernelsNondividing.CountableQuotientStationarity

/-! Coherent indexed types and their stabilizers in countable quotient expansions. -/

namespace ContinuousLogic

noncomputable section

universe u v w a x y z

namespace CompleteTypeSpace.IndexedGlobalType

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType M sorts)

/-- Fixing an indexed type is equivalent to fixing the values of every finite formula. -/
theorem pullback_eq_iff_formulas (σ : Isomorphism M M) :
    (∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) (q.finiteType n indices) =
      q.finiteType n indices) ↔
    (∀ n indices (φ : ParameterizedFormula L M.Carrier (sorts ∘ indices)),
      (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
        (q.finiteType n indices).1 φ) := by
  constructor
  · intro h n indices φ
    have hv := congrFun (congrArg Subtype.val (h n indices)) φ
    rw [pullbackAlong_val] at hv
    exact hv
  · intro h n indices
    apply CompleteTypeSpace.ext
    intro φ
    rw [pullbackAlong_val]
    exact h n indices φ

end CompleteTypeSpace.IndexedGlobalType

namespace CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

variable {L : Signature.{u, v, w}} {ι : Type a}
    {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
    (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

/-- Lift an object-variable renaming into the real sorts of the quotient expansion. -/
def realRenaming {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    (rename : Context.Renaming Γ Δ) :
    Context.Renaming (L := signature F) (Sum.inl ∘ Γ) (Sum.inl ∘ Δ) :=
  fun v => match v with
    | .ofIndex i => (realLanguage F).liftVariable (rename (.ofIndex i))

private theorem realVariable_lookup {n : ℕ} {Γ : Context L n} {s : L.SortType}
    {δN : Distances F N} {hN : Approximates F δN}
    (v : Context.Variable Γ s) (tuple : N.Assignment Γ) :
    ((realLanguage F).liftVariable v).lookup (realAssignment F δN hN tuple) = v.lookup tuple := by
  cases v
  rfl

theorem typeOverExpansionInExtension_variableRestriction
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    (rename : Context.Renaming Γ Δ) (e : ElementaryEmbedding M N) (tuple : N.Assignment Δ) :
    variableRestriction (realRenaming F rename) (expand F δ h) (fun _ p => p)
      (typeOverExpansionInExtension F δ h hδ e tuple) =
    typeOverExpansionInExtension F δ h hδ e
      (fun j => (rename (.ofIndex j)).lookup tuple) := by
  unfold typeOverExpansionInExtension
  rw [variableRestriction_typeOfElementaryExtension]
  congr 1
  funext j
  exact realVariable_lookup F (rename (.ofIndex j)) tuple

/-- Interpretation of real global types commutes with every finite variable selection. -/
theorem interpretType_variableRestriction
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    (rename : Context.Renaming Γ Δ) (q : OverModel M Δ) :
    variableRestriction (realRenaming F rename) (expand F δ h) (fun _ p => p)
      (interpretType F δ h hδ q) =
    interpretType F δ h hδ (variableRestriction rename M (fun _ p => p) q) := by
  have heq : typeOfElementaryExtension (parameter := fun _ p => p)
      (ultrapowerElementaryEmbedding q) (ultrapowerTuple q) = q := by
    apply Subtype.ext
    exact realizedCompleteTypeProfile_ultrapowerTuple q
  rw [← heq]
  simp only [interpretType_typeOfElementaryExtension,
    typeOverExpansionInExtension_variableRestriction, variableRestriction_typeOfElementaryExtension]

theorem realRenaming_indexedRenaming {I : Type z} (sorts : I → L.SortType)
    {m n : ℕ} (indices : Fin n → I) (select : Fin m → Fin n) :
    (fun {s} => realRenaming F (indexedRenaming sorts indices select) (sort := s)) =
      (fun {s} => indexedRenaming (L := signature F) (Sum.inl ∘ sorts) indices select (sort := s)) := by
  funext s v
  cases v
  rfl

/-- Interpret an indexed real global type over every sort of the quotient expansion.
Coherence of all its finite restrictions is preserved. -/
def interpretIndexedType {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType M sorts) : IndexedGlobalType (expand F δ h) (Sum.inl ∘ sorts) where
  finiteType n indices := interpretType F δ h hδ (q.finiteType n indices)
  coherent indices select := by
    rw [← realRenaming_indexedRenaming F sorts indices select]
    exact (interpretType_variableRestriction F δ h hδ (indexedRenaming sorts indices select)
      (q.finiteType _ indices)).trans (congrArg (interpretType F δ h hδ) (q.coherent indices select))

/-- For every automorphism of the expansion, fixing the interpreted indexed type
is equivalent to fixing the real indexed type under its real restriction. -/
theorem interpretIndexedType_fixed_iff {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType M sorts) (τ : Isomorphism (expand F δ h) (expand F δ h)) :
    (∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism τ)
      ((interpretIndexedType F δ h hδ q).finiteType n indices) =
        (interpretIndexedType F δ h hδ q).finiteType n indices) ↔
    (∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism (restrictAutomorphism F δ h τ))
      (q.finiteType n indices) = q.finiteType n indices) := by
  have heq := mapAutomorphism_restrictAutomorphism F δ h hδ τ
  have hfinite (n : ℕ) (indices : Fin n → I) :
      pullbackAlong (ElementaryEmbedding.ofIsomorphism τ)
        (interpretType F δ h hδ (q.finiteType n indices)) =
          interpretType F δ h hδ (q.finiteType n indices) ↔
      pullbackAlong (ElementaryEmbedding.ofIsomorphism (restrictAutomorphism F δ h τ))
        (q.finiteType n indices) = q.finiteType n indices := by
    simpa only [heq] using interpretType_fixed_iff F δ h hδ
      (restrictAutomorphism F δ h τ) (q.finiteType n indices)
  exact ⟨fun h n indices => (hfinite n indices).mp (h n indices),
    fun h n indices => (hfinite n indices).mpr (h n indices)⟩

theorem fixes_realBase_iff (C : ∀ s, Set (M.Carrier s))
    (τ : Isomorphism (expand F δ h) (expand F δ h)) :
    τ.Fixes (realBase F δ h C) ↔ (restrictAutomorphism F δ h τ).Fixes C := by
  refine ⟨restrictAutomorphism_fixes F δ h τ, ?_⟩
  intro hfix s p hp
  cases s with
  | inl r => exact hfix r p hp
  | inr i => exact False.elim hp

/-- An indexed real canonical-base stabilizer remains the same real-base stabilizer
over all completed imaginary parameters, for all expansion automorphisms. -/
theorem interpretIndexedType_stabilizer_iff {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType M sorts) (C : ∀ s, Set (M.Carrier s))
    (hC : ∀ σ : Isomorphism M M,
      (∀ n indices (φ : ParameterizedFormula L M.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes C)
    (τ : Isomorphism (expand F δ h) (expand F δ h)) :
    (∀ n indices (φ : ParameterizedFormula (signature F) (expand F δ h).Carrier
        ((Sum.inl ∘ sorts) ∘ indices)),
      ((interpretIndexedType F δ h hδ q).finiteType n indices).1
        (φ.reindexParameters (fun s p => τ s p)) =
      ((interpretIndexedType F δ h hδ q).finiteType n indices).1 φ) ↔
      τ.Fixes (realBase F δ h C) :=
  ((interpretIndexedType F δ h hδ q).pullback_eq_iff_formulas τ).symm.trans
    ((interpretIndexedType_fixed_iff F δ h hδ q τ).trans
      ((q.pullback_eq_iff_formulas (restrictAutomorphism F δ h τ)).trans
        ((hC (restrictAutomorphism F δ h τ)).trans (fixes_realBase_iff F δ h C τ).symm)))

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
