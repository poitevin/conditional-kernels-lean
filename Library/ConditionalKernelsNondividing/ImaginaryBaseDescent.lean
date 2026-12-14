import ConditionalKernelsNondividing.StabilizerDefinableBases
import ConditionalKernelsNondividing.IndexedQuotientTypes
import ConditionalKernelsNondividing.CountableQuotientHomogeneity
import ConditionalKernelsNondividing.CountableQuotientStability

/-! Real canonical-base families descend over arbitrary small mixed imaginary bases. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x z b

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "V" => expandStructure F U δ h

private theorem fixed_iff_formulaValues {K : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} K} {n : ℕ} {Γ : Context K n}
    (q : OverModel M Γ) (σ : Isomorphism M M) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q ↔
      ∀ φ : ParameterizedFormula K M.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ := by
  constructor
  · intro heq φ
    have hv := congrFun (congrArg Subtype.val heq) φ
    rw [pullbackAlong_val] at hv
    exact hv
  · intro hv
    apply CompleteTypeSpace.ext
    intro φ
    rw [pullbackAlong_val]
    exact hv φ

/-- The real canonical-base stabilizer also controls every automorphism of the
completed quotient expansion, including those tested over mixed imaginary bases. -/
theorem interpretType_stabilizer_iff
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (S : ∀ s, Set (U.Carrier s))
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S)
    (τ : Isomorphism (V).toPrestructure (V).toPrestructure) :
    (∀ φ : ParameterizedFormula (signature F) (V).Carrier (Sum.inl ∘ Γ),
      (interpretType F δ h hδ q).1 (φ.reindexParameters (fun s p => τ s p)) =
        (interpretType F δ h hδ q).1 φ) ↔ τ.Fixes (realBase F δ h S) := by
  have heq := mapAutomorphism_restrictAutomorphism F δ h hδ τ
  have hfixed :
      pullbackAlong (ElementaryEmbedding.ofIsomorphism τ) (interpretType F δ h hδ q) =
          interpretType F δ h hδ q ↔
      pullbackAlong (ElementaryEmbedding.ofIsomorphism (restrictAutomorphism F δ h τ)) q = q := by
    simpa only [heq] using interpretType_fixed_iff F δ h hδ (restrictAutomorphism F δ h τ) q
  exact (fixed_iff_formulaValues (interpretType F δ h hδ q) τ).symm.trans
    (hfixed.trans ((fixed_iff_formulaValues q (restrictAutomorphism F δ h τ)).trans
      ((hS (restrictAutomorphism F δ h τ)).trans (fixes_realBase_iff F δ h S τ).symm)))

variable {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)

private theorem liftedInfinite {ρ : Cardinal.{b}} (hρ : Cardinal.aleph0 < ρ) :
    Cardinal.aleph0 ≤ Cardinal.lift.{a} ρ := by
  have hlt : Cardinal.aleph0 < Cardinal.lift.{a} ρ := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.2 hρ : Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{b}) <
        Cardinal.lift.{a} ρ)
  exact hlt.le

include hsat hhom hκ in
/-- Over any small family of real and imaginary parameters E, the interpreted
global type is invariant exactly when its real canonical family belongs to
dcl(E). No existence of invariant extensions over E is assumed. -/
theorem interpretType_isInvariantOver_iff_stabilizerBase_subset_definableClosure
    (E : ∀ s, Set ((V).Carrier s))
    (hE : Cardinal.mk (Σ s, LiftedSubsetNames V E s) < Cardinal.lift.{a} κ)
    (S : ∀ s, Set (U.Carrier s))
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S) :
    IsInvariantOver (liftedSubsetParameter V E) (interpretType F δ h hδ q) ↔
      ∀ s, realBase F δ h S s ⊆ definableClosure V E s :=
  isInvariantOver_iff_stabilizerBase_subset_definableClosure
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ)
    (liftedInfinite hκ) E (realBase F δ h S) hE (interpretType F δ h hδ q)
    (interpretType_stabilizer_iff F δ h hδ q S hS)

include hsat hhom hκ in
/-- The same descent criterion holds for an arbitrary coherent indexed global
type and every small mixed imaginary base, with no bound on the index set. -/
theorem interpretIndexedType_isInvariantOver_iff_stabilizerBase_subset_definableClosure
    (E : ∀ s, Set ((V).Carrier s))
    (hE : Cardinal.mk (Σ s, LiftedSubsetNames V E s) < Cardinal.lift.{a} κ)
    (S : ∀ s, Set (U.Carrier s))
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S) :
    (∀ n indices, IsInvariantOver (liftedSubsetParameter V E)
      ((interpretIndexedType F δ h hδ q).finiteType n indices)) ↔
      ∀ s, realBase F δ h S s ⊆ definableClosure V E s :=
  IndexedGlobalType.isInvariantOver_iff_stabilizerBase_subset_definableClosure
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ)
    (liftedInfinite hκ) E (realBase F δ h S) hE (interpretIndexedType F δ h hδ q)
    (interpretIndexedType_stabilizer_iff F δ h hδ q S hS)

include hsat hhom hκ in
/-- With stable real formulas, definability over an arbitrary small mixed base
is equivalent to that base defining the real canonical family. -/
theorem interpretType_definable_iff_stabilizerBase_subset_definableClosure
    (hstable : HasStableFormulas U.toPrestructure)
    (E : ∀ s, Set ((V).Carrier s))
    (hE : Cardinal.mk (Σ s, LiftedSubsetNames V E s) < Cardinal.lift.{a} κ)
    (S : ∀ s, Set (U.Carrier s))
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S) :
    HasDefinableFormulaSections (liftedSubsetParameter V E) (interpretType F δ h hδ q) ↔
      ∀ s, realBase F δ h S s ⊆ definableClosure V E s :=
  (isInvariantOver_iff_hasDefinableFormulaSections
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ)
    (liftedInfinite hκ) hE (hasStableFormulas_expand F δ h hδ hstable)).symm.trans
      (interpretType_isInvariantOver_iff_stabilizerBase_subset_definableClosure
        F δ h hδ hsat hhom hκ E hE S q hS)

include hsat hhom hκ in
/-- Definitions of every finite interpreted restriction over a small mixed base
are detected by its defining the common real canonical family. -/
theorem interpretIndexedType_definable_iff_stabilizerBase_subset_definableClosure
    (hstable : HasStableFormulas U.toPrestructure)
    (E : ∀ s, Set ((V).Carrier s))
    (hE : Cardinal.mk (Σ s, LiftedSubsetNames V E s) < Cardinal.lift.{a} κ)
    (S : ∀ s, Set (U.Carrier s))
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S) :
    (∀ n indices, HasDefinableFormulaSections (liftedSubsetParameter V E)
      ((interpretIndexedType F δ h hδ q).finiteType n indices)) ↔
      ∀ s, realBase F δ h S s ⊆ definableClosure V E s := by
  have hcriterion := interpretIndexedType_isInvariantOver_iff_stabilizerBase_subset_definableClosure
    F δ h hδ hsat hhom hκ E hE S q hS
  have hfinite (n : ℕ) (indices : Fin n → I) :
      IsInvariantOver (liftedSubsetParameter V E) ((interpretIndexedType F δ h hδ q).finiteType n indices) ↔
      HasDefinableFormulaSections (liftedSubsetParameter V E)
        ((interpretIndexedType F δ h hδ q).finiteType n indices) :=
    isInvariantOver_iff_hasDefinableFormulaSections
      (isSaturated_expand F hsat hκ δ h hδ)
      (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ)
      (liftedInfinite hκ) hE (hasStableFormulas_expand F δ h hδ hstable)
  exact ⟨fun hdefs => hcriterion.mp (fun n indices => (hfinite n indices).mpr (hdefs n indices)),
    fun hsub n indices => (hfinite n indices).mp ((hcriterion.mpr hsub) n indices)⟩

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
