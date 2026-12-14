import ConditionalKernelsNondividing.TypeAutomorphismAction
import ConditionalKernelsNondividing.StableSectionFragmentation
import ConditionalKernelsNondividing.StableModelExtensionCoherence

/-! Automorphism transport of stable pairings and their uniform distances.

The stable pairing intertwines the actual automorphism actions on the two
global type spaces. Consequently the induced action preserves the uniform
distance of stable sections. Compact invariant families can therefore be
chosen for the genuine group fixing an arbitrary base pointwise.
-/

namespace ContinuousLogic.CompleteTypeSpace.FormulaSchema

open Set
open scoped BoundedContinuousFunction

universe u v w x

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n}

theorem sectionValue_automorphism_smul (θ : FormulaSchema Γ) (σ : Isomorphism M M)
    (p : OverModel M Γ) (b : M.Assignment θ.domain) :
    θ.sectionValue (σ • p) b =
      θ.sectionValue p ((σ⁻¹).toEmbedding.mapAssignment b) :=
  θ.sectionValue_pullbackAlong (ElementaryEmbedding.ofIsomorphism σ⁻¹) p b

/-- Moving the first type by an automorphism moves the second type by its
inverse. Equality on realized parameter types extends by density. -/
theorem stablePairing_smul_left (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (σ : Isomorphism M M) (p : OverModel M Γ) (q : OverModel M θ.domain) :
    θ.stablePairing hstable (σ • p) q = θ.stablePairing hstable p (σ⁻¹ • q) := by
  have heq := (denseRange_realizedType M (fun _ a => a) (domain := θ.domain)).equalizer
    (θ.continuous_stablePairing_right hstable (σ • p))
    ((θ.continuous_stablePairing_right hstable p).comp (continuous_const_smul σ⁻¹)) (by
      funext b
      simp only [Function.comp_apply, automorphism_smul_realizedType,
        stablePairing_realized_right, sectionValue_automorphism_smul])
  exact congrFun heq q

/-- The stable pairing is invariant when both types are moved together. -/
theorem stablePairing_smul (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (σ : Isomorphism M M) (p : OverModel M Γ) (q : OverModel M θ.domain) :
    θ.stablePairing hstable (σ • p) (σ • q) = θ.stablePairing hstable p q := by
  rw [stablePairing_smul_left, inv_smul_smul]

/-- Actual automorphisms preserve the uniform distance of stable sections. -/
theorem dist_stableSection_automorphism_smul (θ : FormulaSchema Γ)
    (hstable : HasStableFormulas M) (σ : Isomorphism M M) (p r : OverModel M Γ) :
    dist (θ.stableSection hstable (σ • p)) (θ.stableSection hstable (σ • r)) =
      dist (θ.stableSection hstable p) (θ.stableSection hstable r) := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le
      (f := θ.stableSection hstable (σ • p)) (g := θ.stableSection hstable (σ • r))
      (C := dist (θ.stableSection hstable p) (θ.stableSection hstable r)) dist_nonneg).mpr
    intro q
    change dist (θ.stablePairing hstable (σ • p) q)
      (θ.stablePairing hstable (σ • r) q) ≤ _
    rw [stablePairing_smul_left, stablePairing_smul_left]
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := θ.stableSection hstable p) (g := θ.stableSection hstable r) (σ⁻¹ • q)
  · apply (BoundedContinuousFunction.dist_le
      (f := θ.stableSection hstable p) (g := θ.stableSection hstable r)
      (C := dist (θ.stableSection hstable (σ • p))
        (θ.stableSection hstable (σ • r))) dist_nonneg).mpr
    intro q
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := θ.stableSection hstable (σ • p))
      (g := θ.stableSection hstable (σ • r)) (σ • q)
    simpa only [stableSection_apply, stablePairing_smul] using h

/-- The compact section family can be chosen for the genuine automorphisms
fixing any base. No abstract action or distance-invariance input is needed. -/
theorem exists_automorphism_invariant_closed_compact_stableSections
    (hstable : HasStableFormulas M) (A : ∀ sort, Set (M.Carrier sort))
    (C : Set (OverModel M Γ)) (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hCinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel M Γ),
      p ∈ C → σ.val • p ∈ C) :
    ∃ K : Set (OverModel M Γ), K ⊆ C ∧ IsClosed K ∧ K.Nonempty ∧
      (∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel M Γ),
        p ∈ K → σ.val • p ∈ K) ∧
      ∀ θ : FormulaSchema Γ, IsCompact (θ.stableSection hstable '' K) := by
  exact exists_invariant_closed_simultaneously_compact_stableSections
    (G := Isomorphism.fixingSubgroup A) hstable
    (fun θ σ p q => θ.dist_stableSection_automorphism_smul hstable σ.val p q)
    C hCclosed hCne hCinv

end ContinuousLogic.CompleteTypeSpace.FormulaSchema
