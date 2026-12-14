import ConditionalKernelsNondividing.StableSectionAutomorphisms

/-! Compact section families extending any type over named parameters.

The global extensions of a given parameter type form a nonempty closed
fiber. Actual automorphisms fixing those parameters preserve the fiber.
Minimal invariant selection therefore supplies one family of extensions
with compact stable sections simultaneously for every formula schema.
Turning this compactness into algebraic definition parameters is a separate
step; no nonforking-existence conclusion is asserted here.
-/

namespace ContinuousLogic.CompleteTypeSpace

open Set

universe u v w x y

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {Names : L.SortType → Type y}

/-- All global extensions of a complete type over a named parameter family. -/
def extensionFiber (base : ∀ sort, Names sort → M.Carrier sort)
    (p : CompleteTypeSpace M base Γ) : Set (OverModel M Γ) :=
  {q | parameterRestriction base M (fun _ a => a) q = p}

theorem isClosed_extensionFiber (base : ∀ sort, Names sort → M.Carrier sort)
    (p : CompleteTypeSpace M base Γ) : IsClosed (extensionFiber base p) :=
  isClosed_singleton.preimage (continuous_parameterRestriction base M (fun _ a => a))

theorem nonempty_extensionFiber (base : ∀ sort, Names sort → M.Carrier sort)
    (p : CompleteTypeSpace M base Γ) : (extensionFiber base p).Nonempty :=
  parameterRestriction_surjective base M (fun _ a => a) p

/-- A base-fixing automorphism preserves the restriction of every global type. -/
theorem parameterRestriction_automorphism_smul_of_fixing
    (base : ∀ sort, Names sort → M.Carrier sort) (σ : Isomorphism M M)
    (hσ : ∀ sort a, σ sort (base sort a) = base sort a) (q : OverModel M Γ) :
    parameterRestriction base M (fun _ a => a) (σ • q) =
      parameterRestriction base M (fun _ a => a) q := by
  have hinv (sort : L.SortType) (a : Names sort) :
      σ⁻¹ sort (base sort a) = base sort a := by
    have h := congrArg (fun b => σ⁻¹ sort b) (hσ sort a)
    simpa only [Isomorphism.inv_apply_apply] using h.symm
  apply CompleteTypeSpace.ext
  intro φ
  change (σ • q).1 (φ.reindexParameters base) = q.1 (φ.reindexParameters base)
  rw [automorphism_smul_apply]
  rw [reindexParameters_reindexParameters]
  have hnames : (fun sort a => σ⁻¹ sort (base sort a)) = base := by
    funext sort a
    exact hinv sort a
  rw [hnames]

/-- Every parameter type has a nonempty closed family of global extensions
invariant under its genuine base-fixing automorphisms, with compact stable
sections for all formula schemas on that same family. There are no size,
saturation, homogeneity, or weak-code hypotheses. -/
theorem exists_compact_stableSection_extension_family
    (hstable : HasStableFormulas M) (base : ∀ sort, Names sort → M.Carrier sort)
    (p : CompleteTypeSpace M base Γ) :
    ∃ K : Set (OverModel M Γ), IsClosed K ∧ K.Nonempty ∧
      (∀ q ∈ K, parameterRestriction base M (fun _ a => a) q = p) ∧
      (∀ (σ : Isomorphism.fixingSubgroup (fun sort => range (base sort)))
        (q : OverModel M Γ), q ∈ K → σ.val • q ∈ K) ∧
      ∀ θ : FormulaSchema Γ, IsCompact (θ.stableSection hstable '' K) := by
  have hCinv : ∀ (σ : Isomorphism.fixingSubgroup (fun sort => range (base sort)))
      (q : OverModel M Γ), q ∈ extensionFiber base p → σ.val • q ∈ extensionFiber base p := by
    intro σ q hq
    exact (parameterRestriction_automorphism_smul_of_fixing base σ.val
      (fun sort a => σ.property sort (base sort a) ⟨a, rfl⟩) q).trans hq
  obtain ⟨K, hKC, hKclosed, hKne, hKinv, hcompact⟩ :=
    FormulaSchema.exists_automorphism_invariant_closed_compact_stableSections
      hstable (fun sort => range (base sort)) (extensionFiber base p)
      (isClosed_extensionFiber base p) (nonempty_extensionFiber base p) hCinv
  exact ⟨K, hKclosed, hKne, (fun q hq => hKC hq), hKinv, hcompact⟩

end ContinuousLogic.CompleteTypeSpace
