import ConditionalKernelsNondividing.CompactKernelFragmentation
import ConditionalKernelsNondividing.StableTypePairing
import ConditionalKernelsNondividing.FragmentedInvariantCompactness

/-! Fragmentation and compact invariant families of stable formula sections.

Compact kernel fragmentation applies to the separately continuous stable
pairing. Thus the fragmentation hypothesis in the minimal-action argument
is a theorem for stable sections. Closedness for the uniform metric then
upgrades its totally bounded invariant family to a compact one.
-/

namespace ContinuousLogic

open Set
open scoped BoundedContinuousFunction

universe u v w x y

/-- A compact pointwise continuous family of continuous functions is
fragmented by the uniform metric. -/
theorem fragmented_boundedContinuousSections
    {A B Z : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [CompactSpace B] [MetricSpace Z]
    (f : A → B →ᵇ Z) (hpoint : ∀ b, Continuous (fun a => f a b))
    (K : Set A) (hK : IsClosed K) (hne : K.Nonempty) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set A, IsOpen U ∧ (K ∩ U).Nonempty ∧
      ∀ a ∈ K ∩ U, ∀ a' ∈ K ∩ U, dist (f a) (f a') < ε := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨a, ha⟩ := hne
  obtain ⟨V, hV, ⟨p, hp⟩, _, hdiam⟩ := CompactKernel.exists_uniform_small_row_patch
    (fun a : K => fun b => f a.val b)
    (fun b => (hpoint b).comp continuous_subtype_val)
    (fun a => (f a.val).continuous)
    (show 0 < ε / 2 by linarith) univ isOpen_univ ⟨⟨a, ha⟩, mem_univ _⟩
  obtain ⟨U, hU, heq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV
  have hmem (a : K) : a.val ∈ U ↔ a ∈ V := by
    change a ∈ Subtype.val ⁻¹' U ↔ a ∈ V
    rw [heq]
  refine ⟨U, hU, ⟨p.val, p.property, (hmem p).mpr hp⟩, ?_⟩
  intro a ha a' ha'
  have hbound : dist (f a) (f a') ≤ ε / 2 :=
    (BoundedContinuousFunction.dist_le (show 0 ≤ ε / 2 by linarith)).mpr
      (fun b => (hdiam ⟨a, ha.1⟩ ((hmem _).mp ha.2)
        ⟨a', ha'.1⟩ ((hmem _).mp ha'.2) b).le)
  exact lt_of_le_of_lt hbound (by linarith)

namespace CompleteTypeSpace.FormulaSchema

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n}

/-- Stable formula sections have small uniform patches on every nonempty
logically closed family of global types. -/
theorem fragmented_stableSection (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (K : Set (OverModel M Γ)) (hK : IsClosed K) (hne : K.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set (OverModel M Γ), IsOpen U ∧ (K ∩ U).Nonempty ∧
      ∀ p ∈ K ∩ U, ∀ q ∈ K ∩ U,
        dist (θ.stableSection hstable p) (θ.stableSection hstable q) < ε :=
  fragmented_boundedContinuousSections (θ.stableSection hstable)
    (θ.continuous_stablePairing_left hstable) K hK hne ε hε

/-- Every nonempty closed invariant set of types contains an invariant
closed subset whose stable sections form a compact metric family, provided
the action preserves their distance. The action is supplied explicitly. -/
theorem exists_invariant_closed_compact_stableSections
    {G : Type y} [Group G] [MulAction G (OverModel M Γ)]
    [ContinuousConstSMul G (OverModel M Γ)]
    (θ : FormulaSchema Γ) (hstable : HasStableFormulas M)
    (hdist : ∀ (g : G) (p q : OverModel M Γ),
      dist (θ.stableSection hstable (g • p)) (θ.stableSection hstable (g • q)) =
        dist (θ.stableSection hstable p) (θ.stableSection hstable q))
    (C : Set (OverModel M Γ)) (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hCinv : ∀ (g : G) (p : OverModel M Γ), p ∈ C → g • p ∈ C) :
    ∃ K : Set (OverModel M Γ), K ⊆ C ∧ IsClosed K ∧ K.Nonempty ∧
      (∀ (g : G) (p : OverModel M Γ), p ∈ K → g • p ∈ K) ∧
      IsCompact (θ.stableSection hstable '' K) := by
  obtain ⟨K, hKC, hKclosed, hKne, hKinv, htotal⟩ :=
    exists_invariant_closed_totallyBounded_image_of_fragmented
      (θ.stableSection hstable) hdist (θ.fragmented_stableSection hstable) C hCclosed hCne hCinv
  exact ⟨K, hKC, hKclosed, hKne, hKinv,
    θ.isCompact_image_stableSection_of_totallyBounded hstable K hKclosed htotal⟩

/-- One invariant closed set works simultaneously for every formula schema
in the fixed object context. Its minimality is independent of the formula. -/
theorem exists_invariant_closed_simultaneously_compact_stableSections
    {G : Type y} [Group G] [MulAction G (OverModel M Γ)]
    [ContinuousConstSMul G (OverModel M Γ)]
    (hstable : HasStableFormulas M)
    (hdist : ∀ (θ : FormulaSchema Γ) (g : G) (p q : OverModel M Γ),
      dist (θ.stableSection hstable (g • p)) (θ.stableSection hstable (g • q)) =
        dist (θ.stableSection hstable p) (θ.stableSection hstable q))
    (C : Set (OverModel M Γ)) (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hCinv : ∀ (g : G) (p : OverModel M Γ), p ∈ C → g • p ∈ C) :
    ∃ K : Set (OverModel M Γ), K ⊆ C ∧ IsClosed K ∧ K.Nonempty ∧
      (∀ (g : G) (p : OverModel M Γ), p ∈ K → g • p ∈ K) ∧
      ∀ θ : FormulaSchema Γ, IsCompact (θ.stableSection hstable '' K) := by
  obtain ⟨K, hKC, hKclosed, hKne, hKinv, hminimal⟩ :=
    exists_minimal_invariant_closed_subset C hCclosed hCne hCinv
  refine ⟨K, hKC, hKclosed, hKne, hKinv, ?_⟩
  intro θ
  apply θ.isCompact_image_stableSection_of_totallyBounded hstable K hKclosed
  exact totallyBounded_image_of_minimal_invariant_closed_small_open
    (θ.stableSection hstable) (hdist θ) K hKclosed hKinv hminimal
    (θ.fragmented_stableSection hstable K hKclosed hKne)

end CompleteTypeSpace.FormulaSchema

end ContinuousLogic
