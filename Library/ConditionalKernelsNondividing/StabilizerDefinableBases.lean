import ConditionalKernelsNondividing.IndexedStationaryTypes

/-! A real stabilizer family detects every real definability base of a global type. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
    {κ : Cardinal.{max u v w x}}

/-- Fixing a family over a small base is equivalent to containment in its definable
closure. The family being fixed may have arbitrary cardinality. -/
theorem fixesFamily_iff_subset_definableClosure
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (B S : ∀ s, Set (U.Carrier s))
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ) :
    (∀ σ : Isomorphism U.toPrestructure U.toPrestructure, σ.Fixes B → σ.Fixes S) ↔
      ∀ s, S s ⊆ definableClosure U B s := by
  constructor
  · intro h s point hp
    apply automorphismFixedPoints_subset_definableClosure hsat hhom hκ B s hB
    intro σ hσ
    exact h σ hσ s point hp
  · intro h σ hσ s point hp
    exact σ.fixed_of_mem_definableClosure hσ (h s hp)

/-- A global type whose stabilizer is the pointwise stabilizer of `S` is invariant
over a small real base exactly when that base defines every member of `S`. -/
theorem isInvariantOver_iff_stabilizerBase_subset_definableClosure
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (B S : ∀ s, Set (U.Carrier s))
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S) :
    IsInvariantOver (liftedSubsetParameter U B) q ↔ ∀ s, S s ⊆ definableClosure U B s := by
  rw [← fixesFamily_iff_subset_definableClosure hsat hhom hκ B S hB]
  constructor
  · intro hq σ hσ
    exact (hS σ).mp (hq σ (fun s p => hσ s p.down.1 p.down.2))
  · intro h σ hσ
    exact (hS σ).mpr (h σ (fun s p hp => hσ s (ULift.up ⟨p, hp⟩)))

/-- The same definable-base test applies to a coherent indexed type, using the
common stabilizer of all finite restrictions. No bound on the tuple or `S` is needed. -/
theorem IndexedGlobalType.isInvariantOver_iff_stabilizerBase_subset_definableClosure
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (B S : ∀ s, Set (U.Carrier s))
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S) :
    (∀ n indices, IsInvariantOver (liftedSubsetParameter U B) (q.finiteType n indices)) ↔
      ∀ s, S s ⊆ definableClosure U B s := by
  rw [← fixesFamily_iff_subset_definableClosure hsat hhom hκ B S hB]
  constructor
  · intro hq σ hσ
    exact (hS σ).mp (fun n indices => hq n indices σ (fun s p => hσ s p.down.1 p.down.2))
  · intro h n indices σ hσ
    exact (hS σ).mpr (h σ (fun s p hp => hσ s (ULift.up ⟨p, hp⟩))) n indices

end

end ContinuousLogic.CompleteTypeSpace
