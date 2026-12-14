import ConditionalKernelsNondividing.StableStationaryExtensions
import ConditionalKernelsNondividing.TypeAutomorphismAction

/-! Transport invariant extensions to prescribed types over a preserved
larger base. This uses conjugacy, without identifying algebraic and
definable closure or assuming all types invariant over the smaller base. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {D : ∀ s, Set (U.Carrier s)}

local notation "U₀" => U.toPrestructure
local notation "named(" B ")" => liftedSubsetParameter U B
local notation "restrictTo(" B ")" => parameterRestriction named(B) U₀ (fun _ a => a)

/-- Invariance is exactly fixation under the genuine automorphism action. -/
theorem isInvariantOver_iff_fixedBy_baseAutomorphisms (q : OverModel U₀ Γ) :
    IsInvariantOver named(D) q ↔
      ∀ σ : Isomorphism U₀ U₀, σ.Fixes D → σ • q = q := by
  constructor
  · intro hq σ hσ
    have hinv : σ⁻¹.Fixes D := (Isomorphism.fixingSubgroup D).inv_mem hσ
    apply CompleteTypeSpace.ext
    intro φ
    rw [automorphism_smul_apply]
    exact hq σ⁻¹ (fun s name => hinv s name.down.1 name.down.2) φ
  · intro hq σ hσ φ
    have hfix : σ.Fixes D := fun s a ha => hσ s (ULift.up ⟨a, ha⟩)
    have hinv : σ⁻¹.Fixes D := (Isomorphism.fixingSubgroup D).inv_mem hfix
    have he := congrArg (fun p : OverModel U₀ Γ => p.1 φ) (hq σ⁻¹ hinv)
    simpa only [automorphism_smul_apply, inv_inv] using he

/-- Conjugating an invariant type preserves invariance over a family
that the conjugating automorphism maps into itself. -/
theorem IsInvariantOver.automorphism_smul_of_preserves
    {q : OverModel U₀ Γ} (hq : IsInvariantOver named(D) q)
    (σ : Isomorphism U₀ U₀) (hσ : ∀ s a, a ∈ D s → σ s a ∈ D s) :
    IsInvariantOver named(D) (σ • q) := by
  apply (isInvariantOver_iff_fixedBy_baseAutomorphisms _).mpr
  intro τ hτ
  have hconj : (σ⁻¹ * τ * σ).Fixes D := by
    intro s a ha
    simp only [Isomorphism.mul_apply, hτ s (σ s a) (hσ s a ha),
      Isomorphism.inv_apply_apply]
  have hfixed := (isInvariantOver_iff_fixedBy_baseAutomorphisms q).mp hq _ hconj
  have he : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
  rw [← mul_smul, he, mul_smul, hfixed]

/-- A realized restriction transports along any automorphism preserving
the named family in the inverse direction. -/
theorem restriction_automorphism_smul_of_realized
    (σ : Isomorphism U₀ U₀)
    (hσ : ∀ s a, a ∈ D s → σ⁻¹ s a ∈ D s)
    (q : OverModel U₀ Γ) (a : U.Assignment Γ)
    (ha : restrictTo(D) q = realizedType U₀ named(D) a) :
    restrictTo(D) (σ • q) =
      realizedType U₀ named(D) (σ.toEmbedding.mapAssignment a) := by
  let inverseName (s : L.SortType) (d : LiftedSubsetNames U D s) : LiftedSubsetNames U D s :=
    ULift.up ⟨σ⁻¹ s d.down.1, hσ s d.down.1 d.down.2⟩
  apply CompleteTypeSpace.ext
  intro φ
  have hv := congrFun (congrArg Subtype.val ha) (φ.reindexParameters inverseName)
  have hiso := ParameterizedFormula.value_isomorphism σ
    (fun s d => named(D) s (inverseName s d)) named(D)
    (fun s d => Isomorphism.apply_inv_apply σ s d.down.1) φ a
  change (σ • q).1 (φ.reindexParameters named(D)) =
    φ.value U₀ named(D) (σ.toEmbedding.mapAssignment a)
  rw [automorphism_smul_apply, reindexParameters_reindexParameters]
  change q.1 ((φ.reindexParameters inverseName).reindexParameters named(D)) =
    (φ.reindexParameters inverseName).value U₀ named(D) a at hv
  rw [reindexParameters_reindexParameters, ParameterizedFormula.value_reindexParameters] at hv
  exact hv.trans hiso

/-- One invariant-over-D extension of each A-type suffices to extend
EVERY prescribed D-type, when those D-types are realized and conjugate
over A. No invariant-over-A extension is assumed. -/
theorem exists_invariantExtension_over_preserved_of_realized
    {A : ∀ s, Set (U.Carrier s)} (hAD : ∀ s, A s ⊆ D s)
    (hrealize : Function.Surjective (realizedType (domain := Γ) U₀ named(D)))
    (htransitive : ∀ a b, TuplesHaveSameTypeOver U A Γ a b →
      ∃ σ : Isomorphism U₀ U₀, σ.Fixes A ∧ σ.toEmbedding.mapAssignment a = b)
    (hpreserved : ∀ σ : Isomorphism U₀ U₀, σ.Fixes A →
      ∀ s a, a ∈ D s → σ s a ∈ D s)
    (hexists : ∀ b : U.Assignment Γ, ∃ q : OverModel U₀ Γ,
      IsInvariantOver named(D) q ∧ restrictTo(A) q = realizedType U₀ named(A) b)
    (p : CompleteTypeSpace U₀ named(D) Γ) :
    ∃ q : OverModel U₀ Γ, IsInvariantOver named(D) q ∧ restrictTo(D) q = p := by
  obtain ⟨b, hb⟩ := hrealize p
  obtain ⟨q, hq, hqb⟩ := hexists b
  obtain ⟨a, ha⟩ := hrealize (restrictTo(D) q)
  have hsame : TuplesHaveSameTypeOver U A Γ a b := by
    have he := congrArg (subsetRestriction hAD) ha
    rw [subsetRestriction_restrictGlobal, hqb] at he
    exact (parameterRestriction_realizedType (subsetNameInclusion hAD) U₀ named(D) a).symm.trans he
  obtain ⟨σ, hfix, hσ⟩ := htransitive a b hsame
  have hfixinv : σ⁻¹.Fixes A := (Isomorphism.fixingSubgroup A).inv_mem hfix
  refine ⟨σ • q, hq.automorphism_smul_of_preserves σ (hpreserved σ hfix), ?_⟩
  have he := restriction_automorphism_smul_of_realized σ (hpreserved σ⁻¹ hfixinv) q a ha.symm
  simpa only [hσ, hb] using he

end
end ContinuousLogic.CompleteTypeSpace
