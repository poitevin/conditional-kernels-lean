import ConditionalKernelsNondividing.InvariantNondividing
import ContinuousLogic.Types.TypeAutomorphism
import ContinuousLogic.Types.AlgebraicElementaryExtension

/-! The transitive action step in stationarity from an invariant extension. -/

namespace ContinuousLogic
namespace CompleteTypeSpace

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {κ : Cardinal.{max u v w x}} {n : ℕ} {Γ : Context L n}

local notation "U₀" => Structure.toPrestructure U
local notation "TypesOver(" A ")" => CompleteTypeSpace U₀ (liftedSubsetParameter U A) Γ
local notation "GlobalTypes" => CompleteTypeSpace U₀ (fun _ a => a) Γ
local notation "restrictTo(" A ")" =>
  parameterRestriction (liftedSubsetParameter U A) U₀ (fun _ a => a)

/-- The inclusion of lifted names for one many-sorted subset into another. -/
def subsetNameInclusion {A D : ∀ r, Set (U.Carrier r)}
    (hAD : ∀ r, A r ⊆ D r) (r : L.SortType) (a : LiftedSubsetNames U A r) : LiftedSubsetNames U D r :=
  ULift.up ⟨a.down.1, hAD r a.down.2⟩

/-- Restriction of a complete type along inclusion of typed parameter
subsets. -/
def subsetRestriction {A D : ∀ r, Set (U.Carrier r)}
    (hAD : ∀ r, A r ⊆ D r) : TypesOver(D) → TypesOver(A) :=
  parameterRestriction (subsetNameInclusion hAD) U₀ (liftedSubsetParameter U D)

@[simp]
theorem subsetRestriction_restrictGlobal {A D : ∀ r, Set (U.Carrier r)}
    (hAD : ∀ r, A r ⊆ D r) (q : GlobalTypes) :
    subsetRestriction hAD (restrictTo(D) q) = restrictTo(A) q := by
  apply CompleteTypeSpace.ext
  intro φ
  change q.1 ((φ.reindexParameters (subsetNameInclusion hAD)).reindexParameters (liftedSubsetParameter U D)) =
    q.1 (φ.reindexParameters (liftedSubsetParameter U A))
  rw [reindexParameters_reindexParameters]
  rfl

/-- An invariant global type has a unique extension to a preserved parameter set
when the relevant types are realized and the base automorphisms act transitively. -/
theorem eq_restrictGlobal_of_invariant_of_preserved_of_realized
    {A D : ∀ r, Set (U.Carrier r)} (hAD : ∀ r, A r ⊆ D r)
    (hrealize : Function.Surjective (realizedType (domain := Γ) U₀ (liftedSubsetParameter U D)))
    (htransitive : ∀ a b, TuplesHaveSameTypeOver U A Γ a b →
      ∃ σ : Isomorphism U₀ U₀, σ.Fixes A ∧ σ.toEmbedding.mapAssignment a = b)
    (hpreserved : ∀ σ : Isomorphism U₀ U₀, σ.Fixes A → ∀ r a, a ∈ D r → σ r a ∈ D r)
    {q : GlobalTypes} (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {p : TypesOver(D)} (hp : subsetRestriction hAD p = restrictTo(A) q) :
    p = restrictTo(D) q := by
  let names := liftedSubsetParameter U D
  obtain ⟨a, ha⟩ := hrealize p
  obtain ⟨b, hb⟩ := hrealize (restrictTo(D) q)
  have hsame : TuplesHaveSameTypeOver U A Γ a b := by
    have heq : subsetRestriction hAD (realizedType U₀ names a) =
        subsetRestriction hAD (realizedType U₀ names b) := by
      rw [ha, hb, subsetRestriction_restrictGlobal]
      exact hp
    have hrestriction (c : U.toPrestructure.Assignment Γ) :
        subsetRestriction hAD (realizedType U₀ names c) =
          realizedType U₀ (liftedSubsetParameter U A) c :=
      parameterRestriction_realizedType (subsetNameInclusion hAD) U₀ names c
    exact (hrestriction a).symm.trans (heq.trans (hrestriction b))
  obtain ⟨σ, hfix, hσ⟩ := htransitive a b hsame
  let imageName (r : L.SortType) (d : LiftedSubsetNames U D r) : LiftedSubsetNames U D r :=
    ULift.up ⟨σ r d.down.1, hpreserved σ hfix r d.down.1 d.down.2⟩
  apply CompleteTypeSpace.ext
  intro φ
  have htransport := ParameterizedFormula.value_isomorphism σ names
    (fun r d => names r (imageName r d)) (fun _ _ => rfl) φ a
  rw [hσ] at htransport
  calc
    p.1 φ = φ.value U₀ names a := (congrFun (congrArg Subtype.val ha) φ).symm
    _ = (φ.reindexParameters imageName).value U₀ names b := by
      rw [ParameterizedFormula.value_reindexParameters]
      exact htransport
    _ = q.1 ((φ.reindexParameters imageName).reindexParameters names) :=
      congrFun (congrArg Subtype.val hb) (φ.reindexParameters imageName)
    _ = q.1 ((φ.reindexParameters names).reindexParameters (fun r d => σ r d)) := by
      rw [reindexParameters_reindexParameters, reindexParameters_reindexParameters]
      rfl
    _ = q.1 (φ.reindexParameters names) :=
      hq σ (fun r d => hfix r d.down.1 d.down.2) (φ.reindexParameters names)

/-- An invariant global type has a unique extension of its base type to
any small containing typed subset preserved by base-fixing automorphisms. -/
theorem eq_restrictGlobal_of_invariant_of_preserved
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    {A D : ∀ r, Set (U.Carrier r)} (hAD : ∀ r, A r ⊆ D r)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames U D r) < κ)
    (hpreserved : ∀ σ : Isomorphism U₀ U₀, σ.Fixes A → ∀ r a, a ∈ D r → σ r a ∈ D r)
    {q : GlobalTypes} (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {p : TypesOver(D)} (hp : subsetRestriction hAD p = restrictTo(A) q) :
    p = restrictTo(D) q :=
  eq_restrictGlobal_of_invariant_of_preserved_of_realized hAD
    (realizedType_surjective_of_isSaturated hsat (liftedSubsetParameter U D) hD)
    (fun a b => (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hinfinite A Γ a b hA).mp)
    hpreserved hq hp

/-- In a complete ambient model the algebraic closure is preserved by all base-fixing
automorphisms. Realization over the closure and transitivity over the base give uniqueness. -/
theorem eq_restrictGlobal_algebraicClosure_of_invariant_of_realized
    [∀ r, CompleteSpace (U.Carrier r)] (A : ∀ r, Set (U.Carrier r))
    (hrealize : Function.Surjective
      (realizedType (domain := Γ) U₀ (liftedSubsetParameter U (algebraicClosure U A))))
    (htransitive : ∀ a b, TuplesHaveSameTypeOver U A Γ a b →
      ∃ σ : Isomorphism U₀ U₀, σ.Fixes A ∧ σ.toEmbedding.mapAssignment a = b)
    {q : GlobalTypes} (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {p : TypesOver(algebraicClosure U A)}
    (hp : subsetRestriction (subset_algebraicClosure U A) p = restrictTo(A) q) :
    p = restrictTo(algebraicClosure U A) q := by
  apply eq_restrictGlobal_of_invariant_of_preserved_of_realized
    (subset_algebraicClosure U A) hrealize htransitive _ hq hp
  intro σ hfix r a ha
  let e := ElementaryEmbedding.ofIsomorphism σ
  have he (s : L.SortType) : e.parameterImage A s ⊆ A s := by
    rintro _ ⟨b, hb, rfl⟩
    change σ s b ∈ A s
    rw [hfix s b hb]
    exact hb
  exact algebraicClosure_mono U he r (e.map_mem_algebraicClosure A r a ha)

/-- In a complete ambient model the preserved subset in the uniqueness
theorem can be taken to be the algebraic closure of the base. -/
theorem eq_restrictGlobal_algebraicClosure_of_invariant
    [∀ r, CompleteSpace (U.Carrier r)]
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ)
    (hinfinite : Cardinal.aleph0 ≤ κ) (A : ∀ r, Set (U.Carrier r))
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hacl : Cardinal.mk (Σ r, LiftedSubsetNames U (algebraicClosure U A) r) < κ)
    {q : GlobalTypes} (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {p : TypesOver(algebraicClosure U A)}
    (hp : subsetRestriction (subset_algebraicClosure U A) p = restrictTo(A) q) :
    p = restrictTo(algebraicClosure U A) q :=
  eq_restrictGlobal_algebraicClosure_of_invariant_of_realized A
    (realizedType_surjective_of_isSaturated hsat (liftedSubsetParameter U (algebraicClosure U A)) hacl)
    (fun a b => (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hinfinite A Γ a b hA).mp) hq hp

/-- A global invariant extension yields stationarity over the small base
once the exact-condition extension criterion and uniqueness of invariant
extensions over the preserved algebraically closed base are available. -/
theorem existsUnique_nondividingExtension_of_invariant
    (hsat : IsSaturated U₀ κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    {A D B : ∀ r, Set (U.Carrier r)} (hAD : ∀ r, A r ⊆ D r) (hAB : ∀ r, A r ⊆ B r)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames U D r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames U B r) < κ)
    (hpreserved : ∀ σ : Isomorphism U₀ U₀, σ.Fixes A → ∀ r a, a ∈ D r → σ r a ∈ D r)
    (criterion : ExactValueInvariantExtensionCriterion (U := U)
      (liftedSubsetParameter U A) (liftedSubsetParameter U D) Γ)
    (hstationarity : ∀ {r s : GlobalTypes},
      IsInvariantOver (liftedSubsetParameter U D) r → IsInvariantOver (liftedSubsetParameter U D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    {q : GlobalTypes} (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    ∃! p : TypesOver(B), subsetRestriction hAB p = restrictTo(A) q ∧
      DoesNotDivideOverInExtensions (U := U) (liftedSubsetParameter U A) p := by
  have hnd : DoesNotDivideOver (liftedSubsetParameter U A) (restrictTo(B) q) :=
    IsInvariantOver.restriction_doesNotDivideOver hhom hcountable.le hA hB (liftedSubsetParameter U B) hq
  have hndExtension := (doesNotDivideOver_iff_inExtensions (U := U) hsat hcountable.le
    (indiscernibleTestNames_small hcountable hA hB) (liftedSubsetParameter U A) (restrictTo(B) q)).mp hnd
  refine ⟨restrictTo(B) q, ⟨subsetRestriction_restrictGlobal hAB q, hndExtension⟩, ?_⟩
  intro p hp
  obtain ⟨r, hr, hrB⟩ := (doesNotDivideOverInExtensions_iff_exists_invariantExtension hsat hhom
    hcountable hA hB (liftedSubsetParameter U A) (liftedSubsetParameter U D) criterion p).mp hp.2
  have hrA : restrictTo(A) r = restrictTo(A) q :=
    ((subsetRestriction_restrictGlobal hAB r).symm.trans (congrArg (subsetRestriction hAB) hrB)).trans hp.1
  have hrD : restrictTo(D) r = restrictTo(D) q :=
    eq_restrictGlobal_of_invariant_of_preserved hsat hhom hcountable.le hAD hA hD hpreserved hq
      ((subsetRestriction_restrictGlobal hAD r).trans hrA)
  have hqD : IsInvariantOver (liftedSubsetParameter U D) q := fun σ hfix φ =>
    hq σ (fun r a => hfix r (subsetNameInclusion hAD r a)) φ
  exact hrB.symm.trans (congrArg (restrictTo(B)) (hstationarity hr hqD hrD))

end CompleteTypeSpace
end ContinuousLogic
