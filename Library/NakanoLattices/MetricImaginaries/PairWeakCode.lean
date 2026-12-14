import NakanoLattices.MetricImaginaries.PairStabilizer

/-! The two inclusions in Definition 11.1 for the unordered pair (Lemma 11.4).
The real names and the pair belong to the same full quotient expansion. -/

namespace NakanoLattices.MetricImaginaries.Unordered

open ContinuousLogic ContinuousLogic.UnorderedPairImaginary
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableImaginaryFamily (family distances approximates)

noncomputable section
set_option autoImplicit false
universe v

variable {L : Signature.{0,0,0}} (A : Structure.{0,0,0,v} L) (s : L.SortType)

local notation "M" => A.toPrestructure
local notation "V" => expanded A
local notation "T" => A.Assignment (pairContext s)
local notation "q" => Sum.inr (index A s)
local notation "F" => family M
local notation "δ" => distances M
local notation "ha" => approximates M
local notation "hδ" => CountableImaginaryFamily.isPseudometric M

/-- The two real entries as a family of names, allowing repetitions. -/
def entries (p : T) (t : L.SortType) : Set (A.Carrier t) :=
  {x | ∃ i : Fin 2, (⟨t, x⟩ : Σ r, A.Carrier r) = ⟨s, p i⟩}

theorem fixes_entries_iff (g : Isomorphism M M) (p : T) :
    g.Fixes (entries A s p) ↔ g.toEmbedding.mapAssignment p = p := by
  constructor
  · exact fun hg => funext fun i => hg s (p i) ⟨i, rfl⟩
  · rintro he t x ⟨i, hx⟩
    cases hx
    exact congrFun he i

theorem entries_small (p : T) :
    Cardinal.mk (Σ r, LiftedSubsetNames A (entries A s p) r) < Cardinal.aleph0 := by
  let f : Fin 2 → (Σ r, LiftedSubsetNames A (entries A s p) r) :=
    fun i => ⟨s, ULift.up ⟨p i, ⟨i, rfl⟩⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨t, ⟨⟨x, i, hx⟩⟩⟩
    cases hx
    exact ⟨i, rfl⟩
  exact Cardinal.lt_aleph0_iff_finite.mpr (Finite.of_surjective f hs)

theorem parameter_small (p : T) :
    Cardinal.mk (Σ r, LiftedSubsetNames V (parameter A s p) r) < Cardinal.aleph0 := by
  let f : Unit → (Σ r, LiftedSubsetNames V (parameter A s p) r) :=
    fun _ => ⟨q, ULift.up ⟨image A s p, rfl⟩⟩
  have hs : Function.Surjective f := by
    rintro ⟨t, ⟨⟨x, hx⟩⟩⟩
    change (⟨t, x⟩ : Σ r, (V).Carrier r) = ⟨q, image A s p⟩ at hx
    cases hx
    exact ⟨(), rfl⟩
  exact Cardinal.lt_aleph0_iff_finite.mpr (Finite.of_surjective f hs)

/-- The orbit over the unordered pair can contain only the two entries. -/
theorem orbit_subset (p : T) (i : Fin 2) :
    automorphismOrbit V (parameter A s p) (.inl s) (p i) ⊆ {p 0, p 1} := by
  rintro _ ⟨g, hg, rfl⟩
  rcases (fixes_iff A s g p).mp hg with h | h
  · fin_cases i
    · exact Or.inl (congrFun h 0)
    · exact Or.inr (congrFun h 1)
  · fin_cases i
    · exact Or.inr (congrFun h 0)
    · exact Or.inl (congrFun h 1)

/-- The identity and the given exchange attain both possible values. -/
theorem orbit_eq_of_exchange (p : T) (g : Isomorphism M M)
    (hg : g.toEmbedding.mapAssignment p = swap M s p) (i : Fin 2) :
    automorphismOrbit V (parameter A s p) (.inl s) (p i) = {p 0, p 1} := by
  refine Set.Subset.antisymm (orbit_subset A s p i) ?_
  have hfix := (lift_fixes_iff A s g p).mpr (Or.inr hg)
  have horig : p i ∈ automorphismOrbit V (parameter A s p) (.inl s) (p i) :=
    ⟨Isomorphism.id _, fun _ _ _ => rfl, rfl⟩
  have hother : p i.rev ∈ automorphismOrbit V (parameter A s p) (.inl s) (p i) :=
    ⟨lift A g, hfix, (lift_real A g s (p i)).trans (congrFun hg i)⟩
  intro x hx
  change x = p 0 ∨ x = p 1 at hx
  rcases hx with rfl | rfl
  · fin_cases i
    · exact horig
    · exact hother
  · fin_cases i
    · exact hother
    · exact horig

theorem two_conjugates (p : T) (hne : p 0 ≠ p 1) (g : Isomorphism M M)
    (hg : g.toEmbedding.mapAssignment p = swap M s p) (i : Fin 2) :
    (automorphismOrbit V (parameter A s p) (.inl s) (p i)).ncard = 2 := by
  rw [orbit_eq_of_exchange A s p g hg]
  exact Set.ncard_pair hne

variable {κ : Cardinal.{v}} (hsat : IsSaturated A.toPrestructure κ)
  (hhom : IsStronglyHomogeneous A κ) (hκ : Cardinal.aleph0 < κ)

include hsat hκ in
theorem saturated : IsSaturated (V).toPrestructure κ := by
  simpa only [Cardinal.lift_id] using isSaturated_expand F hsat hκ δ ha hδ

include hsat hhom hκ in
theorem homogeneous : IsStronglyHomogeneous V κ := by
  simpa only [Cardinal.lift_id] using isStronglyHomogeneous_expand F hsat hhom hκ δ ha hδ

include hsat hhom hκ

theorem entry_algebraic (p : T) (i : Fin 2) :
    p i ∈ algebraicClosure V (parameter A s p) (.inl s) := by
  have hω := Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ
  apply (mem_algebraicClosure_iff_isCompact_automorphismOrbit (saturated A hsat hκ)
    (homogeneous A hsat hhom hκ) hω _ ((parameter_small A s p).trans hκ)).mpr
  exact ((Set.finite_singleton _).insert _ |>.subset (orbit_subset A s p i)).isCompact

/-- Fixing both entries pointwise fixes their quotient image. -/
theorem image_definable (p : T) : image A s p ∈
    definableClosure V (realBase F δ ha (entries A s p)) q := by
  have hsmall : Cardinal.mk (Σ r, LiftedSubsetNames V (realBase F δ ha (entries A s p)) r) < κ := by
    rw [mk_realBaseNames, Cardinal.lift_id]
    exact (entries_small A s p).trans hκ
  rw [definableClosure_eq_automorphismFixedPoints (saturated A hsat hκ)
    (homogeneous A hsat hhom hκ) hκ.le _ _ hsmall]
  intro g hg
  have hr := restrictAutomorphism_fixes F δ ha g hg
  have he := (fixes_entries_iff A s (restrict A g) p).mp hr
  exact ((fixes_iff A s g p).mpr (Or.inl he)) q (image A s p) rfl

/-- Lemma 11.4, the weak code in the expansion by all completed quotients. -/
theorem weak_code (p : T) :
    IsWeakRealCode F δ ha (U := A) (s := q) (image A s p) (entries A s p) := by
  refine ⟨image_definable A s hsat hhom hκ p, ?_⟩
  rintro (t | j) x hx
  · change x ∈ entries A s p t at hx
    obtain ⟨i, hi⟩ := hx
    cases hi
    exact entry_algebraic A s hsat hhom hκ p i
  · exact False.elim hx

end
end NakanoLattices.MetricImaginaries.Unordered
