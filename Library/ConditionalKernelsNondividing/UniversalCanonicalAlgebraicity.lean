import ConditionalKernelsNondividing.UniversalCanonicalSections

/-! Algebraic canonical parameters and full mixed definitions in one fixed
universal imaginary expansion, for every finite real parameter type. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily Set

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : CanonicalBaseRepresentation q)

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => expandStructure F U δ h

theorem mapAutomorphism_canonicalCode
    (σ : Isomorphism U.toPrestructure U.toPrestructure) (α : FormulaSchema Γ) :
    mapAutomorphism U.toPrestructure σ (.inr (canonicalIndex R α)) (canonicalCode R α) =
      CountableDefinableMetricQuotient.profileCode U.toPrestructure (R.distances α)
        (CountableDefinableMetricQuotient.mapTuple σ.toEmbedding (R α).code) :=
  mapAutomorphism_profileCode U.toPrestructure σ (canonicalIndex R α) (R α).code

/-- All automorphisms of the fixed expansion are accounted for. -/
theorem automorphismOrbit_canonicalCode_eq_liftedRange
    (A : ∀ s, Set (U.Carrier s)) (α : FormulaSchema Γ) :
    automorphismOrbit V (realBase F δ h A) (.inr (canonicalIndex R α)) (canonicalCode R α) =
      range (fun σ : Isomorphism.fixingSubgroup A =>
        mapAutomorphism U.toPrestructure σ.val (.inr (canonicalIndex R α)) (canonicalCode R α)) := by
  ext b
  constructor
  · rintro ⟨τ, hτ, hτb⟩
    let σ : Isomorphism.fixingSubgroup A :=
      ⟨restrictAutomorphism F δ h τ, restrictAutomorphism_fixes F δ h τ hτ⟩
    refine ⟨σ, ?_⟩
    exact (congrArg (fun ρ => ρ (.inr (canonicalIndex R α)) (canonicalCode R α))
      (mapAutomorphism_restrictAutomorphism F δ h hδ τ)).trans hτb
  · rintro ⟨σ, rfl⟩
    exact ⟨mapAutomorphism U.toPrestructure σ.val,
      mapAutomorphism_fixes_realBase F δ h hδ σ.val σ.property, rfl⟩

/-- The precompact canonical orbit is the SAME metric orbit in this fixed
expansion, rather than merely in the type-dependent subfamily. -/
theorem totallyBounded_automorphismOrbit_canonicalCode
    (hstable : HasStableFormulas U.toPrestructure) (A : ∀ s, Set (U.Carrier s))
    (K : Set (OverModel U.toPrestructure Γ)) (hq : q ∈ K)
    (hinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel U.toPrestructure Γ),
      p ∈ K → σ.val • p ∈ K)
    (α : FormulaSchema Γ) (htotal : TotallyBounded (α.stableSection hstable '' K)) :
    TotallyBounded (automorphismOrbit V (realBase F δ h A)
      (.inr (canonicalIndex R α)) (canonicalCode R α)) := by
  rw [automorphismOrbit_canonicalCode_eq_liftedRange]
  simpa only [mapAutomorphism_canonicalCode, R.liftAutomorphism_canonicalParameter] using
    R.totallyBounded_liftedCanonicalParameter_orbit_of_invariant_family
      hstable A K hq hinv α htotal

theorem canonicalFamily_subset_algebraicClosure
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure) (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (K : Set (OverModel U.toPrestructure Γ)) (hq : q ∈ K)
    (hinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel U.toPrestructure Γ),
      p ∈ K → σ.val • p ∈ K)
    (htotal : ∀ α : FormulaSchema Γ, TotallyBounded (α.stableSection hstable '' K)) :
    ∀ s, canonicalFamily R s ⊆ algebraicClosure V (realBase F δ h A) s := by
  have hAV : Cardinal.mk (Σ s, LiftedSubsetNames V (realBase F δ h A) s) < κ := by
    rw [mk_realBaseNames]
    simpa only [Cardinal.lift_id] using hA
  rintro s a ⟨α, he⟩
  cases he
  apply (mem_algebraicClosure_iff_totallyBounded_automorphismOrbit
    (isSaturated_expansion hsat hκ) (isStronglyHomogeneous_expansion hsat hhom hκ)
    (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ) (realBase F δ h A) hAV).mpr
  exact totallyBounded_automorphismOrbit_canonicalCode R hstable A K hq hinv α (htotal α)

/-- The ambient universal imaginary expansion is fixed BEFORE choosing
the type or extension. Every finite real type over a small range has a
global extension with ALL mixed definitions over actual imaginary acl(A).
No invariant-extension, weak-code, schema-size or acl-size premise occurs. -/
theorem exists_extension_with_algebraic_formulaSections
    [Nonempty L.SortType] {Names : L.SortType → Type y}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (base : ∀ s, Names s → U.Carrier s)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U (fun s => range (base s)) s) < κ)
    (p : CompleteTypeSpace U.toPrestructure base Γ) :
    ∃ q : OverModel U.toPrestructure Γ,
      parameterRestriction base U.toPrestructure (fun _ a => a) q = p ∧
      HasDefinableFormulaSections
        (liftedSubsetParameter V (algebraicClosure V
          (realBase F δ h (fun s => range (base s)))))
        (interpretType F δ h hδ q) := by
  obtain ⟨K, _, hKne, hrestrict, hinv, hcompact⟩ :=
    exists_compact_stableSection_extension_family hstable base p
  obtain ⟨q, hq⟩ := hKne
  let R := (hasDefinableFormulaSections_of_stable hstable q).canonicalBaseRepresentation
  have hcodes := canonicalFamily_subset_algebraicClosure R hsat hhom hκ hstable
    (fun s => range (base s)) hsmall K hq hinv (fun α => (hcompact α).totallyBounded)
  exact ⟨q, hrestrict q hq,
    (hasDefinableFormulaSections_canonicalFamily R hsat hhom hκ hstable).reindexParameters
      (subsetNameInclusion hcodes) (fun _ _ => rfl)⟩

end
end ContinuousLogic.CountableImaginaryFamily
