import ConditionalKernelsNondividing.CanonicalSectionOrbitMetric
import ConditionalKernelsNondividing.CanonicalParameterModelProperties
import ConditionalKernelsNondividing.QuotientRealClosures
import ConditionalKernelsNondividing.CompactTypeExtensionFamilies

/-! Algebraicity of canonical parameters of compact invariant section families.

All automorphisms of the canonical-parameter expansion are lifted real
automorphisms. The metric orbit comparison therefore controls the full
imaginary orbit. In a saturated strongly homogeneous source, this orbit is
closed, so precompactness implies algebraicity over the original base.
-/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w x y

/-- Over a small base in an uncountably saturated strongly homogeneous
structure, precompactness of the automorphism orbit characterizes algebraicity. -/
theorem mem_algebraicClosure_iff_totallyBounded_automorphismOrbit
    {L : Signature.{u, v, w}} {M : Structure.{u, v, w, x} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M.toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph 1 ≤ κ)
    (A : ∀ sort, Set (M.Carrier sort)) {sort : L.SortType} {point : M.Carrier sort}
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames M A s) < κ) :
    point ∈ algebraicClosure M A sort ↔ TotallyBounded (automorphismOrbit M A sort point) := by
  letI : CompleteSpace (M.Carrier sort) := hsat.completeSpace_carrier hκ sort
  have hclosed : IsClosed (automorphismOrbit M A sort point) := by
    rw [automorphismOrbit_eq_pointTypeRealizations hhom
      (Cardinal.aleph0_lt_aleph_one.le.trans hκ) A sort point hsmall]
    exact isClosed_pointTypeRealizations M A sort point
  rw [mem_algebraicClosure_iff_isCompact_automorphismOrbit hsat hhom hκ A hsmall]
  exact ⟨IsCompact.totallyBounded,
    fun h => isCompact_iff_totallyBounded_isComplete.mpr ⟨h, hclosed.isComplete⟩⟩

namespace CompleteTypeSpace.CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates
local notation "real(" A ")" => realBase R.schema R.distances R.approximates A

/-- The full imaginary orbit of a canonical parameter is exactly its orbit
under lifted real automorphisms fixing the real base. -/
theorem automorphismOrbit_canonicalParameter_eq_liftedRange
    (A : ∀ sort, Set (U.Carrier sort)) (θ : FormulaSchema Γ) :
    automorphismOrbit V real(A) (.inr θ) (R.canonicalParameter θ) =
      range (fun σ : Isomorphism.fixingSubgroup A =>
        R.liftAutomorphism σ.val (.inr θ) (R.canonicalParameter θ)) := by
  ext b
  constructor
  · rintro ⟨τ, hτ, hτb⟩
    let σ : Isomorphism.fixingSubgroup A :=
      ⟨restrictAutomorphism R.schema R.distances R.approximates τ,
        restrictAutomorphism_fixes R.schema R.distances R.approximates τ hτ⟩
    refine ⟨σ, ?_⟩
    exact (congrArg (fun ρ => ρ (.inr θ) (R.canonicalParameter θ))
      (mapAutomorphism_restrictAutomorphism R.schema R.distances R.approximates
        R.distances_isPseudometric τ)).trans hτb
  · rintro ⟨σ, rfl⟩
    exact ⟨R.liftAutomorphism σ.val,
      mapAutomorphism_fixes_realBase R.schema R.distances R.approximates
        R.distances_isPseudometric σ.val σ.property, rfl⟩

/-- The full imaginary orbit is precompact whenever the type lies in an
invariant family with precompact sections. -/
theorem totallyBounded_automorphismOrbit_canonicalParameter_of_invariant_family
    (hstable : HasStableFormulas U.toPrestructure) (A : ∀ sort, Set (U.Carrier sort))
    (K : Set (OverModel U.toPrestructure Γ)) (hq : q ∈ K)
    (hinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel U.toPrestructure Γ),
      p ∈ K → σ.val • p ∈ K)
    (θ : FormulaSchema Γ) (htotal : TotallyBounded (θ.stableSection hstable '' K)) :
    TotallyBounded (automorphismOrbit V real(A) (.inr θ) (R.canonicalParameter θ)) := by
  rw [R.automorphismOrbit_canonicalParameter_eq_liftedRange A θ]
  exact R.totallyBounded_liftedCanonicalParameter_orbit_of_invariant_family
    hstable A K hq hinv θ htotal

/-- Canonical parameters of types in a precompact invariant section family
are algebraic over the original base in their actual canonical expansion.
All expanded model properties are derived from the real source. -/
theorem canonicalParameter_mem_algebraicClosure_of_invariant_family
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure) (A : ∀ sort, Set (U.Carrier sort))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (K : Set (OverModel U.toPrestructure Γ)) (hq : q ∈ K)
    (hinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel U.toPrestructure Γ),
      p ∈ K → σ.val • p ∈ K)
    (θ : FormulaSchema Γ) (htotal : TotallyBounded (θ.stableSection hstable '' K)) :
    R.canonicalParameter θ ∈ algebraicClosure V real(A) (.inr θ) := by
  have hAV : Cardinal.mk (Σ s, LiftedSubsetNames V real(A) s) < κ := by
    rw [mk_realBaseNames]
    have hκlift : Cardinal.lift.{max u v w} κ = κ :=
      Cardinal.lift_id'.{max u v w, x} κ
    exact hκlift ▸ Cardinal.lift_lt.2 hA
  apply (mem_algebraicClosure_iff_totallyBounded_automorphismOrbit
    (R.isSaturated_expansion hsat hκ) (R.isStronglyHomogeneous_expansion hsat hhom hκ)
    (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ) real(A) hAV).mpr
  exact R.totallyBounded_automorphismOrbit_canonicalParameter_of_invariant_family
    hstable A K hq hinv θ htotal

/-- Pointwise algebraicity holds for the whole canonical-parameter family;
the family of formula schemas itself need not be small. -/
theorem canonicalParameterFamily_subset_algebraicClosure_of_invariant_family
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure) (A : ∀ sort, Set (U.Carrier sort))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (K : Set (OverModel U.toPrestructure Γ)) (hq : q ∈ K)
    (hinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel U.toPrestructure Γ),
      p ∈ K → σ.val • p ∈ K)
    (htotal : ∀ θ : FormulaSchema Γ, TotallyBounded (θ.stableSection hstable '' K)) :
    ∀ s, R.canonicalParameterFamily s ⊆ algebraicClosure V real(A) s := by
  intro s b hb
  cases s with
  | inl r => exact False.elim hb
  | inr θ =>
    have he : b = R.canonicalParameter θ := hb
    subst b
    exact R.canonicalParameter_mem_algebraicClosure_of_invariant_family
      hsat hhom hκ hstable A hA K hq hinv θ (htotal θ)

end CompleteTypeSpace.CanonicalBaseRepresentation

namespace CompleteTypeSpace

/-- Every type over a small parameter range has a global extension whose
actual canonical parameters are algebraic over that range in the constructed
canonical expansion. Neither an invariant-extension hypothesis nor a weak
code is supplied. The nonempty-sort assumption permits countable real codes. -/
theorem exists_global_extension_with_algebraic_canonicalParameters
    {L : Signature.{u, v, w}} [Nonempty L.SortType] {U : Structure.{u, v, w, x} L}
    {n : ℕ} {Γ : Context L n} {Names : L.SortType → Type y}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (base : ∀ sort, Names sort → U.Carrier sort)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U (fun sort => range (base sort)) s) < κ)
    (p : CompleteTypeSpace U.toPrestructure base Γ) :
    ∃ (q : OverModel U.toPrestructure Γ) (R : CanonicalBaseRepresentation q),
      parameterRestriction base U.toPrestructure (fun _ a => a) q = p ∧
      ∀ s, R.canonicalParameterFamily s ⊆
        algebraicClosure
          (CountableDefinableMetricQuotientFamily.expandStructure R.schema U R.distances R.approximates)
          (CountableDefinableMetricQuotientFamily.realBase R.schema R.distances R.approximates
            (fun sort => range (base sort))) s := by
  obtain ⟨K, _, hKne, hrestrict, hKinv, hcompact⟩ :=
    exists_compact_stableSection_extension_family hstable base p
  obtain ⟨q, hq⟩ := hKne
  let R := (hasDefinableFormulaSections_of_stable hstable q).canonicalBaseRepresentation
  exact ⟨q, R, hrestrict q hq,
    R.canonicalParameterFamily_subset_algebraicClosure_of_invariant_family
      hsat hhom hκ hstable (fun sort => range (base sort)) hsmall K hq hKinv
      (fun θ => (hcompact θ).totallyBounded)⟩

end CompleteTypeSpace

end

end ContinuousLogic
