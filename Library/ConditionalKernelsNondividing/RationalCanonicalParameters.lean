import ConditionalKernelsNondividing.RationalFormulaSections
import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyRealRestriction
import ConditionalKernelsNondividing.StableTypeDefinability
import ConditionalKernelsNondividing.IndexedQuotientTypes

/-! Actual canonical parameters indexed by dense rational formula sections. -/

namespace ContinuousLogic.CompleteTypeSpace

open CountablePredicateQuotient
  (Representation ofDefinablePredicate distanceSchema predicateDistance approximates_distanceSchema
    predicateDistance_isPseudometric profileCode_mapTuple_eq_iff)
open CountableDefinableMetricQuotient (profileCode)

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L}

/-- A choice of countable real tuple representations for all formula sections of a global type. -/
abbrev RationalCanonicalBaseRepresentation (q : OverModel M Γ) :=
  (θ : RationalFormulaSchema Γ) → Representation (θ.toFormulaSchema.sectionValue q)

variable {Names : L.SortType → Type z} {q : OverModel M Γ}

/-- Choose simultaneous canonical parameter codes for a type whose formula sections are definable. -/
def HasDefinableFormulaSections.rationalCanonicalBaseRepresentation [Nonempty L.SortType]
    {parameter : ∀ s, Names s → M.Carrier s} (h : HasDefinableFormulaSections parameter q) :
    RationalCanonicalBaseRepresentation q :=
  fun θ => ofDefinablePredicate
    { toFun := θ.toFormulaSchema.sectionValue q
      exists_formula_uniformly_close := fun hε => h θ.toFormulaSchema hε }

/-- Stable formulas supply the simultaneous rational canonical representation. -/
def rationalCanonicalBaseRepresentation_of_stable [Nonempty L.SortType]
    (hstable : HasStableFormulas M) (q : OverModel M Γ) :
    RationalCanonicalBaseRepresentation q :=
  (hasDefinableFormulaSections_of_stable hstable q).rationalCanonicalBaseRepresentation

namespace RationalCanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

variable (R : RationalCanonicalBaseRepresentation q)

/-- One countable quotient sort for each formula schema of the type. -/
def schema : Schema L (RationalFormulaSchema Γ) where
  domain θ := (R θ).context
  distances θ := distanceSchema (R θ).schema

/-- The quotient metric at each formula is uniform distance between its represented predicates. -/
def distances : Distances R.schema M :=
  fun θ => predicateDistance (R θ).predicates

theorem approximates : Approximates R.schema R.distances :=
  fun θ => approximates_distanceSchema (R θ).schema (R θ).predicates (R θ).approximates

theorem distances_isPseudometric : IsPseudometric R.schema R.distances :=
  fun θ => predicateDistance_isPseudometric (R θ).predicates

/-- The simultaneous expansion containing all the canonical parameters. -/
abbrev expansion := expand R.schema R.distances R.approximates

/-- The canonical parameter of a formula section in the simultaneous expansion. -/
def canonicalParameter (θ : RationalFormulaSchema Γ) : R.expansion.Carrier (.inr θ) :=
  profileCode M (R.distances θ) (R θ).code

/-- The action of a real automorphism on the simultaneous expansion. -/
def liftAutomorphism (σ : Isomorphism M M) : Isomorphism R.expansion R.expansion :=
  mapAutomorphism R.schema R.distances R.approximates R.distances_isPseudometric σ

theorem fixes_canonicalParameter_iff (σ : Isomorphism M M) (θ : RationalFormulaSchema Γ) :
    R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ ↔
      ∀ b, θ.toFormulaSchema.sectionValue q (σ.toEmbedding.mapAssignment b) = θ.toFormulaSchema.sectionValue q b := by
  have hlift := mapAutomorphism_isCodeLift R.schema R.distances R.approximates R.distances_isPseudometric σ
  rw [liftAutomorphism, canonicalParameter, hlift.2 θ (R θ).code]
  simpa only [distances, (R θ).represents] using
    profileCode_mapTuple_eq_iff (R θ).schema (R θ).predicates (R θ).approximates σ (R θ).code

/-- Fixing all canonical parameters in the expansion is equivalent to fixing the global type. -/
theorem fixes_canonicalBase_iff (σ : Isomorphism M M) :
    (∀ θ, R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ) ↔
      ∀ φ : ParameterizedFormula L M.Carrier Γ,
        q.1 (φ.reindexParameters (fun r a => σ r a)) = q.1 φ := by
  simp only [fixes_canonicalParameter_iff, preserves_rationalFormulaSections_iff]

/-- Global invariance over a real base is exactly pointwise fixation of the canonical parameter
family by every lifted automorphism over the base. -/
theorem isInvariantOver_iff_fixes_canonicalBase (base : ∀ s, Names s → M.Carrier s) :
    IsInvariantOver base q ↔
      ∀ σ : Isomorphism M M, (∀ s a, σ s (base s a) = base s a) →
        ∀ θ, R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ := by
  simp only [IsInvariantOver, fixes_canonicalBase_iff]

/-- The global type interpreted over the simultaneous expansion containing its canonical base. -/
def interpretedType : OverModel R.expansion (Sum.inl ∘ Γ) :=
  interpretType R.schema R.distances R.approximates R.distances_isPseudometric q

/-- A lifted real automorphism fixing the canonical base fixes the interpreted global type. -/
theorem fixes_interpretedType_of_fixes_canonicalBase (σ : Isomorphism M M)
    (hσ : ∀ θ, R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ) :
    pullbackAlong (ElementaryEmbedding.ofIsomorphism (R.liftAutomorphism σ)) R.interpretedType =
      R.interpretedType := by
  apply interpretType_fixed_of_fixed
  apply CompleteTypeSpace.ext
  intro φ
  rw [pullbackAlong_val]
  exact (R.fixes_canonicalBase_iff σ).mp hσ φ

/-- The actual canonical parameters, one in each rational-schema sort. -/
def canonicalParameterFamily : (s : (CountableDefinableMetricQuotientFamily.signature R.schema).SortType) →
    Set (R.expansion.Carrier s)
  | .inl _ => ∅
  | .inr θ => {R.canonicalParameter θ}

/-- All expansion automorphisms are covered by real restriction. -/
theorem fixes_canonicalParameterFamily_iff (τ : Isomorphism R.expansion R.expansion) :
    τ.Fixes R.canonicalParameterFamily ↔
      ∀ φ : ParameterizedFormula L M.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p =>
          restrictAutomorphism R.schema R.distances R.approximates τ s p)) = q.1 φ := by
  have hfamily : τ.Fixes R.canonicalParameterFamily ↔
      ∀ θ, τ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ := by
    constructor
    · intro hfix θ
      exact hfix (.inr θ) (R.canonicalParameter θ) (Set.mem_singleton _)
    · intro hfix s point hp
      cases s with
      | inl r => exact False.elim hp
      | inr θ =>
        have heq : point = R.canonicalParameter θ := hp
        subst point
        exact hfix θ
  refine hfamily.trans ?_
  have hfix := R.fixes_canonicalBase_iff (restrictAutomorphism R.schema R.distances R.approximates τ)
  change (∀ θ, mapAutomorphism R.schema R.distances R.approximates R.distances_isPseudometric
    (restrictAutomorphism R.schema R.distances R.approximates τ)
      (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ) ↔ _ at hfix
  rwa [mapAutomorphism_restrictAutomorphism] at hfix

end RationalCanonicalBaseRepresentation

end

end ContinuousLogic.CompleteTypeSpace
