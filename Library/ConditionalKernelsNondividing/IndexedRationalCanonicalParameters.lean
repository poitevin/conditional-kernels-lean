import ConditionalKernelsNondividing.IndexedQuotientTypes
import ConditionalKernelsNondividing.RationalCanonicalParameters

/-! Simultaneous imaginary canonical parameters for indexed types using dense rational syntax. -/

namespace ContinuousLogic.CompleteTypeSpace

open CountablePredicateQuotient
  (Representation ofDefinablePredicate distanceSchema predicateDistance approximates_distanceSchema
    predicateDistance_isPseudometric profileCode_mapTuple_eq_iff)
open CountableDefinableMetricQuotient (profileCode)
open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} {sorts : I → L.SortType}

/-- A formula schema on any ordered finite selection of an indexed tuple.
Selections may repeat coordinates; no size restriction is imposed on I. -/
structure IndexedRationalFormulaSchema (sorts : I → L.SortType) where
  arity : ℕ
  indices : Fin arity → I
  formula : RationalFormulaSchema (sorts ∘ indices)

/-- Countable real predicate codes for all sections of all finite restrictions,
to be placed together in one simultaneous imaginary expansion. -/
abbrev IndexedRationalCanonicalBaseRepresentation (q : IndexedGlobalType M sorts) :=
  (θ : IndexedRationalFormulaSchema sorts) →
    Representation (θ.formula.toFormulaSchema.sectionValue (q.finiteType θ.arity θ.indices))

/-- Stable real formulas supply all the section codes simultaneously. -/
def IndexedGlobalType.rationalCanonicalBaseRepresentation [Nonempty L.SortType]
    (hstable : HasStableFormulas M) (q : IndexedGlobalType M sorts) :
    IndexedRationalCanonicalBaseRepresentation q :=
  fun θ => ((hasDefinableFormulaSections_of_stable hstable
    (q.finiteType θ.arity θ.indices)).rationalCanonicalBaseRepresentation θ.formula)

namespace IndexedRationalCanonicalBaseRepresentation

variable {q : IndexedGlobalType M sorts} (R : IndexedRationalCanonicalBaseRepresentation q)

/-- One countable definable quotient sort for each finite-selection formula schema. -/
def schema : Schema L (IndexedRationalFormulaSchema sorts) where
  domain θ := (R θ).context
  distances θ := distanceSchema (R θ).schema

def distances : Distances R.schema M :=
  fun θ => predicateDistance (R θ).predicates

theorem approximates : Approximates R.schema R.distances :=
  fun θ => approximates_distanceSchema (R θ).schema (R θ).predicates (R θ).approximates

theorem distances_isPseudometric : IsPseudometric R.schema R.distances :=
  fun θ => predicateDistance_isPseudometric (R θ).predicates

/-- All finite canonical parameters live in this single completed expansion. -/
abbrev expansion := expand R.schema R.distances R.approximates

def canonicalParameter (θ : IndexedRationalFormulaSchema sorts) : R.expansion.Carrier (.inr θ) :=
  profileCode M (R.distances θ) (R θ).code

def liftAutomorphism (σ : Isomorphism M M) : Isomorphism R.expansion R.expansion :=
  mapAutomorphism R.schema R.distances R.approximates R.distances_isPseudometric σ

theorem fixes_canonicalParameter_iff (σ : Isomorphism M M) (θ : IndexedRationalFormulaSchema sorts) :
    R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ ↔
      ∀ b, θ.formula.toFormulaSchema.sectionValue (q.finiteType θ.arity θ.indices) (σ.toEmbedding.mapAssignment b) =
        θ.formula.toFormulaSchema.sectionValue (q.finiteType θ.arity θ.indices) b := by
  have hlift := mapAutomorphism_isCodeLift R.schema R.distances R.approximates R.distances_isPseudometric σ
  rw [liftAutomorphism, canonicalParameter, hlift.2 θ (R θ).code]
  simpa only [distances, (R θ).represents] using
    profileCode_mapTuple_eq_iff (R θ).schema (R θ).predicates (R θ).approximates σ (R θ).code

/-- Fixing every actual canonical parameter is equivalent to preserving every
finite restriction of the indexed global type. -/
theorem fixes_canonicalBase_iff (σ : Isomorphism M M) :
    (∀ θ, R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ) ↔
      ∀ n indices (φ : ParameterizedFormula L M.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ := by
  constructor
  · intro hfix n indices
    apply (preserves_rationalFormulaSections_iff (q.finiteType n indices) σ).mp
    intro θ b
    exact (R.fixes_canonicalParameter_iff σ ⟨n, indices, θ⟩).mp (hfix ⟨n, indices, θ⟩) b
  · intro hfix θ
    apply (R.fixes_canonicalParameter_iff σ θ).mpr
    exact (preserves_rationalFormulaSections_iff (q.finiteType θ.arity θ.indices) σ).mpr
      (hfix θ.arity θ.indices) θ.formula

/-- The family of actual canonical parameters in the simultaneous expansion. -/
def canonicalParameterFamily : (s : (signature R.schema).SortType) → Set (R.expansion.Carrier s)
  | .inl _ => ∅
  | .inr θ => {R.canonicalParameter θ}

/-- Every automorphism of the expansion is covered: its fixation of the actual
canonical family is exactly preservation of the indexed real type. -/
theorem fixes_canonicalParameterFamily_iff (τ : Isomorphism R.expansion R.expansion) :
    τ.Fixes R.canonicalParameterFamily ↔
      ∀ n indices (φ : ParameterizedFormula L M.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p =>
          restrictAutomorphism R.schema R.distances R.approximates τ s p)) =
            (q.finiteType n indices).1 φ := by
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

/-- The whole coherent indexed global type interpreted in its own simultaneous
canonical-parameter expansion. -/
def interpretedType : IndexedGlobalType R.expansion (Sum.inl ∘ sorts) :=
  interpretIndexedType R.schema R.distances R.approximates R.distances_isPseudometric q

/-- The actual canonical family has exactly the stabilizer of all finite
interpreted restrictions, for every expansion automorphism. -/
theorem interpretedType_stabilizer_iff (τ : Isomorphism R.expansion R.expansion) :
    (∀ n indices (φ : ParameterizedFormula (signature R.schema) R.expansion.Carrier
        ((Sum.inl ∘ sorts) ∘ indices)),
      (R.interpretedType.finiteType n indices).1 (φ.reindexParameters (fun s p => τ s p)) =
        (R.interpretedType.finiteType n indices).1 φ) ↔ τ.Fixes R.canonicalParameterFamily :=
  (R.interpretedType.pullback_eq_iff_formulas τ).symm.trans
    ((interpretIndexedType_fixed_iff R.schema R.distances R.approximates R.distances_isPseudometric q τ).trans
      ((q.pullback_eq_iff_formulas (restrictAutomorphism R.schema R.distances R.approximates τ)).trans
        (R.fixes_canonicalParameterFamily_iff τ).symm))

end IndexedRationalCanonicalBaseRepresentation

end

end ContinuousLogic.CompleteTypeSpace
