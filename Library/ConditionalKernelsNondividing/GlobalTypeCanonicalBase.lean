import ConditionalKernelsNondividing.CountableDefinablePredicateCode
import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTypes
import ConditionalKernelsNondividing.GlobalGeometricExtension
import ConditionalKernelsNondividing.Nondividing

/-! Canonical bases for finite-tuple global types with definable formula sections. -/

namespace ContinuousLogic.CompleteTypeSpace

open CountablePredicateQuotient
  (Representation ofDefinablePredicate distanceSchema predicateDistance approximates_distanceSchema
    predicateDistance_isPseudometric profileCode_mapTuple_eq_iff)
open CountableDefinableMetricQuotient (profileCode)

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L}

/-- A formula with its object variables in the type context and a finite context for its parameters. -/
structure FormulaSchema (Γ : Context L n) where
  arity : ℕ
  domain : Context L arity
  formula : ParameterizedFormula L (Context.Variable domain) Γ

namespace FormulaSchema

/-- The function on parameter tuples obtained by evaluating instances in a global type. -/
def sectionValue (θ : FormulaSchema Γ) (q : OverModel M Γ) (b : M.Assignment θ.domain) : TruthValue :=
  q.1 (θ.formula.reindexParameters (fun _ v => v.lookup b))

theorem sectionValue_mapAssignment (θ : FormulaSchema Γ) (q : OverModel M Γ) (σ : Isomorphism M M)
    (b : M.Assignment θ.domain) :
    θ.sectionValue q (σ.toEmbedding.mapAssignment b) =
      q.1 ((θ.formula.reindexParameters (fun _ v => v.lookup b)).reindexParameters (fun r a => σ r a)) := by
  unfold sectionValue
  rw [reindexParameters_reindexParameters]
  have hlookup (r : L.SortType) (v : Context.Variable θ.domain r) :
      v.lookup (σ.toEmbedding.mapAssignment b) = σ r (v.lookup b) := by
    cases v
    rfl
  simp only [hlookup]

end FormulaSchema

/-- Preserving every formula section is equivalent to fixing the global type. -/
theorem preserves_formulaSections_iff (q : OverModel M Γ) (σ : Isomorphism M M) :
    (∀ (θ : FormulaSchema Γ) b, θ.sectionValue q (σ.toEmbedding.mapAssignment b) = θ.sectionValue q b) ↔
      ∀ φ : ParameterizedFormula L M.Carrier Γ,
        q.1 (φ.reindexParameters (fun r a => σ r a)) = q.1 φ := by
  constructor
  · intro h φ
    let θ : FormulaSchema Γ := ⟨_, φ.finiteCodeDomain, φ.finiteCodeSchema⟩
    let b := φ.restrictFormulaCode M (fun _ a => a)
    have hφ : θ.formula.reindexParameters (fun _ v => v.lookup b) = φ := by
      refine (φ.reindex_finiteCodeSchema_restrictFormulaCode M (fun _ a => a)).trans ?_
      cases φ with
      | mk k Δ source formula =>
        have hs (i : Fin k) : (source i).reindexParameters (fun _ a => a) = source i := by
          cases source i <;> rfl
        simp only [ParameterizedFormula.reindexParameters, funext hs]
    have hθ := h θ b
    rw [FormulaSchema.sectionValue_mapAssignment, FormulaSchema.sectionValue, hφ] at hθ
    exact hθ
  · intro h θ b
    rw [FormulaSchema.sectionValue_mapAssignment]
    exact h _

variable {Names : L.SortType → Type z} {q : OverModel M Γ}

/-- Each formula section of the type is a definable predicate over the given names. -/
def HasDefinableFormulaSections (parameter : ∀ s, Names s → M.Carrier s) (q : OverModel M Γ) : Prop :=
  ∀ (θ : FormulaSchema Γ) {ε : ℝ}, 0 < ε →
    ∃ ψ : ParameterizedFormula L Names θ.domain,
      ∀ b, dist (ψ.value M parameter b) (θ.sectionValue q b) < ε

/-- A choice of countable real tuple representations for all formula sections of a global type. -/
abbrev CanonicalBaseRepresentation (q : OverModel M Γ) :=
  (θ : FormulaSchema Γ) → Representation (θ.sectionValue q)

/-- Choose simultaneous canonical parameter codes for a type whose formula sections are definable. -/
def HasDefinableFormulaSections.canonicalBaseRepresentation [Nonempty L.SortType]
    {parameter : ∀ s, Names s → M.Carrier s} (h : HasDefinableFormulaSections parameter q) :
    CanonicalBaseRepresentation q :=
  fun θ => ofDefinablePredicate
    { toFun := θ.sectionValue q
      exists_formula_uniformly_close := fun hε => h θ hε }

namespace CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

variable (R : CanonicalBaseRepresentation q)

/-- One countable quotient sort for each formula schema of the type. -/
def schema : Schema L (FormulaSchema Γ) where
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
def canonicalParameter (θ : FormulaSchema Γ) : R.expansion.Carrier (.inr θ) :=
  profileCode M (R.distances θ) (R θ).code

/-- The action of a real automorphism on the simultaneous expansion. -/
def liftAutomorphism (σ : Isomorphism M M) : Isomorphism R.expansion R.expansion :=
  mapAutomorphism R.schema R.distances R.approximates R.distances_isPseudometric σ

theorem fixes_canonicalParameter_iff (σ : Isomorphism M M) (θ : FormulaSchema Γ) :
    R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ ↔
      ∀ b, θ.sectionValue q (σ.toEmbedding.mapAssignment b) = θ.sectionValue q b := by
  have hlift := mapAutomorphism_isCodeLift R.schema R.distances R.approximates R.distances_isPseudometric σ
  rw [liftAutomorphism, canonicalParameter, hlift.2 θ (R θ).code]
  simpa only [distances, (R θ).represents] using
    profileCode_mapTuple_eq_iff (R θ).schema (R θ).predicates (R θ).approximates σ (R θ).code

/-- Fixing all canonical parameters in the expansion is equivalent to fixing the global type. -/
theorem fixes_canonicalBase_iff (σ : Isomorphism M M) :
    (∀ θ, R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ) ↔
      ∀ φ : ParameterizedFormula L M.Carrier Γ,
        q.1 (φ.reindexParameters (fun r a => σ r a)) = q.1 φ := by
  simp only [fixes_canonicalParameter_iff, preserves_formulaSections_iff]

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

end CanonicalBaseRepresentation

end

end ContinuousLogic.CompleteTypeSpace
