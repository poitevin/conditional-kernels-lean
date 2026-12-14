import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTypes
import ConditionalKernelsNondividing.CountableDefinablePredicateCode

/-! A single set-sized family containing every admissible countable real
quotient of a fixed model, including the completed canonical parameter
spaces of uniformly approximated predicate families. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CountableDefinableMetricQuotient (RealContext Tuple DistancePredicate ProfileSpace profileCode)

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} (M : Prestructure.{u, v, w, x} L)

/-- All data for one genuinely uniformly definable pseudometric quotient.
The approximation and pseudometric proofs are included in the index,
so the simultaneous expansion has no additional adequacy assumption. -/
structure QuotientData where
  context : RealContext L
  schema : CountableDefinableMetricQuotient.Schema context
  distance : DistancePredicate context M
  approximates : CountableDefinableMetricQuotient.Approximates schema distance
  isPseudometric : CountableDefinableMetricQuotient.IsPseudometric M distance

/-- The single family of all admissible countable quotient presentations. -/
def family : CountableDefinableMetricQuotientFamily.Schema L (QuotientData M) where
  domain i := i.context
  distances i := i.schema

def distances : CountableDefinableMetricQuotientFamily.Distances (family M) M :=
  fun i => i.distance

theorem approximates : CountableDefinableMetricQuotientFamily.Approximates (family M) (distances M) :=
  fun i => i.approximates

theorem isPseudometric : CountableDefinableMetricQuotientFamily.IsPseudometric (family M) (distances M) :=
  fun i => i.isPseudometric

/-- The actual simultaneous expansion, with a completed carrier for every index. -/
def expansion : Prestructure (CountableDefinableMetricQuotientFamily.signature (family M)) :=
  CountableDefinableMetricQuotientFamily.expand (family M) (distances M) (approximates M)

/-- Each carrier is the prescribed completed quotient itself. -/
def quotientEquiv (i : QuotientData M) :
    (expansion M).Carrier (.inr i) ≃ᵢ ProfileSpace M i.distance :=
  IsometryEquiv.refl _

/-- Real automorphisms act simultaneously on all the admissible quotients. -/
def mapAutomorphism (σ : Isomorphism M M) : Isomorphism (expansion M) (expansion M) :=
  CountableDefinableMetricQuotientFamily.mapAutomorphism
    (family M) (distances M) (approximates M) (isPseudometric M) σ

theorem mapAutomorphism_profileCode (σ : Isomorphism M M) (i : QuotientData M)
    (a : Tuple i.context M) :
    mapAutomorphism M σ (.inr i) (profileCode M i.distance a) =
      profileCode M i.distance (CountableDefinableMetricQuotient.mapTuple σ.toEmbedding a) :=
  (CountableDefinableMetricQuotientFamily.mapAutomorphism_isCodeLift
    (family M) (distances M) (approximates M) (isPseudometric M) σ).2 i a

variable {M} {n : ℕ} {Ω : Context L n} {Γ : RealContext L}
  (F : CountablePredicateQuotient.Schema Γ Ω)
  (p : CountablePredicateQuotient.Predicates Γ Ω M)
  (h : CountablePredicateQuotient.Approximates F p)

/-- A predicate family's uniform-distance quotient is one of the actual indices. -/
def ofPredicate : QuotientData M where
  context := Γ
  schema := CountablePredicateQuotient.distanceSchema F
  distance := CountablePredicateQuotient.predicateDistance p
  approximates := CountablePredicateQuotient.approximates_distanceSchema F p h
  isPseudometric := CountablePredicateQuotient.predicateDistance_isPseudometric p

/-- The corresponding actual carrier is isometric to the completed
canonical parameter space, including all completion points. -/
def canonicalParameterEquiv :
    (expansion M).Carrier (.inr (ofPredicate F p h)) ≃ᵢ
      CountablePredicateQuotient.CanonicalParameterSpace p :=
  CountablePredicateQuotient.canonicalParameterEquiv p

/-- Actual real tuple codes have their prescribed canonical parameters. -/
theorem canonicalParameterEquiv_profileCode (a : Tuple Γ M) :
    canonicalParameterEquiv F p h
        (profileCode M (CountablePredicateQuotient.predicateDistance p) a) =
      CountablePredicateQuotient.canonicalParameter p a :=
  CountablePredicateQuotient.canonicalParameterEquiv_profileCode p a

/-- In this one simultaneous expansion, fixing a predicate code is exactly
preserving that predicate under the original real automorphism. -/
theorem fixes_predicateCode_iff (σ : Isomorphism M M) (a : Tuple Γ M) :
    mapAutomorphism M σ (.inr (ofPredicate F p h))
        (profileCode M (CountablePredicateQuotient.predicateDistance p) a) =
      profileCode M (CountablePredicateQuotient.predicateDistance p) a ↔
        ∀ b : M.Assignment Ω, p a (σ.toEmbedding.mapAssignment b) = p a b := by
  have he : mapAutomorphism M σ (.inr (ofPredicate F p h))
      (profileCode M (CountablePredicateQuotient.predicateDistance p) a) =
      profileCode M (CountablePredicateQuotient.predicateDistance p)
        (CountableDefinableMetricQuotient.mapTuple σ.toEmbedding a) :=
    mapAutomorphism_profileCode M σ (ofPredicate F p h) a
  rw [he]
  exact CountablePredicateQuotient.profileCode_mapTuple_eq_iff F p h σ a

variable {q : M.Assignment Ω → TruthValue}
  (R : CountablePredicateQuotient.Representation q)

/-- Every represented definable predicate has a code in the SAME family;
`ofDefinablePredicate` supplies such a representation when a real sort exists. -/
def representedPredicateCode :
    (expansion M).Carrier (.inr (ofPredicate R.schema R.predicates R.approximates)) :=
  profileCode M (CountablePredicateQuotient.predicateDistance R.predicates) R.code

theorem fixes_representedPredicateCode_iff (σ : Isomorphism M M) :
    mapAutomorphism M σ (.inr (ofPredicate R.schema R.predicates R.approximates))
        (representedPredicateCode R) = representedPredicateCode R ↔
      ∀ b : M.Assignment Ω, q (σ.toEmbedding.mapAssignment b) = q b := by
  simpa only [representedPredicateCode, R.represents] using
    fixes_predicateCode_iff R.schema R.predicates R.approximates σ R.code

end

end ContinuousLogic.CountableImaginaryFamily
