import ConditionalKernelsNondividing.CountableDefinableMetricQuotientExpansion
import ConditionalKernelsNondividing.PredicateParameterFamilyExpansion

/-! Simultaneous finitary expansions by countable definable pseudometric quotients. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CountableDefinableMetricQuotient (RealContext DistancePredicate Tuple ProfileSpace
  prefixContext prefixEvaluation prefixEvaluationFormulas nndist_prefixEvaluation_le_control
  profileCode mapTuple)
open scoped NNReal

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a}

/-- Each quotient sort has its own countable context and finite-prefix approximations. -/
structure Schema (L : Signature.{u, v, w}) (ι : Type a) where
  domain : ι → RealContext L
  distances : (i : ι) → CountableDefinableMetricQuotient.Schema (domain i)

/-- The original predicates and one evaluation symbol for each finite prefix of each quotient. -/
inductive PrefixPredicate (F : Schema L ι) :
    {arity : ℕ} → (Fin arity → L.SortType ⊕ ι) → Type (max u w a)
  | real {arity : ℕ} {domain : Context L arity} (r : L.Predicate domain) :
      PrefixPredicate F (Sum.inl ∘ domain)
  | evaluate (i : ι) (n : ℕ) :
      PrefixPredicate F (Fin.cons (.inr i) (Sum.inl ∘ prefixContext (F.domain i) n))

variable (F : Schema L ι)

/-- The shared finitary language for the family of countable quotients. -/
def signature : Signature.{max u a, max u v a, max u w a} where
  SortType := L.SortType ⊕ ι
  Function := PredicateParameterFamilyExpansion.Function L ι
  Predicate := PrefixPredicate F
  metricBound
    | .inl s => L.metricBound s
    | .inr _ => 1
  metricBound_pos
    | .inl s => L.metricBound_pos s
    | .inr _ => zero_lt_one
  functionModulus
    | .real f => L.functionModulus f
  predicateModulus
    | .real r => L.predicateModulus r
    | .evaluate i n =>
      PredicateCanonicalParameterSpace.evaluationSymbolControl (prefixEvaluationFormulas (F.distances i) n)
  functionModulus_continuous
    | .real f => L.functionModulus_continuous f
  predicateModulus_continuous
    | .real r => L.predicateModulus_continuous r
    | .evaluate i n =>
      PredicateCanonicalParameterSpace.evaluationSymbolControl_continuous (prefixEvaluationFormulas (F.distances i) n)

variable {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- Realizations of the countable distance predicates in one real model. -/
abbrev Distances (M : Prestructure L) := (i : ι) → DistancePredicate (F.domain i) M

def Approximates (δ : Distances F M) : Prop :=
  ∀ i, CountableDefinableMetricQuotient.Approximates (F.distances i) (δ i)

def IsPseudometric (δ : Distances F M) : Prop :=
  ∀ i, CountableDefinableMetricQuotient.IsPseudometric M (δ i)

/-- Transport the distance predicate of each quotient along a real elementary embedding. -/
def extendDistances (δ : Distances F M) (h : Approximates F δ) (e : ElementaryEmbedding M N) :
    Distances F N :=
  fun i => CountableDefinableMetricQuotient.extendDistance (F.distances i) (h i) e

variable {F} {δ : Distances F M}

theorem Approximates.extend (h : Approximates F δ) (e : ElementaryEmbedding M N) :
    Approximates F (extendDistances F δ h e) :=
  fun i => CountableDefinableMetricQuotient.Approximates.extend (F.distances i) (h i) e

theorem IsPseudometric.extend (hδ : IsPseudometric F δ) (h : Approximates F δ)
    (e : ElementaryEmbedding M N) : IsPseudometric F (extendDistances F δ h e) :=
  fun i => (hδ i).extend (F.distances i) (h i) e

variable (F δ)

/-- The original carriers and the completed profile space for each quotient sort. -/
def carrier : (signature F).SortType → Type x
  | .inl s => M.Carrier s
  | .inr i => ProfileSpace M (δ i)

instance carrierPseudoMetric (s : (signature F).SortType) : PseudoMetricSpace (carrier F δ s) :=
  match s with
  | .inl s => M.carrierPseudoMetric s
  | .inr i => inferInstanceAs (PseudoMetricSpace (ProfileSpace M (δ i)))

/-- Adjoin all the quotient sorts together with their finite-prefix evaluations. -/
def expand (h : Approximates F δ) : Prestructure (signature F) where
  Carrier := carrier F δ
  carrierNonempty
    | .inl s => M.carrierNonempty s
    | .inr i => (CountableDefinableMetricQuotient.expandQuotient (F.distances i) (δ i) (h i)).carrierNonempty none
  carrierPseudoMetric := carrierPseudoMetric F δ
  diameter_le
    | .inl s, p, q => M.diameter_le s p q
    | .inr i, p, q =>
      (CountableDefinableMetricQuotient.expandQuotient (F.distances i) (δ i) (h i)).diameter_le none p q
  functionInterpretation
    | .real f => M.functionInterpretation f
  predicateInterpretation
    | .real r => M.predicateInterpretation r
    | .evaluate _ _ => fun a => prefixEvaluation (a 0) (fun j => a j.succ)
  function_control := by
    intro arity domain codomain f a b
    cases f with
    | real f => exact M.function_control f a b
  predicate_control := by
    intro arity domain r a b
    cases r with
    | real r => exact M.predicate_control r a b
    | evaluate i n =>
      let a' : M.Assignment (prefixContext (F.domain i) n) := fun j => a j.succ
      let b' : M.Assignment (prefixContext (F.domain i) n) := fun j => b j.succ
      let control := PredicateCanonicalParameterSpace.evaluationSymbolControl
        (prefixEvaluationFormulas (F.distances i) n)
      refine (nndist_prefixEvaluation_le_control (F.distances i) (h i) n
        (a 0) (b 0) a' b').trans (control.monotone ?_)
      apply max_le
      · exact nndist_le_tupleNNDist (L := signature F) (carrier F δ) a b 0
      · change tupleNNDist M.Carrier a' b' ≤ _
        apply Finset.sup_le
        intro j _
        exact nndist_le_tupleNNDist (L := signature F) (carrier F δ) a b j.succ

variable (h : Approximates F δ)

@[simp]
theorem evaluate_expand (i : ι) (n : ℕ) (q : ProfileSpace M (δ i))
    (b : M.Assignment (prefixContext (F.domain i) n)) :
    (expand F δ h).predicateInterpretation (PrefixPredicate.evaluate i n) (Fin.cons q b) =
      prefixEvaluation q b :=
  rfl

/-- Forget all quotient sorts and prefix evaluation predicates. -/
def reduct (P : Prestructure (signature F)) : Prestructure L where
  Carrier := fun s => P.Carrier (.inl s)
  diameter_le := fun s => P.diameter_le (.inl s)
  functionInterpretation := fun f => P.functionInterpretation (.real f)
  predicateInterpretation := fun r => P.predicateInterpretation (.real r)
  function_control := fun f => P.function_control (.real f)
  predicate_control := fun r => P.predicate_control (.real r)

@[simp]
theorem reduct_expand : reduct F (expand F δ h) = M := by
  cases M
  rfl

/-- The family expansion of a separated real structure is separated. -/
def expandStructure (A : Structure.{u, v, w, x} L) (δ : Distances F A.toPrestructure)
    (h : Approximates F δ) : Structure (signature F) where
  toPrestructure := expand F δ h
  eq_of_nndist_eq_zero := by
    intro s p q hpq
    cases s with
    | inl s => exact A.eq_of_nndist_eq_zero hpq
    | inr i =>
      change nndist (α := ProfileSpace A.toPrestructure (δ i)) p q = 0 at hpq
      exact (nndist_eq_zero (γ := ProfileSpace A.toPrestructure (δ i))).mp hpq

variable (hδ : IsPseudometric F δ) (e : ElementaryEmbedding M N)

/-- A real elementary embedding preserves all quotient metrics and finite-prefix evaluations. -/
def embed : Embedding (expand F δ h) (expand F (extendDistances F δ h e) (h.extend e)) where
  toFun
    | .inl s => e s
    | .inr i => (hδ i).mapProfile (F.distances i) (h i) e
  isometry
    | .inl s => e.isometry s
    | .inr i => (hδ i).isometry_mapProfile (F.distances i) (h i) e
  map_function := by
    intro arity domain codomain f a
    cases f with
    | real f => exact e.map_function f a
  map_predicate := by
    intro arity domain r a
    cases r with
    | real r => exact e.map_predicate r a
    | evaluate i n =>
      exact (CountableDefinableMetricQuotient.prefixEvaluation_mapProfile (F.distances i)
        (h i) (hδ i) e (a 0) (fun j => a j.succ)).symm

@[simp]
theorem embed_profileCode (i : ι) (a : Tuple (F.domain i) M) :
    embed F δ h hδ e (.inr i) (profileCode M (δ i) a) =
      profileCode N (extendDistances F δ h e i) (mapTuple e.toEmbedding a) :=
  (hδ i).mapProfile_profileCode (F.distances i) (h i) e a

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
