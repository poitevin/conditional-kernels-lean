import ConditionalKernelsNondividing.CountableDefinableMetricQuotientEvaluation

/-! A finitary expansion by a completed countable definable pseudometric quotient. -/

namespace ContinuousLogic.CountableDefinableMetricQuotient

open scoped NNReal UniformConvergence

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {Γ : RealContext L}

/-- The original predicates and one evaluation predicate at each finite real prefix. -/
inductive PrefixPredicate (Γ : RealContext L) :
    {arity : ℕ} → (Fin arity → Option L.SortType) → Type (max u w)
  | real {arity : ℕ} {domain : Context L arity} (r : L.Predicate domain) :
      PrefixPredicate Γ (some ∘ domain)
  | evaluate (n : ℕ) : PrefixPredicate Γ (Fin.cons none (some ∘ prefixContext Γ n))

variable (F : Schema Γ)

/-- Extend the real signature by one quotient sort and its finite-prefix evaluations. -/
def prefixSignature : Signature.{u, max u v, max u w} where
  SortType := Option L.SortType
  Function := PredicateParameterExpansion.Function L
  Predicate := PrefixPredicate Γ
  metricBound
    | some s => L.metricBound s
    | none => 1
  metricBound_pos
    | some s => L.metricBound_pos s
    | none => zero_lt_one
  functionModulus
    | .real f => L.functionModulus f
  predicateModulus
    | .real r => L.predicateModulus r
    | .evaluate n => PredicateCanonicalParameterSpace.evaluationSymbolControl (prefixEvaluationFormulas F n)
  functionModulus_continuous
    | .real f => L.functionModulus_continuous f
  predicateModulus_continuous
    | .real r => L.predicateModulus_continuous r
    | .evaluate n =>
      PredicateCanonicalParameterSpace.evaluationSymbolControl_continuous (prefixEvaluationFormulas F n)

variable {M : Prestructure.{u, v, w, x} L} (δ : DistancePredicate Γ M)

/-- Keep the real carriers and use the completed profile space as the quotient carrier. -/
def quotientCarrier : (prefixSignature F).SortType → Type x
  | some s => M.Carrier s
  | none => ProfileSpace M δ

instance quotientCarrierPseudoMetric (s : (prefixSignature F).SortType) :
    PseudoMetricSpace (quotientCarrier F δ s) :=
  match s with
  | some s => M.carrierPseudoMetric s
  | none => inferInstanceAs (PseudoMetricSpace (ProfileSpace M δ))

/-- Adjoin the completed quotient and its finite-prefix evaluations. -/
def expandQuotient (h : Approximates F δ) : Prestructure (prefixSignature F) where
  Carrier := quotientCarrier F δ
  carrierNonempty
    | some s => M.carrierNonempty s
    | none => ⟨profileCode M δ (fun j => Classical.choice (M.carrierNonempty (Γ j)))⟩
  carrierPseudoMetric := quotientCarrierPseudoMetric F δ
  diameter_le
    | some s, p, q => M.diameter_le s p q
    | none, p, q => by
      apply NNReal.coe_le_coe.mp
      change dist p.1 q.1 ≤ (1 : ℝ)
      apply (UniformFun.dist_le zero_le_one).mpr
      intro a
      exact_mod_cast truthValue_nndist_le_one (UniformFun.toFun p.1 a) (UniformFun.toFun q.1 a)
  functionInterpretation
    | .real f => M.functionInterpretation f
  predicateInterpretation
    | .real r => M.predicateInterpretation r
    | .evaluate _ => fun a => prefixEvaluation (a 0) (fun j => a j.succ)
  function_control := by
    intro arity domain codomain f a b
    cases f with
    | real f => exact M.function_control f a b
  predicate_control := by
    intro arity domain r a b
    cases r with
    | real r => exact M.predicate_control r a b
    | evaluate n =>
      let a' : M.Assignment (prefixContext Γ n) := fun j => a j.succ
      let b' : M.Assignment (prefixContext Γ n) := fun j => b j.succ
      let control := PredicateCanonicalParameterSpace.evaluationSymbolControl (prefixEvaluationFormulas F n)
      refine (nndist_prefixEvaluation_le_control F h n (a 0) (b 0) a' b').trans (control.monotone ?_)
      apply max_le
      · exact nndist_le_tupleNNDist (L := prefixSignature F) (quotientCarrier F δ) a b 0
      · change tupleNNDist M.Carrier a' b' ≤ _
        apply Finset.sup_le
        intro j _
        exact nndist_le_tupleNNDist (L := prefixSignature F) (quotientCarrier F δ) a b j.succ

variable (h : Approximates F δ)

@[simp]
theorem evaluate_expandQuotient (n : ℕ) (q : ProfileSpace M δ) (b : M.Assignment (prefixContext Γ n)) :
    (expandQuotient F δ h).predicateInterpretation (PrefixPredicate.evaluate n) (Fin.cons q b) =
      prefixEvaluation q b :=
  rfl

/-- Forget the quotient sort and its evaluation predicates. -/
def reduct (P : Prestructure (prefixSignature F)) : Prestructure L where
  Carrier := fun s => P.Carrier (some s)
  diameter_le := fun s => P.diameter_le (some s)
  functionInterpretation := fun f => P.functionInterpretation (.real f)
  predicateInterpretation := fun r => P.predicateInterpretation (.real r)
  function_control := fun f => P.function_control (.real f)
  predicate_control := fun r => P.predicate_control (.real r)

@[simp]
theorem reduct_expandQuotient : reduct F (expandQuotient F δ h) = M := by
  cases M
  rfl

/-- Adjoining the countable quotient preserves separation of the original structure. -/
def expandQuotientStructure (A : Structure.{u, v, w, x} L)
    (δ : DistancePredicate Γ A.toPrestructure) (h : Approximates F δ) : Structure (prefixSignature F) where
  toPrestructure := expandQuotient F δ h
  eq_of_nndist_eq_zero := by
    intro s p q hpq
    cases s with
    | some s => exact A.eq_of_nndist_eq_zero hpq
    | none =>
      change nndist (α := ProfileSpace A.toPrestructure δ) p q = 0 at hpq
      exact (nndist_eq_zero (γ := ProfileSpace A.toPrestructure δ)).mp hpq

variable {N : Prestructure.{u, v, w, y} L} (hδ : IsPseudometric M δ) (e : ElementaryEmbedding M N)

/-- Lift a real elementary embedding to an embedding of the finitary countable-quotient expansions. -/
def embedQuotient :
    Embedding (expandQuotient F δ h) (expandQuotient F (extendDistance F h e) (Approximates.extend F h e)) where
  toFun
    | some s => e s
    | none => hδ.mapProfile F h e
  isometry
    | some s => e.isometry s
    | none => hδ.isometry_mapProfile F h e
  map_function := by
    intro arity domain codomain f a
    cases f with
    | real f => exact e.map_function f a
  map_predicate := by
    intro arity domain r a
    cases r with
    | real r => exact e.map_predicate r a
    | evaluate n => exact (prefixEvaluation_mapProfile F h hδ e (a 0) (fun j => a j.succ)).symm

@[simp]
theorem embedQuotient_profileCode (a : Tuple Γ M) :
    embedQuotient F δ h hδ e none (profileCode M δ a) =
      profileCode N (extendDistance F h e) (mapTuple e.toEmbedding a) :=
  hδ.mapProfile_profileCode F h e a

end

end ContinuousLogic.CountableDefinableMetricQuotient
