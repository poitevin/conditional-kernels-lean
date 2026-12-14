import ConditionalKernelsNondividing.PredicateCanonicalParameterSymbolControl

/-! Adjoining one completed predicate-parameter sort and its evaluation symbol. -/

namespace ContinuousLogic
namespace PredicateParameterExpansion

open scoped NNReal

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}

/-- Each original function uses the corresponding real sorts of the expansion. -/
inductive Function (L : Signature.{u, v, w}) :
    {arity : ℕ} → (Fin arity → Option L.SortType) → Option L.SortType → Type (max u v)
  | real {arity : ℕ} {domain : Context L arity} {codomain : L.SortType}
      (symbol : L.Function domain codomain) : Function L (some ∘ domain) (some codomain)

/-- Original predicates and evaluation of an imaginary parameter at a real tuple. -/
inductive Predicate (L : Signature.{u, v, w}) {n : ℕ} (Γ : Context L n) :
    {arity : ℕ} → (Fin arity → Option L.SortType) → Type (max u w)
  | real {arity : ℕ} {domain : Context L arity} (symbol : L.Predicate domain) :
      Predicate L Γ (some ∘ domain)
  | evaluate : Predicate L Γ (Fin.cons none (some ∘ Γ))

variable (formulas : ℕ → ParameterizedFormula L Names Γ)

/-- The continuous signature obtained by adjoining the parameter sort
and its evaluation predicate. -/
def signature : Signature.{u, max u v, max u w} where
  SortType := Option L.SortType
  Function := Function L
  Predicate := Predicate L Γ
  metricBound
    | none => 1
    | some s => L.metricBound s
  metricBound_pos
    | none => zero_lt_one
    | some s => L.metricBound_pos s
  functionModulus
    | .real symbol => L.functionModulus symbol
  predicateModulus
    | .real symbol => L.predicateModulus symbol
    | .evaluate => PredicateCanonicalParameterSpace.evaluationSymbolControl formulas
  functionModulus_continuous
    | .real symbol => L.functionModulus_continuous symbol
  predicateModulus_continuous
    | .real symbol => L.predicateModulus_continuous symbol
    | .evaluate => PredicateCanonicalParameterSpace.evaluationSymbolControl_continuous formulas

variable (M : Prestructure.{u, v, w, x} L)

/-- The carriers in the expansion, with `none` denoting the new sort. -/
def carrier : (signature formulas).SortType → Type x
  | none => PredicateCanonicalParameterSpace formulas M
  | some s => M.Carrier s

instance carrierPseudoMetric (s : (signature formulas).SortType) :
    PseudoMetricSpace (carrier formulas M s) :=
  match s with
  | none => inferInstanceAs (PseudoMetricSpace (PredicateCanonicalParameterSpace formulas M))
  | some s => M.carrierPseudoMetric s

/-- Interpret the expanded signature whenever its parameter space is nonempty. -/
def expand (hM : Nonempty (PredicateCanonicalParameterSpace formulas M)) :
    Prestructure (signature formulas) where
  Carrier := carrier formulas M
  carrierNonempty
    | none => hM
    | some s => M.carrierNonempty s
  carrierPseudoMetric := carrierPseudoMetric formulas M
  diameter_le
    | none, a, b => by
      change nndist a b ≤ (1 : ℝ≥0)
      exact_mod_cast PredicateCanonicalParameterSpace.dist_le_one formulas a b
    | some s, a, b => M.diameter_le s a b
  functionInterpretation
    | .real symbol => M.functionInterpretation symbol
  predicateInterpretation
    | .real symbol => M.predicateInterpretation symbol
    | .evaluate => fun a => (a 0).evaluate (fun i => a i.succ)
  function_control := by
    intro arity domain codomain symbol a b
    cases symbol with
    | real symbol => exact M.function_control symbol a b
  predicate_control := by
    intro arity domain symbol a b
    cases symbol with
    | real symbol => exact M.predicate_control symbol a b
    | evaluate =>
      let a' : PredicateCanonicalParameterSpace formulas M × M.Assignment Γ := (a 0, fun i => a i.succ)
      let b' : PredicateCanonicalParameterSpace formulas M × M.Assignment Γ := (b 0, fun i => b i.succ)
      refine (PredicateCanonicalParameterSpace.evaluationSymbolControl_controls_evaluate
        formulas a' b').trans
        ((PredicateCanonicalParameterSpace.evaluationSymbolControl formulas).monotone ?_)
      apply NNReal.coe_le_coe.mp
      change dist a' b' ≤ (tupleNNDist (L := signature formulas) (carrier formulas M) a b : ℝ)
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · exact_mod_cast nndist_le_tupleNNDist (L := signature formulas) (carrier formulas M) a b 0
      · have htail : nndist a'.2 b'.2 ≤ tupleNNDist (L := signature formulas) (carrier formulas M) a b := by
          change tupleNNDist M.Carrier (Γ := Γ) (fun i => a i.succ) (fun i => b i.succ) ≤ _
          apply Finset.sup_le
          intro i _
          exact nndist_le_tupleNNDist (L := signature formulas) (carrier formulas M) a b i.succ
        exact_mod_cast htail

@[simp]
theorem evaluate_expand (hM : Nonempty (PredicateCanonicalParameterSpace formulas M))
    (q : PredicateCanonicalParameterSpace formulas M) (a : M.Assignment Γ) :
    (expand formulas M hM).predicateInterpretation Predicate.evaluate (Fin.cons q a) = q.evaluate a :=
  rfl

/-- Forget the parameter sort and its evaluation predicate. -/
def reduct (N : Prestructure (signature formulas)) : Prestructure L where
  Carrier := fun s => N.Carrier (some s)
  diameter_le := fun s => N.diameter_le (some s)
  functionInterpretation := fun symbol => N.functionInterpretation (.real symbol)
  predicateInterpretation := fun symbol => N.predicateInterpretation (.real symbol)
  function_control := fun symbol => N.function_control (.real symbol)
  predicate_control := fun symbol => N.predicate_control (.real symbol)

@[simp]
theorem reduct_expand (hM : Nonempty (PredicateCanonicalParameterSpace formulas M)) :
    reduct formulas (expand formulas M hM) = M := by
  cases M
  rfl

/-- Adjoining the parameter sort preserves separation of the original structure. -/
def expandStructure (M : Structure.{u, v, w, x} L)
    (hM : Nonempty (PredicateCanonicalParameterSpace formulas M.toPrestructure)) :
    Structure (signature formulas) where
  toPrestructure := expand formulas M.toPrestructure hM
  eq_of_nndist_eq_zero := by
    intro sort a b h
    cases sort with
    | none =>
      change nndist (α := PredicateCanonicalParameterSpace formulas M.toPrestructure) a b = 0 at h
      exact (nndist_eq_zero (γ := PredicateCanonicalParameterSpace formulas M.toPrestructure)).mp h
    | some s => exact M.eq_of_nndist_eq_zero h

variable {M} {N : Prestructure.{u, v, w, y} L}

/-- An elementary embedding of the real structures lifts to an embedding
preserving the added sort and its evaluation predicate. -/
def embed (e : ElementaryEmbedding M N)
    (hM : Nonempty (PredicateCanonicalParameterSpace formulas M))
    (hN : Nonempty (PredicateCanonicalParameterSpace formulas N)) :
    Embedding (expand formulas M hM) (expand formulas N hN) where
  toFun
    | none => PredicateCanonicalParameterSpace.embed e
    | some s => e s
  isometry
    | none => PredicateCanonicalParameterSpace.isometry_embed (formulas := formulas) e
    | some s => e.isometry s
  map_function := by
    intro arity domain codomain symbol a
    cases symbol with
    | real symbol => exact e.map_function symbol a
  map_predicate := by
    intro arity domain symbol a
    cases symbol with
    | real symbol => exact e.map_predicate symbol a
    | evaluate =>
      exact (PredicateCanonicalParameterSpace.evaluate_embed formulas e (a 0) (fun i => a i.succ)).symm

/-- Real isomorphisms extend to isomorphisms of the one-sort expansion. -/
def mapIsomorphism (σ : Isomorphism M N)
    (hM : Nonempty (PredicateCanonicalParameterSpace formulas M))
    (hN : Nonempty (PredicateCanonicalParameterSpace formulas N)) :
    Isomorphism (expand formulas M hM) (expand formulas N hN) where
  toEmbedding := embed formulas (ElementaryEmbedding.ofIsomorphism σ) hM hN
  bijective := by
    intro sort
    cases sort with
    | some s => exact σ.bijective s
    | none =>
      change _root_.Function.Bijective (PredicateCanonicalParameterSpace.embed (formulas := formulas)
        (ElementaryEmbedding.ofIsomorphism σ))
      rw [show PredicateCanonicalParameterSpace.embed (formulas := formulas)
          (ElementaryEmbedding.ofIsomorphism σ) = mapPredicateCanonicalParameterSpace formulas σ
        from funext (PredicateCanonicalParameterSpace.embed_ofIsomorphism σ)]
      exact (mapPredicateCanonicalParameterSpace formulas σ).bijective

@[simp]
theorem mapIsomorphism_parameter (σ : Isomorphism M N)
    (hM : Nonempty (PredicateCanonicalParameterSpace formulas M))
    (hN : Nonempty (PredicateCanonicalParameterSpace formulas N))
    (q : PredicateCanonicalParameterSpace formulas M) :
    mapIsomorphism formulas σ hM hN none q = mapPredicateCanonicalParameterSpace formulas σ q :=
  PredicateCanonicalParameterSpace.embed_ofIsomorphism σ q

end

end PredicateParameterExpansion
end ContinuousLogic
