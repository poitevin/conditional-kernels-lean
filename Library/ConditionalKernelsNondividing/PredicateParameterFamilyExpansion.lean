import ConditionalKernelsNondividing.FixedFormulaParameterExpansion

/-! Adjoining a family of completed predicate parameter sorts at once. -/

namespace ContinuousLogic.PredicateParameterFamilyExpansion

open scoped NNReal

noncomputable section

universe u v w a x y z

variable {L : Signature.{u, v, w}} {ι : Type a}

/-- Each index specifies the real argument context and approximating formulas
of one parameter sort. -/
structure Family (L : Signature.{u, v, w}) (ι : Type a) where
  arity : ι → ℕ
  domain : (i : ι) → Context L (arity i)
  Names : ι → L.SortType → Type z
  formulas : (i : ι) → ℕ → ParameterizedFormula L (Names i) (domain i)

variable {arity : ι → ℕ} {domain : (i : ι) → Context L (arity i)}
  {Names : ι → L.SortType → Type z}

/-- Use a single fixed formula at each index of the expansion. -/
def Family.ofFormulas (formula : (i : ι) → ParameterizedFormula L (Names i) (domain i)) :
    Family.{u, v, w, a, z} L ι where
  arity := arity
  domain := domain
  Names := Names
  formulas := fun i _ => formula i

/-- The original function symbols, acting on the original sorts. -/
inductive Function (L : Signature.{u, v, w}) (ι : Type a) :
    {p : ℕ} → (Fin p → L.SortType ⊕ ι) → L.SortType ⊕ ι → Type (max u v a)
  | real {p : ℕ} {domain : Context L p} {codomain : L.SortType}
      (f : L.Function domain codomain) : Function L ι (Sum.inl ∘ domain) (Sum.inl codomain)

/-- The original predicates and one evaluation symbol for every added sort. -/
inductive Predicate (F : Family.{u, v, w, a, z} L ι) :
    {p : ℕ} → (Fin p → L.SortType ⊕ ι) → Type (max u w a)
  | real {p : ℕ} {domain : Context L p} (r : L.Predicate domain) :
      Predicate F (Sum.inl ∘ domain)
  | evaluate (i : ι) : Predicate F (Fin.cons (Sum.inr i) (Sum.inl ∘ F.domain i))

variable (F : Family.{u, v, w, a, z} L ι)

/-- Adjoin the parameter sorts and their evaluation symbols to the signature. -/
def signature : Signature.{max u a, max u v a, max u w a} where
  SortType := L.SortType ⊕ ι
  Function := Function L ι
  Predicate := Predicate F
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
    | .evaluate i => PredicateCanonicalParameterSpace.evaluationSymbolControl (F.formulas i)
  functionModulus_continuous
    | .real f => L.functionModulus_continuous f
  predicateModulus_continuous
    | .real r => L.predicateModulus_continuous r
    | .evaluate i => PredicateCanonicalParameterSpace.evaluationSymbolControl_continuous (F.formulas i)

variable (M : Prestructure.{u, v, w, x} L)

/-- Retain the original carriers and use the completed parameter space at
each additional sort. -/
def carrier : (signature F).SortType → Type x
  | .inl s => M.Carrier s
  | .inr i => PredicateCanonicalParameterSpace (F.formulas i) M

instance carrierPseudoMetric (s : (signature F).SortType) :
    PseudoMetricSpace (carrier F M s) :=
  match s with
  | .inl s => M.carrierPseudoMetric s
  | .inr i => inferInstanceAs (PseudoMetricSpace (PredicateCanonicalParameterSpace (F.formulas i) M))

/-- Interpret the simultaneous expansion when each parameter space is nonempty. -/
def expand (hM : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) M)) :
    Prestructure (signature F) where
  Carrier := carrier F M
  carrierNonempty
    | .inl s => M.carrierNonempty s
    | .inr i => hM i
  carrierPseudoMetric := carrierPseudoMetric F M
  diameter_le
    | .inl s, p, q => M.diameter_le s p q
    | .inr i, p, q => by
      change nndist p q ≤ (1 : ℝ≥0)
      exact_mod_cast PredicateCanonicalParameterSpace.dist_le_one (F.formulas i) p q
  functionInterpretation
    | .real f => M.functionInterpretation f
  predicateInterpretation
    | .real r => M.predicateInterpretation r
    | .evaluate _ => fun a => (a 0).evaluate (fun i => a i.succ)
  function_control := by
    intro p domain codomain f a b
    cases f with
    | real f => exact M.function_control f a b
  predicate_control := by
    intro p domain r a b
    cases r with
    | real r => exact M.predicate_control r a b
    | evaluate i =>
      let P := PredicateParameterExpansion.expand (F.formulas i) M (hM i)
      let a' : P.Assignment (Fin.cons none (some ∘ F.domain i)) :=
        Fin.cons (a 0) (fun j => a j.succ)
      let b' : P.Assignment (Fin.cons none (some ∘ F.domain i)) :=
        Fin.cons (b 0) (fun j => b j.succ)
      have hd : P.assignmentNNDist a' b' =
          tupleNNDist (L := signature F) (carrier F M) a b := by
        unfold Prestructure.assignmentNNDist tupleNNDist
        apply Finset.sup_congr rfl
        intro j _
        cases j using Fin.cases <;> rfl
      let control := PredicateCanonicalParameterSpace.evaluationSymbolControl (F.formulas i)
      calc
        _ ≤ control (P.assignmentNNDist a' b') :=
          P.predicate_control' PredicateParameterExpansion.Predicate.evaluate a' b'
        _ = _ := congrArg control.toFun hd

@[simp]
theorem evaluate_expand (hM : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) M))
    (i : ι) (q : PredicateCanonicalParameterSpace (F.formulas i) M)
    (a : M.Assignment (F.domain i)) :
    (expand F M hM).predicateInterpretation (Predicate.evaluate i) (Fin.cons q a) = q.evaluate a :=
  rfl

/-- If the real sorts are separated, the simultaneous expansion is a structure. -/
def expandStructure (M : Structure.{u, v, w, x} L)
    (hM : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) M.toPrestructure)) :
    Structure (signature F) where
  toPrestructure := expand F M.toPrestructure hM
  eq_of_nndist_eq_zero := by
    intro s p q h
    cases s with
    | inl s => exact M.eq_of_nndist_eq_zero h
    | inr i =>
      change nndist (α := PredicateCanonicalParameterSpace (F.formulas i) M.toPrestructure)
        p q = 0 at h
      exact (nndist_eq_zero (γ := PredicateCanonicalParameterSpace (F.formulas i) M.toPrestructure)).mp h

/-- Forget the parameter sorts and the evaluation symbols. -/
def reduct (P : Prestructure (signature F)) : Prestructure L where
  Carrier := fun s => P.Carrier (.inl s)
  diameter_le := fun s => P.diameter_le (.inl s)
  functionInterpretation := fun f => P.functionInterpretation (.real f)
  predicateInterpretation := fun r => P.predicateInterpretation (.real r)
  function_control := fun f => P.function_control (.real f)
  predicate_control := fun r => P.predicate_control (.real r)

@[simp]
theorem reduct_expand (hM : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) M)) :
    reduct F (expand F M hM) = M := by
  cases M
  rfl

/-- Adjoining a family of fixed formulas is defined in every prestructure. -/
def expandFormulas (formula : (i : ι) → ParameterizedFormula L (Names i) (domain i)) :
    Prestructure (signature (Family.ofFormulas formula)) :=
  expand (Family.ofFormulas formula) M
    (fun i => (PredicateParameterExpansion.expandFixedFormula (formula i) M).carrierNonempty none)

variable {M} {N : Prestructure.{u, v, w, y} L}

/-- Lift a real elementary embedding to an embedding of the simultaneous expansion. -/
def embed (e : ElementaryEmbedding M N)
    (hM : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) M))
    (hN : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) N)) :
    Embedding (expand F M hM) (expand F N hN) where
  toFun
    | .inl s => e s
    | .inr _ => PredicateCanonicalParameterSpace.embed e
  isometry
    | .inl s => e.isometry s
    | .inr i => PredicateCanonicalParameterSpace.isometry_embed (formulas := F.formulas i) e
  map_function := by
    intro p domain codomain f a
    cases f with
    | real f => exact e.map_function f a
  map_predicate := by
    intro p domain r a
    cases r with
    | real r => exact e.map_predicate r a
    | evaluate i =>
      exact (PredicateCanonicalParameterSpace.evaluate_embed (F.formulas i) e
        (a 0) (fun j => a j.succ)).symm

/-- Lift a real elementary embedding to the simultaneous expansion of a
family with one fixed formula at each index. -/
def embedFormulas (formula : (i : ι) → ParameterizedFormula L (Names i) (domain i))
    (e : ElementaryEmbedding M N) :
    Embedding (expandFormulas M formula) (expandFormulas N formula) :=
  embed (Family.ofFormulas formula) e
    (fun i => (expandFormulas M formula).carrierNonempty (.inr i))
    (fun i => (expandFormulas N formula).carrierNonempty (.inr i))

/-- Real isomorphisms induce isomorphisms of the simultaneous expansion. -/
def mapIsomorphism (e : Isomorphism M N)
    (hM : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) M))
    (hN : ∀ i, Nonempty (PredicateCanonicalParameterSpace (F.formulas i) N)) :
    Isomorphism (expand F M hM) (expand F N hN) where
  toEmbedding := embed F (ElementaryEmbedding.ofIsomorphism e) hM hN
  bijective := by
    intro s
    cases s with
    | inl s => exact e.bijective s
    | inr i =>
      change _root_.Function.Bijective (PredicateCanonicalParameterSpace.embed
        (formulas := F.formulas i) (ElementaryEmbedding.ofIsomorphism e))
      rw [show PredicateCanonicalParameterSpace.embed (formulas := F.formulas i)
          (ElementaryEmbedding.ofIsomorphism e) = mapPredicateCanonicalParameterSpace (F.formulas i) e from
        funext (PredicateCanonicalParameterSpace.embed_ofIsomorphism e)]
      exact (mapPredicateCanonicalParameterSpace (F.formulas i) e).bijective

end

end ContinuousLogic.PredicateParameterFamilyExpansion
