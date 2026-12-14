import ConditionalKernelsNondividing.DefinableMetricQuotientTransport

/-! A common evaluation language for definable pseudometric quotients. -/

namespace ContinuousLogic.DefinableMetricQuotient

open Set
open scoped NNReal UniformConvergence

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- The same sequence of real formulas uniformly approximates the distance
predicate at the prescribed rates. -/
def Approximates (φ : ℕ → Formula L (Context.double Γ)) (δ : DefinableDistance (Γ := Γ) M) : Prop :=
  ∀ k a, dist ((φ k).realize M a) (δ a) ≤ predicateApproximationError k

/-- The formula approximations selected by definability have the prescribed uniform bounds. -/
theorem approximates_binaryApproximation (δ : DefinableDistance (Γ := Γ) M) :
    Approximates (binaryApproximation M δ) δ := by
  intro k a
  let left := Context.takeSortsPrepend M Γ (suffix := Γ) a
  let right := Context.dropPrepend M (Context.sorts Γ) (domain := Γ) a
  have hsplit : Context.doubleAssignment M Γ left right = a :=
    Context.prependSortsAssignment_take_drop M Γ Γ a
  have h := (dist_binaryApproximation M δ k left right).le
  change dist ((binaryApproximation M δ k).realize M (Context.doubleAssignment M Γ left right))
    (δ (Context.doubleAssignment M Γ left right)) ≤ predicateApproximationError k at h
  rwa [hsplit] at h

private def noParameterFormula (f : Formula L (Context.double Γ)) :
    ParameterizedFormula L (ParameterFreeNames L) (Context.double Γ) where
  formulaArity := n + (Context.sorts Γ).length
  formulaDomain := Context.double Γ
  source := fun i => .variable (.ofIndex i)
  formula := f

/-- The uniform bounds hold with the very same formulas in every elementary extension. -/
theorem Approximates.extend {φ : ℕ → Formula L (Context.double Γ)}
    {δ : DefinableDistance (Γ := Γ) M} (h : Approximates φ δ) (e : ElementaryEmbedding M N) :
    Approximates φ (extendDistance δ e) := by
  intro k b
  let q := StructureDefinablePredicate.ofFormula
    (M := M) (parameter := parameterFreeInterpretation M) (noParameterFormula (φ k))
  have hsource (a : M.Assignment (Context.double Γ)) :
      dist (q a) (δ a) ≤ predicateApproximationError k :=
    h k a
  have htarget := q.dist_extend_le δ e hsource b
  have hq : q.extend e b = (φ k).realize N b := by
    unfold q
    rw [StructureDefinablePredicate.extend_ofFormula]
    rfl
  rw [hq] at htarget
  exact htarget

variable (φ : ℕ → Formula L (Context.double Γ)) (δ : DefinableDistance (Γ := Γ) M)

/-- Each binary stage determines one predicate-parameter formula. -/
def evaluationFormulas (k : ℕ) : ParameterizedFormula L (Context.Variable Γ) Γ :=
  FormulaMetricQuotient.ofBinaryFormula (φ k)

variable (h : Approximates φ δ)

include h in
private theorem profile_mem_codedPredicates (a : M.Assignment Γ) :
    distanceProfile M δ a ∈ codedPredicates (evaluationFormulas φ) M := by
  intro k
  refine ⟨fun _ v => v.lookup a, (UniformFun.dist_le (predicateApproximationError_pos k).le).mpr ?_⟩
  intro b
  change dist ((evaluationFormulas φ k).value M (fun _ v => v.lookup a) b)
    (δ (Context.doubleAssignment M Γ a b)) ≤ predicateApproximationError k
  rw [evaluationFormulas, FormulaMetricQuotient.value_ofBinaryFormula]
  exact h k (Context.doubleAssignment M Γ a b)

/-- Include the distance-profile closure in the space of the chosen approximating formulas. -/
def includeProfile (q : ProfileSpace M δ) :
    PredicateCanonicalParameterSpace (evaluationFormulas φ) M :=
  ⟨q.1, closure_mono (Set.forall_mem_range.mpr (profile_mem_codedPredicates φ δ h)) q.2⟩

theorem isometry_includeProfile : Isometry (includeProfile φ δ h) :=
  fun _ _ => rfl

private def anyTuple : M.Assignment Γ :=
  fun j => Classical.choice (M.carrierNonempty (Γ j))

private theorem profileNonempty : Nonempty (ProfileSpace M δ) :=
  ⟨profileCode M δ (anyTuple (Γ := Γ) (M := M))⟩

/-- The real carriers and the completed quotient carrier in the common language. -/
def quotientCarrier : (PredicateParameterExpansion.signature (evaluationFormulas φ)).SortType → Type x
  | some s => M.Carrier s
  | none => ProfileSpace M δ

instance quotientCarrierPseudoMetric (s : (PredicateParameterExpansion.signature (evaluationFormulas φ)).SortType) :
    PseudoMetricSpace (quotientCarrier φ δ s) :=
  match s with
  | some s => M.carrierPseudoMetric s
  | none => inferInstanceAs (PseudoMetricSpace (ProfileSpace M δ))

/-- Adjoin the completed distance-profile sort and its evaluation predicate. -/
def expandQuotient : Prestructure (PredicateParameterExpansion.signature (evaluationFormulas φ)) where
  Carrier := quotientCarrier φ δ
  carrierNonempty
    | some s => M.carrierNonempty s
    | none => profileNonempty δ
  carrierPseudoMetric := quotientCarrierPseudoMetric φ δ
  diameter_le
    | some s, x, y => M.diameter_le s x y
    | none, x, y => by
      change nndist (includeProfile φ δ h x) (includeProfile φ δ h y) ≤ (1 : ℝ≥0)
      exact_mod_cast PredicateCanonicalParameterSpace.dist_le_one (evaluationFormulas φ)
        (includeProfile φ δ h x) (includeProfile φ δ h y)
  functionInterpretation
    | .real f => M.functionInterpretation f
  predicateInterpretation
    | .real r => M.predicateInterpretation r
    | .evaluate => fun a => UniformFun.toFun (a 0).1 (fun j => a j.succ)
  function_control := by
    intro arity domain codomain f a b
    cases f with
    | real f => exact M.function_control f a b
  predicate_control := by
    intro arity domain r a b
    cases r with
    | real r => exact M.predicate_control r a b
    | evaluate =>
      let P := PredicateParameterExpansion.expand (evaluationFormulas φ) M
        ⟨includeProfile φ δ h (profileCode M δ (anyTuple (Γ := Γ) (M := M)))⟩
      let a' : P.Assignment (Fin.cons none (some ∘ Γ)) :=
        Fin.cons (includeProfile φ δ h (a 0)) (fun j => a j.succ)
      let b' : P.Assignment (Fin.cons none (some ∘ Γ)) :=
        Fin.cons (includeProfile φ δ h (b 0)) (fun j => b j.succ)
      have hd : P.assignmentNNDist a' b' =
          tupleNNDist (L := PredicateParameterExpansion.signature (evaluationFormulas φ))
            (quotientCarrier φ δ) a b := by
        unfold Prestructure.assignmentNNDist tupleNNDist
        apply Finset.sup_congr rfl
        intro j _
        cases j using Fin.cases <;> rfl
      let control := PredicateCanonicalParameterSpace.evaluationSymbolControl (evaluationFormulas φ)
      calc
        _ ≤ control (P.assignmentNNDist a' b') :=
          P.predicate_control' PredicateParameterExpansion.Predicate.evaluate a' b'
        _ = _ := congrArg control.toFun hd

@[simp]
theorem reduct_expandQuotient :
    PredicateParameterExpansion.reduct (evaluationFormulas φ) (expandQuotient φ δ h) = M := by
  cases M
  rfl

@[simp]
theorem evaluate_expandQuotient (q : ProfileSpace M δ) (a : M.Assignment Γ) :
    (expandQuotient φ δ h).predicateInterpretation PredicateParameterExpansion.Predicate.evaluate
      (Fin.cons q a) = UniformFun.toFun q.1 a :=
  rfl

/-- The quotient expansion of a separated real structure is separated. -/
def expandQuotientStructure (A : Structure.{u, v, w, x} L)
    (δ : DefinableDistance (Γ := Γ) A.toPrestructure) (h : Approximates φ δ) :
    Structure (PredicateParameterExpansion.signature (evaluationFormulas φ)) where
  toPrestructure := expandQuotient φ δ h
  eq_of_nndist_eq_zero := by
    intro s a b hab
    cases s with
    | some s => exact A.eq_of_nndist_eq_zero hab
    | none =>
      change nndist (α := ProfileSpace A.toPrestructure δ) a b = 0 at hab
      exact (nndist_eq_zero (γ := ProfileSpace A.toPrestructure δ)).mp hab

variable (hδ : IsPseudometric M δ) (e : ElementaryEmbedding M N)

include hδ in
/-- The evaluation symbol gives the distance to the code of its real argument. -/
theorem evaluate_expandQuotient_eq_dist (q : ProfileSpace M δ) (a : M.Assignment Γ) :
    ((expandQuotient φ δ h).predicateInterpretation PredicateParameterExpansion.Predicate.evaluate
      (Fin.cons q a) : ℝ) = dist q (profileCode M δ a) :=
  hδ.evaluate_eq_dist_profileCode q a

/-- A real elementary embedding lifts to a structure embedding between
the two quotient expansions in their common language. -/
def embedQuotient : Embedding (expandQuotient φ δ h) (expandQuotient φ (extendDistance δ e) (h.extend e)) where
  toFun
    | some s => e s
    | none => hδ.mapProfile e
  isometry
    | some s => e.isometry s
    | none => hδ.isometry_mapProfile e
  map_function := by
    intro arity domain codomain f a
    cases f with
    | real f => exact e.map_function f a
  map_predicate := by
    intro arity domain r a
    cases r with
    | real r => exact e.map_predicate r a
    | evaluate => exact (hδ.evaluate_mapProfile_mapAssignment e (a 0) (fun j => a j.succ)).symm

@[simp]
theorem embedQuotient_profileCode (a : M.Assignment Γ) :
    embedQuotient φ δ h hδ e none (profileCode M δ a) =
      profileCode N (extendDistance δ e) (e.toEmbedding.mapAssignment a) :=
  hδ.mapProfile_profileCode e a

end

end ContinuousLogic.DefinableMetricQuotient
