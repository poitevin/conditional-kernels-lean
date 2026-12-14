import ConditionalKernelsNondividing.FormulaCanonicalParameters

/-! Completed canonical-parameter spaces for countable formula approximations. -/

namespace ContinuousLogic

open Set
open scoped UniformConvergence

noncomputable section

universe u v w x y z t

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}

/-- Approximation error at a position in a countable formula code. -/
def predicateApproximationError (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem predicateApproximationError_pos (k : ℕ) : 0 < predicateApproximationError k := by
  unfold predicateApproximationError
  positivity

/-- Uniform predicates which admit instances of the prescribed formulas
approximating them at the prescribed rate. The parameters may vary with
the index of the approximation. -/
def codedPredicates (formulas : ℕ → ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) : Set (M.Assignment Γ →ᵤ TruthValue) :=
  {q | ∀ k, ∃ parameter : ∀ s, Names s → M.Carrier s,
    dist ((formulas k).uniformValue M parameter) q ≤ predicateApproximationError k}

/-- The completed metric space of predicates coded by a formula sequence. -/
abbrev PredicateCanonicalParameterSpace (formulas : ℕ → ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) :=
  ↥(closure (codedPredicates formulas M))

instance (formulas : ℕ → ParameterizedFormula L Names Γ) (M : Prestructure.{u, v, w, x} L) :
    CompleteSpace (PredicateCanonicalParameterSpace formulas M) :=
  isClosed_closure.completeSpace_coe

variable {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- Every definable predicate has a canonical parameter in a completed
space obtained from a countable sequence of its formula approximations. -/
theorem StructureDefinablePredicate.exists_predicateCanonicalParameter
    {parameter : ∀ s, Names s → M.Carrier s}
    (p : StructureDefinablePredicate L Names Γ M parameter) :
    ∃ (formulas : ℕ → ParameterizedFormula L Names Γ)
      (q : PredicateCanonicalParameterSpace formulas M), UniformFun.toFun q.1 = p.toFun := by
  choose formulas hformulas using fun k =>
    p.exists_formula_uniformly_close (predicateApproximationError_pos k)
  let f := UniformFun.ofFun p.toFun
  have hf : f ∈ codedPredicates formulas M := by
    intro k
    refine ⟨parameter, (UniformFun.dist_le (predicateApproximationError_pos k).le).mpr ?_⟩
    exact fun a => (hformulas k a).le
  exact ⟨formulas, ⟨f, subset_closure hf⟩, rfl⟩

/-- A completed canonical parameter still represents a definable
predicate over the real parameters of the model. -/
def PredicateCanonicalParameterSpace.toDefinablePredicate
    {formulas : ℕ → ParameterizedFormula L Names Γ} (q : PredicateCanonicalParameterSpace formulas M) :
    StructureDefinablePredicate L M.Carrier Γ M (fun _ x => x) where
  toFun := UniformFun.toFun q.1
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨f, hf, hclose⟩ := Metric.mem_closure_iff.mp q.2 (ε / 2) (half_pos hε)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨parameter, hparameter⟩ := hf k
    have hdist := dist_triangle ((formulas k).uniformValue M parameter) f q.1
    rw [dist_comm q.1 f] at hclose
    change predicateApproximationError k < ε / 2 at hk
    have hsmall : dist ((formulas k).uniformValue M parameter) q.1 < ε := by linarith
    refine ⟨(formulas k).reindexParameters parameter, fun a => ?_⟩
    rw [ParameterizedFormula.value_reindexParameters]
    exact ((UniformFun.dist_le (f := (formulas k).uniformValue M parameter)
      (g := q.1) dist_nonneg).mp le_rfl a).trans_lt hsmall

/-- Isomorphisms transport completed predicates in each formula-sequence
parameter space, using the uniform action on predicate values. -/
def mapPredicateCanonicalParameterSpace (formulas : ℕ → ParameterizedFormula L Names Γ)
    (σ : Isomorphism M N) :
    PredicateCanonicalParameterSpace formulas M ≃ᵢ PredicateCanonicalParameterSpace formulas N := by
  let F := ParameterizedFormula.mapUniformPredicate σ Γ
  have hF : MapsTo F (codedPredicates formulas M) (codedPredicates formulas N) := by
    intro q hq k
    obtain ⟨c, hc⟩ := hq k
    refine ⟨fun s a => σ s (c s a), ?_⟩
    rw [← ParameterizedFormula.mapUniformPredicate_uniformValue, F.isometry.dist_eq]
    exact hc
  have hFsymm : MapsTo F.symm (codedPredicates formulas N) (codedPredicates formulas M) := by
    intro q hq k
    obtain ⟨c, hc⟩ := hq k
    let d := fun s a => σ.symm s (c s a)
    refine ⟨d, ?_⟩
    have he : F ((formulas k).uniformValue M d) = (formulas k).uniformValue N c := by
      change ParameterizedFormula.mapUniformPredicate σ Γ ((formulas k).uniformValue M d) = _
      rw [ParameterizedFormula.mapUniformPredicate_uniformValue]
      congr 1
      exact funext fun s => funext fun a => (σ.toEquiv s).apply_symm_apply (c s a)
    rw [← F.isometry.dist_eq ((formulas k).uniformValue M d), he, F.apply_symm_apply]
    exact hc
  exact
    { toFun := fun q => ⟨F q.1, hF.closure F.continuous q.2⟩
      invFun := fun q => ⟨F.symm q.1, hFsymm.closure F.symm.continuous q.2⟩
      left_inv := fun q => Subtype.ext (F.symm_apply_apply q.1)
      right_inv := fun q => Subtype.ext (F.apply_symm_apply q.1)
      isometry_toFun := fun q p => F.isometry q.1 p.1 }

/-- Fixing the completed parameter is equivalent to preserving its
predicate on every tuple. -/
theorem mapPredicateCanonicalParameterSpace_eq_self_iff
    (formulas : ℕ → ParameterizedFormula L Names Γ)
    (σ : Isomorphism M M) (q : PredicateCanonicalParameterSpace formulas M) :
    mapPredicateCanonicalParameterSpace formulas σ q = q ↔
      ∀ a, UniformFun.toFun q.1 (σ.symm.toEmbedding.mapAssignment a) = UniformFun.toFun q.1 a := by
  constructor
  · intro h a
    exact congrArg (fun f : PredicateCanonicalParameterSpace formulas M => UniformFun.toFun f.1 a) h
  · intro h
    exact Subtype.ext (UniformFun.toFun.injective (funext h))

@[simp]
theorem mapPredicateCanonicalParameterSpace_id
    (formulas : ℕ → ParameterizedFormula L Names Γ)
    (q : PredicateCanonicalParameterSpace formulas M) :
    mapPredicateCanonicalParameterSpace formulas (Isomorphism.id M) q = q := by
  apply (mapPredicateCanonicalParameterSpace_eq_self_iff formulas (Isomorphism.id M) q).mpr
  intro a
  apply congrArg (UniformFun.toFun q.1)
  funext i
  exact ((Isomorphism.id M).toEquiv (Γ i)).apply_symm_apply (a i)

theorem mapPredicateCanonicalParameterSpace_comp
    (formulas : ℕ → ParameterizedFormula L Names Γ) {O : Prestructure.{u, v, w, t} L}
    (τ : Isomorphism N O) (σ : Isomorphism M N) (q : PredicateCanonicalParameterSpace formulas M) :
    mapPredicateCanonicalParameterSpace formulas τ (mapPredicateCanonicalParameterSpace formulas σ q) =
      mapPredicateCanonicalParameterSpace formulas (τ.comp σ) q := by
  apply Subtype.ext
  apply UniformFun.toFun.injective
  funext a
  change UniformFun.toFun q.1 (σ.symm.toEmbedding.mapAssignment (τ.symm.toEmbedding.mapAssignment a)) =
    UniformFun.toFun q.1 ((τ.comp σ).symm.toEmbedding.mapAssignment a)
  apply congrArg (UniformFun.toFun q.1)
  funext i
  apply ((τ.comp σ).toEquiv (Γ i)).injective
  change τ (Γ i) (σ (Γ i) (σ.symm (Γ i) (τ.symm (Γ i) (a i)))) =
    (τ.comp σ) (Γ i) ((τ.comp σ).symm (Γ i) (a i))
  calc
    _ = τ (Γ i) (τ.symm (Γ i) (a i)) :=
      congrArg (τ (Γ i)) ((σ.toEquiv (Γ i)).apply_symm_apply _)
    _ = a i := (τ.toEquiv (Γ i)).apply_symm_apply _
    _ = _ := (((τ.comp σ).toEquiv (Γ i)).apply_symm_apply _).symm

end

end ContinuousLogic
