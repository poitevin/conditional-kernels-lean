import ConditionalKernelsNondividing.DefinableMetricQuotient
import ContinuousLogic.Types.DefinableMaps

/-! Transport of definable pseudometrics through real elementary embeddings. -/

namespace ContinuousLogic.DefinableMetricQuotient

open Set UniformSpace

noncomputable section

universe u v w x y a

variable {L : Signature.{u, v, w}} {d k : ℕ} {Γ : Context L d} {Δ : Context L k}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

private theorem lookup_mapAssignment (e : ElementaryEmbedding M N) (a : M.Assignment Δ)
    {s : L.SortType} (v : Context.Variable Δ s) :
    v.lookup (e.toEmbedding.mapAssignment a) = e s (v.lookup a) := by
  cases v
  rfl

private theorem pullAssignment_mapAssignment (ρ : Context.Renaming Γ Δ)
    (e : ElementaryEmbedding M N) (a : M.Assignment Δ) :
    ρ.pullAssignment (e.toEmbedding.mapAssignment a) =
      e.toEmbedding.mapAssignment (ρ.pullAssignment a) := by
  funext j
  exact lookup_mapAssignment e a (ρ (.ofIndex j))

private theorem reindexVariables_extend
    (δ : DefinableDistance (Γ := Γ) M)
    (ρ : Context.Renaming (Context.double Γ) Δ) (e : ElementaryEmbedding M N) :
    (δ.extend e).reindexVariables ρ = (δ.reindexVariables ρ).extend e := by
  apply StructureDefinablePredicate.extend_unique
  intro a
  rw [StructureDefinablePredicate.reindexVariables_apply, pullAssignment_mapAssignment,
    StructureDefinablePredicate.extend_mapAssignment, StructureDefinablePredicate.reindexVariables_apply]

/-- Extend a parameter-free definable distance predicate along a real elementary embedding. -/
def extendDistance (δ : DefinableDistance (Γ := Γ) M) (e : ElementaryEmbedding M N) :
    DefinableDistance (Γ := Γ) N where
  toFun := δ.extend e
  exists_formula_uniformly_close := by
    intro ε hε
    obtain ⟨f, hf⟩ := (δ.extend e).exists_formula_uniformly_close hε
    have hparams : (fun s (name : ParameterFreeNames L s) =>
        e s (parameterFreeInterpretation M s name)) = parameterFreeInterpretation N := by
      funext s name
      cases name
    refine ⟨f, fun a => ?_⟩
    have hvalue : f.value N (parameterFreeInterpretation N) a =
        f.value N (fun s name => e s (parameterFreeInterpretation M s name)) a :=
      congrArg (fun param => f.value N param a) hparams.symm
    rw [hvalue]
    exact hf a

private theorem closed_values_extend {I : Type a}
    (δ : DefinableDistance (Γ := Γ) M) (e : ElementaryEmbedding M N)
    (ρ : I → Context.Renaming (Context.double Γ) Δ)
    (S : Set (I → TruthValue)) (hS : IsClosed S)
    (hM : ∀ a : M.Assignment Δ, (fun i => δ (Context.Renaming.pullAssignment (ρ i) a)) ∈ S)
    (b : N.Assignment Δ) :
    (fun i => extendDistance δ e (Context.Renaming.pullAssignment (ρ i) b)) ∈ S := by
  let F (t : CompleteTypeSpace M (parameterFreeInterpretation M) Δ) (i : I) :=
    (δ.reindexVariables (ρ i)).toContinuousMap t
  have hF : Continuous F := continuous_pi fun i => (δ.reindexVariables (ρ i)).toContinuousMap.continuous
  let t := CompleteTypeSpace.typeOfElementaryExtension (parameter := parameterFreeInterpretation M) e b
  have hmem : F t ∈ S := by
    refine (CompleteTypeSpace.denseRange_realizedType M (parameterFreeInterpretation M)).induction_on
      t (hS.preimage hF) ?_
    intro a
    have he : F (CompleteTypeSpace.realizedType M (parameterFreeInterpretation M) a) =
        fun i => δ (Context.Renaming.pullAssignment (ρ i) a) := by
      funext i
      exact (δ.reindexVariables (ρ i)).toContinuousMap_realizedType a
    change F (CompleteTypeSpace.realizedType M (parameterFreeInterpretation M) a) ∈ S
    rw [he]
    exact hM a
  have he : F t = fun i => extendDistance δ e (Context.Renaming.pullAssignment (ρ i) b) := by
    funext i
    change (δ.reindexVariables (ρ i)).extend e b = _
    rw [← reindexVariables_extend]
    rfl
  rwa [he] at hmem

private def tailRenaming {m : ℕ} (head : Context L (m + 1)) (l : Context.Renaming head Δ) :
    Context.Renaming (fun i : Fin m => head i.succ) Δ
  | _, .ofIndex j => l (.ofIndex j.succ)

/-- Combine a renaming of each block of a prepended context into one renaming. -/
def prependRenamings (Δ : Context L k) :
    {m : ℕ} → (head : Context L m) → Context.Renaming head Δ →
    {n : ℕ} → (tail : Context L n) → Context.Renaming tail Δ →
      Context.Renaming (Context.prepend (Context.sorts head) tail) Δ
  | 0, _, _, _, _, r => r
  | m + 1, head, l, _, tail, r => fun v =>
    match v with
    | .ofIndex j => Fin.cases (l (.ofIndex 0))
        (fun i => prependRenamings Δ (fun k : Fin m => head k.succ)
          (tailRenaming head l) tail r (.ofIndex i)) j

theorem pullAssignment_prependRenamings (M : Prestructure L) (b : M.Assignment Δ) :
    {m : ℕ} → (head : Context L m) → (l : Context.Renaming head Δ) →
    {n : ℕ} → (tail : Context L n) → (r : Context.Renaming tail Δ) →
    Context.Renaming.pullAssignment (prependRenamings Δ head l tail r) b =
      Context.prependSortsAssignment M head (l.pullAssignment b) tail (r.pullAssignment b)
  | 0, _, _, _, _, _ => rfl
  | m + 1, head, l, _, tail, r => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (pullAssignment_prependRenamings M b (fun k : Fin m => head k.succ)
        (tailRenaming head l) tail r) j

private abbrev tripleContext (Γ : Context L d) :=
  Context.prepend (Context.sorts Γ) (Context.double Γ)

private def tripleProjection (Γ : Context L d) (i : Fin 3) :
    Context.Renaming Γ (tripleContext Γ) :=
  Fin.cases (fun v => v.inSortsPrepend (suffix := Context.double Γ))
    (Fin.cases (fun v => (Context.leftDoubleRenaming v).prependSuffix (Context.sorts Γ))
      (fun _ v => (Context.rightDoubleRenaming v).prependSuffix (Context.sorts Γ))) i

private def tripleAssignment (M : Prestructure L) (a : Fin 3 → M.Assignment Γ) :
    M.Assignment (tripleContext Γ) :=
  Context.prependSortsAssignment M Γ (a 0) (Context.double Γ) (Context.doubleAssignment M Γ (a 1) (a 2))

private theorem pullAssignment_tripleProjection (M : Prestructure L)
    (a : Fin 3 → M.Assignment Γ) (i : Fin 3) :
    Context.Renaming.pullAssignment (tripleProjection Γ i) (tripleAssignment M a) = a i := by
  fin_cases i
  · funext j
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M Γ (a 0)
      (Context.double Γ) (Context.doubleAssignment M Γ (a 1) (a 2)) (.ofIndex j)
  · funext j
    exact (Context.Variable.lookup_prependSuffix_prependSortsAssignment M Γ (a 0)
      (Context.double Γ) (Context.doubleAssignment M Γ (a 1) (a 2))
      (Context.leftDoubleRenaming (.ofIndex j))).trans
      (Context.leftDoubleRenaming_lookup_doubleAssignment M Γ (a 1) (a 2) (.ofIndex j))
  · funext j
    exact (Context.Variable.lookup_prependSuffix_prependSortsAssignment M Γ (a 0)
      (Context.double Γ) (Context.doubleAssignment M Γ (a 1) (a 2))
      (Context.rightDoubleRenaming (.ofIndex j))).trans
      (Context.rightDoubleRenaming_lookup_doubleAssignment M Γ (a 1) (a 2) (.ofIndex j))

private def pairProjection (Γ : Context L d) (ij : Fin 3 × Fin 3) :
    Context.Renaming (Context.double Γ) (tripleContext Γ) :=
  prependRenamings (tripleContext Γ) Γ (tripleProjection Γ ij.1) Γ (tripleProjection Γ ij.2)

private theorem pullAssignment_pairProjection (M : Prestructure L) (b : M.Assignment (tripleContext Γ))
    (ij : Fin 3 × Fin 3) :
    Context.Renaming.pullAssignment (pairProjection Γ ij) b =
      Context.doubleAssignment M Γ (Context.Renaming.pullAssignment (tripleProjection Γ ij.1) b)
        (Context.Renaming.pullAssignment (tripleProjection Γ ij.2) b) :=
  pullAssignment_prependRenamings M b Γ (tripleProjection Γ ij.1) Γ (tripleProjection Γ ij.2)

private def triplePairFormula (f : Formula L (Context.double Γ)) (ij : Fin 3 × Fin 3) :
    Formula L (tripleContext Γ) :=
  f.substitute (fun v => .variable (pairProjection Γ ij v))

private theorem realize_triplePairFormula (f : Formula L (Context.double Γ)) (ij : Fin 3 × Fin 3)
    (b : M.Assignment (tripleContext Γ)) :
    (triplePairFormula f ij).realize M b = f.realize M (Context.doubleAssignment M Γ
      (Context.Renaming.pullAssignment (tripleProjection Γ ij.1) b)
      (Context.Renaming.pullAssignment (tripleProjection Γ ij.2) b)) := by
  simp only [triplePairFormula, Formula.realize_substitute, Term.realize_variable]
  exact congrArg (f.realize M) (pullAssignment_pairProjection M b ij)

/-- A closed constraint on formula values at pairs from three real tuples transfers to
elementary extensions. All pairs use the same finite context. -/
theorem closed_pairFormula_values_extend {I : Type a} (e : ElementaryEmbedding M N)
    (formulas : I → Formula L (Context.double Γ)) (pairs : I → Fin 3 × Fin 3)
    (S : Set (I → TruthValue)) (hS : IsClosed S)
    (hM : ∀ b : Fin 3 → M.Assignment Γ, (fun i => (formulas i).realize M
      (Context.doubleAssignment M Γ (b (pairs i).1) (b (pairs i).2))) ∈ S)
    (b : Fin 3 → N.Assignment Γ) :
    (fun i => (formulas i).realize N (Context.doubleAssignment N Γ (b (pairs i).1) (b (pairs i).2))) ∈ S := by
  let f (i : I) := ParameterizedFormula.ofObjectFormula (Parameters := ParameterFreeNames L)
    (triplePairFormula (formulas i) (pairs i))
  let values (t : CompleteTypeSpace M (parameterFreeInterpretation M) (tripleContext Γ)) (i : I) := t.1 (f i)
  have hvalues : Continuous values := continuous_pi fun i => (continuous_apply (f i)).comp continuous_subtype_val
  let t := CompleteTypeSpace.typeOfElementaryExtension (parameter := parameterFreeInterpretation M) e
    (tripleAssignment N b)
  have ht : values t ∈ S := by
    refine (CompleteTypeSpace.denseRange_realizedType M (parameterFreeInterpretation M)).induction_on
      t (hS.preimage hvalues) ?_
    intro c
    simpa only [values, CompleteTypeSpace.realizedType_apply, f, ParameterizedFormula.value_ofObjectFormula,
      realize_triplePairFormula] using hM (fun j => Context.Renaming.pullAssignment (tripleProjection Γ j) c)
  simpa only [values, t, CompleteTypeSpace.typeOfElementaryExtension_apply, f,
    ParameterizedFormula.value_ofObjectFormula, realize_triplePairFormula, pullAssignment_tripleProjection] using ht

private def metricTests : Set (Fin 3 × Fin 3 → TruthValue) :=
  {v | (v (0, 0) : ℝ) = 0 ∧ (v (0, 1) : ℝ) = (v (1, 0) : ℝ) ∧
    (v (0, 2) : ℝ) ≤ (v (0, 1) : ℝ) + (v (1, 2) : ℝ)}

private theorem isClosed_metricTests : IsClosed metricTests := by
  have hc (ij : Fin 3 × Fin 3) : Continuous (fun v : Fin 3 × Fin 3 → TruthValue => (v ij : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply ij)
  exact (isClosed_eq (hc (0, 0)) continuous_const).inter
    ((isClosed_eq (hc (0, 1)) (hc (1, 0))).inter
      (isClosed_le (hc (0, 2)) ((hc (0, 1)).add (hc (1, 2)))))

/-- The canonical extension of a definable pseudometric is again a pseudometric. -/
theorem IsPseudometric.extend {δ : DefinableDistance (Γ := Γ) M}
    (h : IsPseudometric M δ) (e : ElementaryEmbedding M N) :
    IsPseudometric N (extendDistance δ e) := by
  have htest (a : Fin 3 → N.Assignment Γ) :
      (fun ij : Fin 3 × Fin 3 => distanceValue N (extendDistance δ e) (a ij.1) (a ij.2)) ∈ metricTests := by
    have ht := closed_values_extend δ e (pairProjection Γ) metricTests isClosed_metricTests
      (fun b => by
        simp only [pullAssignment_pairProjection, metricTests, Set.mem_setOf_eq]
        exact ⟨h.zero _, h.symm _ _, h.triangle _ _ _⟩)
      (tripleAssignment N a)
    simpa only [pullAssignment_pairProjection, pullAssignment_tripleProjection] using ht
  exact ⟨fun a => (htest ![a, a, a]).1,
    fun a b => (htest ![a, b, b]).2.1,
    fun a b c => (htest ![a, b, c]).2.2⟩

/-- Coordinatewise embedding of a prepended assignment commutes with the two blocks. -/
theorem mapAssignment_prependSortsAssignment (e : ElementaryEmbedding M N) :
    {m : ℕ} → (head : Context L m) → (a : M.Assignment head) →
    {n : ℕ} → (tail : Context L n) → (b : M.Assignment tail) →
    e.toEmbedding.mapAssignment (Context.prependSortsAssignment M head a tail b) =
      Context.prependSortsAssignment N head (e.toEmbedding.mapAssignment a)
        tail (e.toEmbedding.mapAssignment b)
  | 0, _, _, _, _, _ => rfl
  | m + 1, head, a, _, tail, b => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (mapAssignment_prependSortsAssignment e (fun i : Fin m => head i.succ)
        (fun i => a i.succ) tail b) j

theorem distanceValue_extend_mapAssignment (δ : DefinableDistance (Γ := Γ) M)
    (e : ElementaryEmbedding M N) (a b : M.Assignment Γ) :
    distanceValue N (extendDistance δ e) (e.toEmbedding.mapAssignment a) (e.toEmbedding.mapAssignment b) =
      distanceValue M δ a b := by
  change δ.extend e (Context.doubleAssignment N Γ (e.toEmbedding.mapAssignment a)
    (e.toEmbedding.mapAssignment b)) = δ (Context.doubleAssignment M Γ a b)
  unfold Context.doubleAssignment
  rw [← mapAssignment_prependSortsAssignment]
  exact δ.extend_mapAssignment e _

namespace IsPseudometric

variable {δ : DefinableDistance (Γ := Γ) M} (h : IsPseudometric M δ)
  (e : ElementaryEmbedding M N)

/-- An elementary embedding on real tuples preserves the definable pseudometric. -/
def mapPoint (a : h.Point) : (h.extend e).Point :=
  e.toEmbedding.mapAssignment a

theorem isometry_mapPoint : Isometry (h.mapPoint e) :=
  Isometry.of_dist_eq fun a b => congrArg Subtype.val (distanceValue_extend_mapAssignment δ e a b)

private def mapSeparationQuotient : SeparationQuotient h.Point → SeparationQuotient (h.extend e).Point :=
  SeparationQuotient.lift' (SeparationQuotient.mk ∘ h.mapPoint e)

private theorem mapSeparationQuotient_mk (a : h.Point) :
    h.mapSeparationQuotient e (SeparationQuotient.mk a) = SeparationQuotient.mk (h.mapPoint e a) :=
  SeparationQuotient.lift'_mk (SeparationQuotient.uniformContinuous_mk.comp
    (h.isometry_mapPoint e).uniformContinuous) a

private theorem isometry_mapSeparationQuotient : Isometry (h.mapSeparationQuotient e) := by
  apply Isometry.of_dist_eq
  intro q r
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk r
  rw [mapSeparationQuotient_mk, mapSeparationQuotient_mk,
    SeparationQuotient.dist_mk, SeparationQuotient.dist_mk]
  exact (h.isometry_mapPoint e).dist_eq a b

/-- The induced map on the completed metric quotients. -/
def mapCompletedQuotient :
    Completion (SeparationQuotient h.Point) → Completion (SeparationQuotient (h.extend e).Point) :=
  Completion.map (h.mapSeparationQuotient e)

theorem isometry_mapCompletedQuotient : Isometry (h.mapCompletedQuotient e) :=
  (h.isometry_mapSeparationQuotient e).completion_map

/-- The induced isometry of completed distance-profile spaces. -/
def mapProfile : ProfileSpace M δ → ProfileSpace N (extendDistance δ e) :=
  (h.extend e).completedQuotientEquiv ∘ h.mapCompletedQuotient e ∘ h.completedQuotientEquiv.symm

theorem isometry_mapProfile : Isometry (h.mapProfile e) :=
  (h.extend e).completedQuotientEquiv.isometry.comp
    ((h.isometry_mapCompletedQuotient e).comp h.completedQuotientEquiv.symm.isometry)

@[simp]
theorem mapProfile_profileCode (a : h.Point) :
    h.mapProfile e (profileCode M δ a) = profileCode N (extendDistance δ e) (e.toEmbedding.mapAssignment a) := by
  have ha : h.completedQuotientEquiv.symm (profileCode M δ a) =
      ((SeparationQuotient.mk a : SeparationQuotient h.Point) : Completion (SeparationQuotient h.Point)) := by
    apply h.completedQuotientEquiv.injective
    rw [IsometryEquiv.apply_symm_apply, completedQuotientEquiv_coe, separationProfile_mk]
  unfold mapProfile
  simp only [Function.comp_apply, ha, mapCompletedQuotient,
    Completion.map_coe (h.isometry_mapSeparationQuotient e).uniformContinuous,
    mapSeparationQuotient_mk, completedQuotientEquiv_coe, separationProfile_mk]
  rfl

/-- Evaluating a transported profile on transported real arguments
recovers its value in the source model. -/
theorem evaluate_mapProfile_mapAssignment (q : ProfileSpace M δ) (a : h.Point) :
    UniformFun.toFun (h.mapProfile e q).1 (e.toEmbedding.mapAssignment a) =
      UniformFun.toFun q.1 a := by
  apply Subtype.ext
  rw [(h.extend e).evaluate_eq_dist_profileCode,
    ← h.mapProfile_profileCode e a, (h.isometry_mapProfile e).dist_eq,
    h.evaluate_eq_dist_profileCode]

end IsPseudometric

end

end ContinuousLogic.DefinableMetricQuotient
