import ConditionalKernelsNondividing.ModelInvariantExtensions

/-! Definable extensions of types over stable elementary submodels. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {N : Prestructure.{u, v, w, y} L} {M : Prestructure.{u, v, w, x} L}
  (e : ElementaryEmbedding N M)

private theorem lookup_mapAssignment {m : ℕ} {Δ : Context L m} (b : N.Assignment Δ)
    {s : L.SortType} (v : Context.Variable Δ s) :
    v.lookup (e.toEmbedding.mapAssignment b) = e s (v.lookup b) := by
  cases v
  rfl

private theorem value_map_instance (θ : FormulaSchema Γ) (a : N.Assignment Γ) (b : N.Assignment θ.domain) :
    θ.formula.value M (fun _ v => v.lookup (e.toEmbedding.mapAssignment b)) (e.toEmbedding.mapAssignment a) =
      θ.formula.value N (fun _ v => v.lookup b) a := by
  have hv := congrArg (fun p => p.1 (θ.formula.reindexParameters (fun _ v => v.lookup b)))
    (typeOfElementaryExtension_mapAssignment (parameter := fun _ p => p) e a)
  simpa only [typeOfElementaryExtension_apply, realizedType_apply, ParameterizedFormula.value_reindexParameters,
    lookup_mapAssignment] using hv

private theorem pullback_sectionValue (θ : FormulaSchema Γ) (q : OverModel M Γ) (b : N.Assignment θ.domain) :
    θ.sectionValue (pullbackAlong e q) b = θ.sectionValue q (e.toEmbedding.mapAssignment b) := by
  unfold FormulaSchema.sectionValue
  rw [pullbackAlong_val]
  change q.1 ((θ.formula.reindexParameters (fun _ v => v.lookup b)).reindexParameters (fun s a => e s a)) = _
  rw [reindexParameters_reindexParameters]
  simp only [lookup_mapAssignment]

/-- A finitely satisfiable extension agrees with the canonical extension of the source
type's formula definitions. Stability is required only in the source model. -/
theorem FormulaSchema.sectionValue_eq_extend_of_finitelySatisfiable
    (θ : FormulaSchema Γ) (hstable : HasStableFormulas N)
    {q : OverModel M Γ} (hq : FinitelySatisfiableIn (fun s a => e s a) q) (b : M.Assignment θ.domain) :
    θ.sectionValue q b =
      ((θ.sectionDefinition (pullbackAlong e q) (hasDefinableFormulaSections_of_stable hstable _)).extend e) b := by
  let p := pullbackAlong e q
  let d := θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)
  let t : OverModel N θ.domain := typeOfElementaryExtension (parameter := fun _ a => a) e b
  let value (a : N.Assignment Γ) (c : N.Assignment θ.domain) :=
    θ.formula.value N (fun _ v => v.lookup c) a
  let right (a : N.Assignment Γ) := θ.formula.value M (fun _ v => v.lookup b) (e.toEmbedding.mapAssignment a)
  change θ.sectionValue q b = d.toContinuousMap t
  apply IsStableRelation.eq_of_finite_approximations value (θ.sectionValue p) right
    (θ.sectionValue q b) (d.toContinuousMap t) (hstable _ Γ θ)
  · intro k c ε hε
    let φ : Fin k ⊕ Unit → ParameterizedFormula L M.Carrier Γ
      | .inl j => θ.formula.reindexParameters (fun _ v => v.lookup (e.toEmbedding.mapAssignment (c j)))
      | .inr _ => θ.formula.reindexParameters (fun _ v => v.lookup b)
    obtain ⟨a, ha⟩ := hq.exists_tuple_approximate_formulaValues φ hε
    refine ⟨a, ?_, fun j => ?_⟩
    · simpa only [φ, right, ParameterizedFormula.value_reindexParameters, FormulaSchema.sectionValue]
        using ha (Sum.inr ())
    · have hv := ha (Sum.inl j)
      simp only [φ, ParameterizedFormula.value_reindexParameters] at hv
      have hd := congrArg (fun v => dist v (θ.sectionValue q (e.toEmbedding.mapAssignment (c j))))
        (value_map_instance e θ a (c j))
      have hv' : dist (value a (c j)) (θ.sectionValue q (e.toEmbedding.mapAssignment (c j))) < ε :=
        Eq.mp (congrArg (fun d : ℝ => d < ε) hd) hv
      simpa only [p, pullback_sectionValue] using hv'
  · intro k a ε hε
    let φ (j : Fin k) := θ.transpose.formula.reindexParameters (fun _ v => v.lookup (a j))
    obtain ⟨c, hc, hφ⟩ := exists_realizedType_close t d.toContinuousMap d.toContinuousMap.continuous φ hε
    refine ⟨c, ?_, fun j => ?_⟩
    · simpa only [StructureDefinablePredicate.toContinuousMap_realizedType, d, FormulaSchema.sectionDefinition]
        using hc
    · have h := hφ j
      have htarget : t.1 (φ j) = right (a j) := by
        simp only [t, typeOfElementaryExtension_apply, φ, ParameterizedFormula.value_reindexParameters]
        have heq : (fun s v => e s (v.lookup (a j))) =
            (fun s (v : Context.Variable Γ s) => v.lookup (e.toEmbedding.mapAssignment (a j))) :=
          funext fun s => funext fun v => (lookup_mapAssignment e (a j) v).symm
        exact (congrArg (fun names => θ.transpose.formula.value M names b) heq).trans
          (θ.value_transpose (e.toEmbedding.mapAssignment (a j)) b)
      rw [htarget] at h
      simpa only [φ, ParameterizedFormula.value_reindexParameters, FormulaSchema.value_transpose, value] using h

/-- In every elementary extension of a stable model, finitely satisfiable global
extensions have definitions over the embedded source model. -/
theorem hasDefinableFormulaSections_of_finitelySatisfiable_of_stable
    (hstable : HasStableFormulas N) {q : OverModel M Γ}
    (hq : FinitelySatisfiableIn (fun s a => e s a) q) :
    HasDefinableFormulaSections (fun s a => e s a) q := by
  intro θ ε hε
  let d := (θ.sectionDefinition (pullbackAlong e q) (hasDefinableFormulaSections_of_stable hstable _)).extend e
  obtain ⟨φ, hφ⟩ := d.exists_formula_uniformly_close hε
  refine ⟨φ, fun b => ?_⟩
  rw [θ.sectionValue_eq_extend_of_finitelySatisfiable e hstable hq b]
  exact hφ b

/-- A type over a stable model admits a global extension definable over that model
in every elementary extension, with finite satisfiability and invariance. -/
theorem exists_definableExtension_of_stable_elementaryEmbedding
    (hstable : HasStableFormulas N) (p : OverModel N Γ) :
    ∃ q : OverModel M Γ, pullbackAlong e q = p ∧
      HasDefinableFormulaSections (fun s a => e s a) q ∧
      FinitelySatisfiableIn (fun s a => e s a) q ∧ IsInvariantOver (fun s a => e s a) q := by
  obtain ⟨q, hq, hi, hp⟩ := exists_invariantExtension_of_elementaryEmbedding e p
  exact ⟨q, hp, hasDefinableFormulaSections_of_finitelySatisfiable_of_stable e hstable hq, hq, hi⟩

/-- Finite satisfiability determines a unique extension of a type over a stable model. -/
theorem eq_of_finitelySatisfiable_of_pullback_eq (hstable : HasStableFormulas N)
    {q r : OverModel M Γ} (hq : FinitelySatisfiableIn (fun s a => e s a) q)
    (hr : FinitelySatisfiableIn (fun s a => e s a) r) (heq : pullbackAlong e q = pullbackAlong e r) :
    q = r := by
  have hsections (θ : FormulaSchema Γ) (b : M.Assignment θ.domain) :
      θ.sectionValue q b = θ.sectionValue r b := by
    let g (p : OverModel N Γ) :=
      ((θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)).extend e) b
    exact (θ.sectionValue_eq_extend_of_finitelySatisfiable e hstable hq b).trans
      ((congrArg g heq).trans (θ.sectionValue_eq_extend_of_finitelySatisfiable e hstable hr b).symm)
  apply CompleteTypeSpace.ext
  intro φ
  let θ : FormulaSchema Γ := ⟨_, φ.finiteCodeDomain, φ.finiteCodeSchema⟩
  let b := φ.restrictFormulaCode M (fun _ a => a)
  have hφ : θ.formula.reindexParameters (fun _ v => v.lookup b) = φ := by
    refine (φ.reindex_finiteCodeSchema_restrictFormulaCode M (fun _ a => a)).trans ?_
    cases φ with
    | mk k Δ source formula =>
      have hs (j : Fin k) : (source j).reindexParameters (fun _ a => a) = source j := by
        cases source j <;> rfl
      simp only [ParameterizedFormula.reindexParameters, funext hs]
  simpa only [FormulaSchema.sectionValue, hφ] using hsections θ b

/-- Every type over a stable model has a unique finitely satisfiable extension
to any elementary extension. -/
theorem existsUnique_finitelySatisfiableExtension_of_stable
    (hstable : HasStableFormulas N) (p : OverModel N Γ) :
    ∃! q : OverModel M Γ, FinitelySatisfiableIn (fun s a => e s a) q ∧ pullbackAlong e q = p := by
  obtain ⟨q, hq, _, hp⟩ := exists_invariantExtension_of_elementaryEmbedding e p
  refine ⟨q, ⟨hq, hp⟩, fun r hr => ?_⟩
  exact eq_of_finitelySatisfiable_of_pullback_eq e hstable hr.1 hq (hr.2.trans hp.symm)

end

end ContinuousLogic.CompleteTypeSpace
