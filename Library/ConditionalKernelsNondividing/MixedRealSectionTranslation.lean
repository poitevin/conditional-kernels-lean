import ConditionalKernelsNondividing.CountableQuotientStability

/-! Uniform real schema approximations of mixed sections that retain the
ORIGINAL real object context. One schema per stage works for ALL mixed
parameter codes, rather than choosing a formula separately for each tuple. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace Filter
open DefinableMetricQuotient (objectSources reindex_objectSources realize_objectSources)

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {Index : Type a} (F : Schema L Index)
  {M : Prestructure.{u, v, w, x} L}

private abbrev ParameterIndex {m : ℕ} (stage : ℕ) (Ξ : Context (signature F) m) :=
  Σ j : Fin m, Fin (codeArity F stage (Ξ j))

private abbrev parameterArity {m : ℕ} (stage : ℕ) (Ξ : Context (signature F) m) :=
  Fintype.card (ParameterIndex F stage Ξ)

private def parameterSort {m : ℕ} (stage : ℕ) (Ξ : Context (signature F) m)
    (i : ParameterIndex F stage Ξ) : L.SortType := codeContext F stage (Ξ i.1) i.2

/-- Finite real coordinates for the MIXED parameter tuple only. -/
def realParameterContext {m : ℕ} (stage : ℕ) (Ξ : Context (signature F) m) :
    Context L (parameterArity F stage Ξ) :=
  fun i => parameterSort F stage Ξ ((Fintype.equivFin (ParameterIndex F stage Ξ)).symm i)

def realParameterAssignment {m : ℕ} (stage : ℕ) {Ξ : Context (signature F) m}
    (b : ∀ j, ValueCode F M (Ξ j)) : M.Assignment (realParameterContext F stage Ξ) :=
  fun i =>
    let index := (Fintype.equivFin (ParameterIndex F stage Ξ)).symm i
    truncateCode F stage (b index.1) index.2

private def parameterVariable {m : ℕ} (stage : ℕ) {Ξ : Context (signature F) m} :
    {s : (signature F).SortType} → Context.Variable Ξ s →
      (i : Fin (codeArity F stage s)) →
        Context.Variable (realParameterContext F stage Ξ) (codeContext F stage s i)
  | _, .ofIndex j, i =>
    let e := Fintype.equivFin (ParameterIndex F stage Ξ)
    let index : ParameterIndex F stage Ξ := ⟨j, i⟩
    have hsort : realParameterContext F stage Ξ (e index) = codeContext F stage (Ξ j) i :=
      congrArg (parameterSort F stage Ξ) (e.symm_apply_apply index)
    hsort ▸ .ofIndex (e index)

private theorem lookup_parameterVariable {m : ℕ} (stage : ℕ) {Ξ : Context (signature F) m}
    (b : ∀ j, ValueCode F M (Ξ j)) {s : (signature F).SortType}
    (v : Context.Variable Ξ s) (i : Fin (codeArity F stage s)) :
    (parameterVariable F stage v i).lookup (realParameterAssignment F stage b) =
      truncateCode F stage (v.lookup b) i := by
  cases v with
  | ofIndex j =>
    let e := Fintype.equivFin (ParameterIndex F stage Ξ)
    let index : ParameterIndex F stage Ξ := ⟨j, i⟩
    have hsort : realParameterContext F stage Ξ (e index) = codeContext F stage (Ξ j) i :=
      congrArg (parameterSort F stage Ξ) (e.symm_apply_apply index)
    rw [show parameterVariable F stage (.ofIndex (Γ := Ξ) j) i =
        hsort ▸ Context.Variable.ofIndex (Γ := realParameterContext F stage Ξ) (e index) from rfl,
      Context.Variable.lookup_castSort]
    have hentry (p : ParameterIndex F stage Ξ) (hp : p = index) :
        (congrArg (parameterSort F stage Ξ) hp ▸ truncateCode F stage (b p.1) p.2 :
          M.Carrier (parameterSort F stage Ξ index)) = truncateCode F stage (b j) i := by
      subst p
      rfl
    exact hentry (e.symm (e index)) (e.symm_apply_apply index)

variable {n : ℕ} {Γ : Context L n} (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ))

private abbrev pairContext (stage : ℕ) :=
  Context.prepend (Context.sorts Γ) (realParameterContext F stage θ.domain)

private def objectTermCode (stage : ℕ) : {s : (signature F).SortType} →
    Context.Variable (Sum.inl ∘ Γ) s → TermCode F stage (pairContext F θ stage) s
  | _, .ofIndex j => fun _ =>
    .variable ((Context.Variable.ofIndex (Γ := Γ) j).inSortsPrepend)

private def sectionSubstitution (stage : ℕ) :
    CodeSubstitution F stage θ.formula.formulaDomain (pairContext F θ stage)
  | _, .ofIndex j => match θ.formula.source j with
    | .variable v => objectTermCode F θ stage v
    | .parameter v => fun i =>
      .variable ((parameterVariable F stage v i).prependSuffix (Context.sorts Γ))

private def sectionSourceCode {s : (signature F).SortType}
    (a : M.Assignment Γ) (b : ∀ j, ValueCode F M (θ.domain j)) :
    TupleVariableSource (Sum.inl ∘ Γ) (Context.Variable θ.domain) s → ValueCode F M s
  | .variable v => Context.Variable.lookup (L := signature F) (Γ := Sum.inl ∘ Γ)
      (fun j => (a j : ValueCode F M (Sum.inl (Γ j)))) v
  | .parameter v => v.lookup b

private theorem matches_objectTermCode (stage : ℕ) (a : M.Assignment Γ)
    (b : ∀ j, ValueCode F M (θ.domain j)) :
    ∀ {s : (signature F).SortType} (v : Context.Variable (Sum.inl ∘ Γ) s)
      (i : Fin (codeArity F stage s)),
      (objectTermCode F θ stage v i).realize M
        (Context.prependSortsAssignment M Γ a (realParameterContext F stage θ.domain)
          (realParameterAssignment F stage b)) =
      truncateCode F stage (Context.Variable.lookup (L := signature F) (Γ := Sum.inl ∘ Γ)
        (fun j => (a j : ValueCode F M (Sum.inl (Γ j)))) v) i
  | _, .ofIndex k, _ =>
    (Term.realize_variable _ M _).trans
      (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M Γ a
        (realParameterContext F stage θ.domain) (realParameterAssignment F stage b) (.ofIndex k))

private theorem matches_sectionSubstitution (stage : ℕ) (a : M.Assignment Γ)
    (b : ∀ j, ValueCode F M (θ.domain j)) :
    Matches F stage (sectionSubstitution F θ stage)
      (Context.prependSortsAssignment M Γ a (realParameterContext F stage θ.domain)
        (realParameterAssignment F stage b))
      (fun j => sectionSourceCode F θ a b (θ.formula.source j)) := by
  intro j
  funext i
  cases hj : θ.formula.source j with
  | «variable» v =>
    simpa only [sectionSubstitution, hj, sectionSourceCode] using
      matches_objectTermCode F θ stage a b v i
  | parameter v =>
    simp only [sectionSubstitution, hj, sectionSourceCode, Term.realize_variable,
      Context.Variable.lookup_prependSuffix_prependSortsAssignment, lookup_parameterVariable]

private theorem realizeValueCode_lookup (δ : Distances F M) (h : Approximates F δ)
    {m : ℕ} {Ξ : Context (signature F) m} {s : (signature F).SortType}
    (v : Context.Variable Ξ s) (b : ∀ j, ValueCode F M (Ξ j)) :
    realizeValueCode F δ h (v.lookup b) = v.lookup (realizeCodes F δ h b) := by
  cases v
  rfl

private theorem realizeValueCode_realLookup (δ : Distances F M) (h : Approximates F δ)
    (a : M.Assignment Γ) :
    ∀ {s : (signature F).SortType} (v : Context.Variable (Sum.inl ∘ Γ) s),
      realizeValueCode F δ h (Context.Variable.lookup (L := signature F) (Γ := Sum.inl ∘ Γ)
        (fun j => (a j : ValueCode F M (Sum.inl (Γ j)))) v) =
      v.lookup (realAssignment F δ h a)
  | _, .ofIndex _ => rfl

private theorem realizeCodes_sectionSourceCode (δ : Distances F M) (h : Approximates F δ)
    (a : M.Assignment Γ) (b : ∀ j, ValueCode F M (θ.domain j)) :
    realizeCodes F δ h (fun j => sectionSourceCode F θ a b (θ.formula.source j)) =
      θ.formula.assignment (expand F δ h)
        (fun _ v => v.lookup (realizeCodes F δ h b)) (realAssignment F δ h a) := by
  funext j
  change realizeValueCode F δ h (sectionSourceCode F θ a b (θ.formula.source j)) = _
  cases hj : θ.formula.source j with
  | «variable» v =>
    simpa only [sectionSourceCode, ParameterizedFormula.assignment, hj, TupleVariableSource.value] using
      realizeValueCode_realLookup F δ h a v
  | parameter v =>
    simpa only [sectionSourceCode, ParameterizedFormula.assignment, hj, TupleVariableSource.value] using
      realizeValueCode_lookup F δ h v b

/-- A real schema in the ORIGINAL object context, independent of the
values or chosen full codes of the mixed parameter tuple. -/
def realSectionTranslation (stage : ℕ) : FormulaSchema Γ where
  arity := parameterArity F stage θ.domain
  domain := realParameterContext F stage θ.domain
  formula :=
    { formulaArity := parameterArity F stage θ.domain + (Context.sorts Γ).length
      formulaDomain := pairContext F θ stage
      source := objectSources (fun j => Context.Variable.ofIndex
        (Γ := realParameterContext F stage θ.domain) j) Γ (fun j => .ofIndex j)
      formula := translateFormula F stage (sectionSubstitution F θ stage) θ.formula.formula }

private theorem value_realSectionTranslation (stage : ℕ) (a : M.Assignment Γ)
    (b : M.Assignment (realParameterContext F stage θ.domain)) :
    (realSectionTranslation F θ stage).formula.value M (fun _ v => v.lookup b) a =
      (translateFormula F stage (sectionSubstitution F θ stage) θ.formula.formula).realize M
        (Context.prependSortsAssignment M Γ a (realParameterContext F stage θ.domain) b) := by
  unfold ParameterizedFormula.value
  apply congrArg ((translateFormula F stage (sectionSubstitution F θ stage) θ.formula.formula).realize M)
  calc
    _ = fun j => (objectSources b Γ (fun j => .ofIndex j) j).value M (fun _ p => p) a := by
      funext j
      let name (s : L.SortType) (v : Context.Variable (realParameterContext F stage θ.domain) s) := v.lookup b
      let source := objectSources (fun i => Context.Variable.ofIndex
        (Γ := realParameterContext F stage θ.domain) i) Γ (fun i => .ofIndex i) j
      have hs := reindex_objectSources (M := M)
        (fun i => Context.Variable.ofIndex (Γ := realParameterContext F stage θ.domain) i)
        name Γ (fun i => .ofIndex i) j
      exact (TupleVariableSource.value_reindexParameters source name M (fun _ p => p) a).symm.trans
        (congrArg (fun u => u.value M (fun _ p => p) a) hs)
    _ = _ := realize_objectSources (ElementaryEmbedding.id M) a b Γ (fun j => .ofIndex j)

/-- Above a single stage, the SAME real schema approximates the mixed
formula uniformly for ALL original real objects and ALL parameter codes. -/
theorem eventually_dist_realSectionTranslation_lt
    (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ stage in atTop, ∀ (a : M.Assignment Γ) (b : ∀ j, ValueCode F M (θ.domain j)),
      dist ((realSectionTranslation F θ stage).formula.value M
        (fun _ v => v.lookup (realParameterAssignment F stage b)) a)
        (θ.formula.value (expand F δ h)
          (fun _ v => v.lookup (realizeCodes F δ h b)) (realAssignment F δ h a)) < ε := by
  filter_upwards [eventually_dist_translateFormula_lt F δ h hδ θ.formula.formula hε]
    with stage hs a b
  rw [value_realSectionTranslation]
  have hv := hs (sectionSubstitution F θ stage)
    (Context.prependSortsAssignment M Γ a (realParameterContext F stage θ.domain)
      (realParameterAssignment F stage b))
    (fun j => sectionSourceCode F θ a b (θ.formula.source j))
    (matches_sectionSubstitution F θ stage a b)
  rw [realizeCodes_sectionSourceCode] at hv
  exact hv

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
