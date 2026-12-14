import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTranslation
import ConditionalKernelsNondividing.StableTypeUniqueness

/-! Bounds on finite order patterns pass to simultaneous countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace Filter
open DefinableMetricQuotient (objectSources reindex_objectSources realize_objectSources)

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
  {n : ℕ} {Γ : Context (signature F) n}

private abbrev BlockIndex (k : ℕ) (Γ : Context (signature F) n) :=
  Σ j : Fin n, Fin (codeArity F k (Γ j))

private abbrev blockArity (k : ℕ) (Γ : Context (signature F) n) := Fintype.card (BlockIndex F k Γ)

private def blockSort (k : ℕ) (Γ : Context (signature F) n) (i : BlockIndex F k Γ) : L.SortType :=
  codeContext F k (Γ i.1) i.2

private def blockContext (k : ℕ) (Γ : Context (signature F) n) : Context L (blockArity F k Γ) :=
  fun i => blockSort F k Γ ((Fintype.equivFin (BlockIndex F k Γ)).symm i)

private def blockAssignment (k : ℕ) (c : ∀ j, ValueCode F M (Γ j)) : M.Assignment (blockContext F k Γ) :=
  fun i =>
    let index := (Fintype.equivFin (BlockIndex F k Γ)).symm i
    truncateCode F k (c index.1) index.2

private def blockVariable (k : ℕ) :
    {s : (signature F).SortType} → Context.Variable Γ s → (i : Fin (codeArity F k s)) →
      Context.Variable (blockContext F k Γ) (codeContext F k s i)
  | _, .ofIndex j, i =>
    let e := Fintype.equivFin (BlockIndex F k Γ)
    let index : BlockIndex F k Γ := ⟨j, i⟩
    have hsort : blockContext F k Γ (e index) = codeContext F k (Γ j) i :=
      congrArg (blockSort F k Γ) (e.symm_apply_apply index)
    hsort ▸ .ofIndex (e index)

private theorem lookup_blockVariable (k : ℕ) (c : ∀ j, ValueCode F M (Γ j))
    {s : (signature F).SortType} (v : Context.Variable Γ s) (i : Fin (codeArity F k s)) :
    (blockVariable F k v i).lookup (blockAssignment F k c) =
      truncateCode F k (v.lookup c) i := by
  cases v with
  | ofIndex j =>
    let e := Fintype.equivFin (BlockIndex F k Γ)
    let index : BlockIndex F k Γ := ⟨j, i⟩
    have hsort : blockContext F k Γ (e index) = codeContext F k (Γ j) i :=
      congrArg (blockSort F k Γ) (e.symm_apply_apply index)
    rw [show blockVariable F k (.ofIndex (Γ := Γ) j) i =
        hsort ▸ Context.Variable.ofIndex (Γ := blockContext F k Γ) (e index) from rfl,
      Context.Variable.lookup_castSort]
    have hentry (p : BlockIndex F k Γ) (hp : p = index) :
        (congrArg (blockSort F k Γ) hp ▸ truncateCode F k (c p.1) p.2 : M.Carrier (blockSort F k Γ index)) =
          truncateCode F k (c j) i := by
      subst p
      rfl
    exact hentry (e.symm (e index)) (e.symm_apply_apply index)

variable (θ : FormulaSchema Γ)

private abbrev pairContext (k : ℕ) :=
  Context.prepend (Context.sorts (blockContext F k Γ)) (blockContext F k θ.domain)

private def pairSubstitution (k : ℕ) : CodeSubstitution F k θ.formula.formulaDomain (pairContext F θ k)
  | _, .ofIndex j => fun i => .variable (match θ.formula.source j with
    | .variable v => (blockVariable F k v i).inSortsPrepend (suffix := blockContext F k θ.domain)
    | .parameter v => (blockVariable F k v i).prependSuffix (Context.sorts (blockContext F k Γ)))

private def sourceCode {s : (signature F).SortType}
    (a : ∀ j, ValueCode F M (Γ j)) (b : ∀ j, ValueCode F M (θ.domain j)) :
    TupleVariableSource Γ (Context.Variable θ.domain) s → ValueCode F M s
  | .variable v => v.lookup a
  | .parameter v => v.lookup b

private theorem matches_pairSubstitution (k : ℕ)
    (a : ∀ j, ValueCode F M (Γ j)) (b : ∀ j, ValueCode F M (θ.domain j)) :
    Matches F k (pairSubstitution F θ k)
      (Context.prependSortsAssignment M (blockContext F k Γ) (blockAssignment F k a)
        (blockContext F k θ.domain) (blockAssignment F k b))
      (fun j => sourceCode F θ a b (θ.formula.source j)) := by
  intro j
  funext i
  cases hj : θ.formula.source j with
  | «variable» v =>
    simp only [pairSubstitution, hj, sourceCode, Term.realize_variable,
      Context.Variable.lookup_inSortsPrepend_prependSortsAssignment, lookup_blockVariable]
  | parameter v =>
    simp only [pairSubstitution, hj, sourceCode, Term.realize_variable,
      Context.Variable.lookup_prependSuffix_prependSortsAssignment, lookup_blockVariable]

private theorem realizeValueCode_lookup {s : (signature F).SortType} (v : Context.Variable Γ s)
    (a : ∀ j, ValueCode F M (Γ j)) :
    realizeValueCode F δ h (v.lookup a) = v.lookup (realizeCodes F δ h a) := by
  cases v
  rfl

private theorem realizeCodes_sourceCode
    (a : ∀ j, ValueCode F M (Γ j)) (b : ∀ j, ValueCode F M (θ.domain j)) :
    realizeCodes F δ h (fun j => sourceCode F θ a b (θ.formula.source j)) =
      θ.formula.assignment (expand F δ h)
        (fun _ v => v.lookup (realizeCodes F δ h b)) (realizeCodes F δ h a) := by
  funext j
  change realizeValueCode F δ h (sourceCode F θ a b (θ.formula.source j)) =
    (θ.formula.source j).value (expand F δ h) (fun _ v => v.lookup (realizeCodes F δ h b))
      (realizeCodes F δ h a)
  cases hj : θ.formula.source j with
  | «variable» v => exact realizeValueCode_lookup F δ h v a
  | parameter v => exact realizeValueCode_lookup F δ h v b

/-- A single real formula schema at this stage works for every pair of expanded tuple codes.
The object block and the parameter block have separate real assignments. -/
private def translatedSchema (k : ℕ) : FormulaSchema (blockContext F k Γ) where
  arity := blockArity F k θ.domain
  domain := blockContext F k θ.domain
  formula :=
    { formulaArity := blockArity F k θ.domain + (Context.sorts (blockContext F k Γ)).length
      formulaDomain := pairContext F θ k
      source := objectSources (fun j => Context.Variable.ofIndex (Γ := blockContext F k θ.domain) j)
        (blockContext F k Γ) (fun j => .ofIndex j)
      formula := translateFormula F k (pairSubstitution F θ k) θ.formula.formula }

private theorem value_translatedSchema (k : ℕ)
    (a : M.Assignment (blockContext F k Γ)) (b : M.Assignment (blockContext F k θ.domain)) :
    (translatedSchema F θ k).formula.value M (fun _ v => v.lookup b) a =
      (translateFormula F k (pairSubstitution F θ k) θ.formula.formula).realize M
        (Context.prependSortsAssignment M (blockContext F k Γ) a (blockContext F k θ.domain) b) := by
  unfold ParameterizedFormula.value
  apply congrArg ((translateFormula F k (pairSubstitution F θ k) θ.formula.formula).realize M)
  calc
    _ = fun j => (objectSources b (blockContext F k Γ) (fun j => .ofIndex j) j).value M (fun _ p => p) a := by
      funext j
      change (objectSources (fun j => Context.Variable.ofIndex (Γ := blockContext F k θ.domain) j)
        (blockContext F k Γ) (fun i => .ofIndex i) j).value M (fun _ v => v.lookup b) a = _
      let name (s : L.SortType) (v : Context.Variable (blockContext F k θ.domain) s) := v.lookup b
      let source := objectSources (fun i => Context.Variable.ofIndex (Γ := blockContext F k θ.domain) i)
        (blockContext F k Γ) (fun i => .ofIndex i) j
      have hs := reindex_objectSources (M := M)
        (fun i => Context.Variable.ofIndex (Γ := blockContext F k θ.domain) i)
        name (blockContext F k Γ) (fun i => .ofIndex i) j
      exact (TupleVariableSource.value_reindexParameters source name M (fun _ p => p) a).symm.trans
        (congrArg (fun u => u.value M (fun _ p => p) a) hs)
    _ = _ := realize_objectSources (ElementaryEmbedding.id M) a b (blockContext F k Γ) (fun j => .ofIndex j)

private theorem exists_translatedSchema_close (hδ : IsPseudometric F δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ (a : ∀ j, ValueCode F M (Γ j)) (b : ∀ j, ValueCode F M (θ.domain j)),
      dist ((translatedSchema F θ k).formula.value M (fun _ v => v.lookup (blockAssignment F k b))
        (blockAssignment F k a))
        (θ.formula.value (expand F δ h) (fun _ v => v.lookup (realizeCodes F δ h b)) (realizeCodes F δ h a)) < ε := by
  obtain ⟨k, hk⟩ := (eventually_dist_translateFormula_lt F δ h hδ θ.formula.formula hε).exists
  refine ⟨k, fun a b => ?_⟩
  rw [value_translatedSchema]
  have hv := hk (pairSubstitution F θ k)
    (Context.prependSortsAssignment M (blockContext F k Γ) (blockAssignment F k a) (blockContext F k θ.domain)
      (blockAssignment F k b))
    (fun j => sourceCode F θ a b (θ.formula.source j)) (matches_pairSubstitution F θ k a b)
  rw [realizeCodes_sourceCode] at hv
  exact hv

private theorem continuous_lookup {K : Signature} (P : Prestructure K)
    {k : ℕ} {Ξ : Context K k} {s : K.SortType} (v : Context.Variable Ξ s) :
    Continuous (fun a : P.Assignment Ξ => v.lookup a) := by
  cases v with
  | ofIndex j => exact continuous_apply j

private theorem continuous_formulaSchema_value :
    Continuous (fun p : (expand F δ h).Assignment Γ × (expand F δ h).Assignment θ.domain =>
      θ.formula.value (expand F δ h) (fun _ v => v.lookup p.2) p.1) := by
  unfold ParameterizedFormula.value
  apply (θ.formula.formula.realize_uniformContinuous (expand F δ h)).continuous.comp
  apply continuous_pi
  intro j
  cases hj : θ.formula.source j with
  | «variable» v =>
    simpa only [ParameterizedFormula.assignment, hj, TupleVariableSource.value] using
      (continuous_lookup (expand F δ h) v).comp continuous_fst
  | parameter v =>
    simpa only [ParameterizedFormula.assignment, hj, TupleVariableSource.value] using
      (continuous_lookup (expand F δ h) v).comp continuous_snd

private theorem exists_approximate_schema_values {k : ℕ}
    (a : Fin k → (expand F δ h).Assignment Γ) (b : Fin k → (expand F δ h).Assignment θ.domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ca : (i : Fin k) → (j : Fin n) → ValueCode F M (Γ j))
      (cb : (i : Fin k) → (j : Fin θ.arity) → ValueCode F M (θ.domain j)), ∀ i j,
      dist (θ.formula.value (expand F δ h) (fun _ v => v.lookup (realizeCodes F δ h (cb j)))
        (realizeCodes F δ h (ca i)))
        (θ.formula.value (expand F δ h) (fun _ v => v.lookup (b j)) (a i)) < ε := by
  let P := expand F δ h
  let ArraySpace := (Fin k → P.Assignment Γ) × (Fin k → P.Assignment θ.domain)
  let value (a : P.Assignment Γ) (b : P.Assignment θ.domain) :=
    θ.formula.value P (fun _ v => v.lookup b) a
  let neighbor (ij : Fin k × Fin k) : Set ArraySpace :=
    {p | dist (value (p.1 ij.1) (p.2 ij.2)) (value (a ij.1) (b ij.2)) < ε}
  have hopen (ij : Fin k × Fin k) : IsOpen (neighbor ij) := by
    have hpair : Continuous (fun p : ArraySpace => (p.1 ij.1, p.2 ij.2)) :=
      ((continuous_apply ij.1).comp continuous_fst).prodMk ((continuous_apply ij.2).comp continuous_snd)
    have hvalue : Continuous (fun p : ArraySpace => value (p.1 ij.1) (p.2 ij.2)) :=
      (continuous_formulaSchema_value F δ h θ).comp hpair
    exact isOpen_lt (hvalue.dist continuous_const) continuous_const
  have hmem : (a, b) ∈ ⋂ ij, neighbor ij := by
    apply Set.mem_iInter.mpr
    intro ij
    change dist (value (a ij.1) (b ij.2)) (value (a ij.1) (b ij.2)) < ε
    rwa [dist_self]
  have hdense := DenseRange.piMap (ι := Fin k) (fun _ => denseRange_realizeCodes (Ξ := Γ) F δ h)
  have hdense' := DenseRange.piMap (ι := Fin k) (fun _ => denseRange_realizeCodes (Ξ := θ.domain) F δ h)
  obtain ⟨p, hp⟩ := (hdense.prodMap hdense').exists_mem_open (isOpen_iInter_of_finite hopen) ⟨(a, b), hmem⟩
  exact ⟨p.1, p.2, fun i j => Set.mem_iInter.mp hp (i, j)⟩

/-- A family of countable definable quotient sorts preserves stability of the real formulas. -/
theorem hasStableFormulas_expand (hδ : IsPseudometric F δ) (hstable : HasStableFormulas M) :
    HasStableFormulas (expand F δ h) := by
  intro n Γ θ l r hlr
  let ε := (r - l) / 5
  have hε : 0 < ε := div_pos (sub_pos.mpr hlr) (by norm_num)
  obtain ⟨k, hk⟩ := exists_translatedSchema_close F δ h θ hδ hε
  let ψ := translatedSchema F θ k
  obtain ⟨bound, hbound⟩ := hstable _ (blockContext F k Γ) ψ (l + 2 * ε) (r - 2 * ε) (by dsimp [ε]; linarith)
  refine ⟨bound, ?_⟩
  rintro ⟨a, b, hlow, hhigh⟩
  obtain ⟨ca, cb, hcodes⟩ := exists_approximate_schema_values F δ h θ a b hε
  let realValue (i j : Fin bound) :=
    ψ.formula.value M (fun _ v => v.lookup (blockAssignment F k (cb j))) (blockAssignment F k (ca i))
  let expandedValue (i j : Fin bound) :=
    θ.formula.value (expand F δ h) (fun _ v => v.lookup (b j)) (a i)
  have hdist (i j : Fin bound) : |(realValue i j : ℝ) - (expandedValue i j : ℝ)| < 2 * ε := by
    change dist (realValue i j) (expandedValue i j) < 2 * ε
    exact (dist_triangle _ _ _).trans_lt (by linarith [hk (ca i) (cb j), hcodes i j])
  apply hbound
  refine ⟨fun i => blockAssignment F k (ca i), fun j => blockAssignment F k (cb j), ?_, ?_⟩
  · intro i j hij
    have hlo : (expandedValue i j : ℝ) ≤ l := hlow i j hij
    change (realValue i j : ℝ) ≤ l + 2 * ε
    linarith only [(abs_lt.mp (hdist i j)).2, hlo]
  · intro i j hji
    have hhi : r ≤ (expandedValue i j : ℝ) := hhigh i j hji
    change r - 2 * ε ≤ (realValue i j : ℝ)
    linarith only [(abs_lt.mp (hdist i j)).1, hhi]

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
