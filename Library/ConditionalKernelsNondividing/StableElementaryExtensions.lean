import ConditionalKernelsNondividing.StableTypeUniqueness

/-! Stability is preserved and reflected by elementary embeddings. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- An elementary submodel simultaneously approximates any finite list of parameter-free
formula values on a tuple in the extension. -/
theorem exists_tuple_approximate_formulas_of_elementaryEmbedding (e : ElementaryEmbedding M N)
    {I : Type*} [Finite I] (φ : I → Formula L Γ) (b : N.Assignment Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : M.Assignment Γ, ∀ i, dist ((φ i).realize M a) ((φ i).realize N b) < ε := by
  let noNames : ∀ s, Empty → M.Carrier s := fun _ => Empty.elim
  let f (i : I) : ParameterizedFormula L (fun _ => Empty) Γ :=
    ⟨n, Γ, (fun j => .variable (.ofIndex j)), φ i⟩
  let t := typeOfElementaryExtension (parameter := noNames) e b
  let V (i : I) : Set (CompleteTypeSpace M noNames Γ) :=
    {q | dist (q.1 (f i)) (t.1 (f i)) < ε}
  have hopen (i : I) : IsOpen (V i) :=
    isOpen_lt ((continuous_evaluation (M := M) (parameter := noNames) (f i)).dist continuous_const) continuous_const
  have hmem : t ∈ ⋂ i, V i := Set.mem_iInter.mpr fun i => by
    change dist (t.1 (f i)) (t.1 (f i)) < ε
    rwa [dist_self]
  obtain ⟨a, ha⟩ := (denseRange_realizedType M noNames).exists_mem_open
    (isOpen_iInter_of_finite hopen) ⟨t, hmem⟩
  exact ⟨a, fun i => Set.mem_iInter.mp ha i⟩

private abbrev arrayArity (k : ℕ) (_Γ : Context L n) := Fintype.card (Fin k × Fin n)

private def arraySort (Γ : Context L n) {k : ℕ} (ij : Fin k × Fin n) : L.SortType := Γ ij.2

private def arrayContext (k : ℕ) (Γ : Context L n) : Context L (arrayArity k Γ) :=
  fun i => arraySort Γ ((Fintype.equivFin (Fin k × Fin n)).symm i)

private def arrayAssignment {k : ℕ} (a : Fin k → M.Assignment Γ) : M.Assignment (arrayContext k Γ) :=
  fun i => let ij := (Fintype.equivFin (Fin k × Fin n)).symm i
    a ij.1 ij.2

private def arrayRenaming {k : ℕ} (i : Fin k) : Context.Renaming Γ (arrayContext k Γ)
  | _, .ofIndex j =>
    let e := Fintype.equivFin (Fin k × Fin n)
    have hsort : arrayContext k Γ (e (i, j)) = Γ j := congrArg (arraySort Γ) (e.symm_apply_apply (i, j))
    hsort ▸ .ofIndex (e (i, j))

private theorem lookup_arrayRenaming {k : ℕ} (a : Fin k → M.Assignment Γ) (i : Fin k)
    {s : L.SortType} (v : Context.Variable Γ s) :
    (arrayRenaming i v).lookup (arrayAssignment a) = v.lookup (a i) := by
  cases v with
  | ofIndex j =>
    let e := Fintype.equivFin (Fin k × Fin n)
    have hsort : arrayContext k Γ (e (i, j)) = Γ j := congrArg (arraySort Γ) (e.symm_apply_apply (i, j))
    rw [show arrayRenaming i (.ofIndex (Γ := Γ) j) =
      hsort ▸ Context.Variable.ofIndex (Γ := arrayContext k Γ) (e (i, j)) from rfl,
      Context.Variable.lookup_castSort]
    have hentry (ij : Fin k × Fin n) (h : ij = (i, j)) :
        (congrArg (arraySort Γ) h ▸ a ij.1 ij.2 : M.Carrier (arraySort Γ (i, j))) = a i j := by
      subst ij
      rfl
    exact hentry (e.symm (e (i, j))) (e.symm_apply_apply (i, j))

variable (θ : FormulaSchema Γ)

private abbrev matrixContext (k : ℕ) :=
  Context.prepend (Context.sorts (arrayContext k Γ)) (arrayContext k θ.domain)

private def matrixSubstitution {k : ℕ} (i j : Fin k) :
    {s : L.SortType} → Context.Variable θ.formula.formulaDomain s → Term L (matrixContext θ k) s
  | _, .ofIndex h => .variable (match θ.formula.source h with
    | .variable v => (arrayRenaming i v).inSortsPrepend (suffix := arrayContext k θ.domain)
    | .parameter v => (arrayRenaming j v).prependSuffix (Context.sorts (arrayContext k Γ)))

private def matrixFormula {k : ℕ} (i j : Fin k) : Formula L (matrixContext θ k) :=
  θ.formula.formula.substitute (matrixSubstitution θ i j)

private def matrixRow {k : ℕ} (a : M.Assignment (matrixContext θ k)) (i : Fin k) : M.Assignment Γ :=
  fun j => ((arrayRenaming i (Context.Variable.ofIndex (Γ := Γ) j)).inSortsPrepend
    (suffix := arrayContext k θ.domain)).lookup a

private def matrixColumn {k : ℕ} (a : M.Assignment (matrixContext θ k)) (i : Fin k) : M.Assignment θ.domain :=
  fun j => ((arrayRenaming i (Context.Variable.ofIndex (Γ := θ.domain) j)).prependSuffix
    (Context.sorts (arrayContext k Γ))).lookup a

private theorem lookup_matrixRow {k : ℕ} (a : M.Assignment (matrixContext θ k)) (i : Fin k)
    {s : L.SortType} (v : Context.Variable Γ s) :
    (arrayRenaming i v).inSortsPrepend.lookup a = v.lookup (matrixRow θ a i) := by
  cases v
  rfl

private theorem lookup_matrixColumn {k : ℕ} (a : M.Assignment (matrixContext θ k)) (i : Fin k)
    {s : L.SortType} (v : Context.Variable θ.domain s) :
    ((arrayRenaming i v).prependSuffix (Context.sorts (arrayContext k Γ))).lookup a =
      v.lookup (matrixColumn θ a i) := by
  cases v
  rfl

private theorem realize_matrixFormula {k : ℕ} (a : M.Assignment (matrixContext θ k)) (i j : Fin k) :
    (matrixFormula θ i j).realize M a =
      θ.formula.value M (fun _ v => v.lookup (matrixColumn θ a j)) (matrixRow θ a i) := by
  rw [matrixFormula, Formula.realize_substitute]
  apply congrArg (θ.formula.formula.realize M)
  funext h
  change _ = (θ.formula.source h).value M (fun _ v => v.lookup (matrixColumn θ a j)) (matrixRow θ a i)
  cases hh : θ.formula.source h with
  | «variable» v =>
    simpa only [matrixSubstitution, hh, Term.realize_variable, TupleVariableSource.value]
      using lookup_matrixRow θ a i v
  | parameter v =>
    simpa only [matrixSubstitution, hh, Term.realize_variable, TupleVariableSource.value]
      using lookup_matrixColumn θ a j v

private theorem realize_matrixFormula_arrays {k : ℕ} (a : Fin k → M.Assignment Γ)
    (b : Fin k → M.Assignment θ.domain) (i j : Fin k) :
    (matrixFormula θ i j).realize M
      (Context.prependSortsAssignment M (arrayContext k Γ) (arrayAssignment a)
        (arrayContext k θ.domain) (arrayAssignment b)) =
      θ.formula.value M (fun _ v => v.lookup (b j)) (a i) := by
  rw [realize_matrixFormula]
  have hrow : matrixRow θ (Context.prependSortsAssignment M (arrayContext k Γ) (arrayAssignment a)
      (arrayContext k θ.domain) (arrayAssignment b)) i = a i := by
    funext h
    exact (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment _ _ _ _ _ _).trans
      (lookup_arrayRenaming a i (.ofIndex h))
  have hcol : matrixColumn θ (Context.prependSortsAssignment M (arrayContext k Γ) (arrayAssignment a)
      (arrayContext k θ.domain) (arrayAssignment b)) j = b j := by
    funext h
    exact (Context.Variable.lookup_prependSuffix_prependSortsAssignment _ _ _ _ _ _).trans
      (lookup_arrayRenaming b j (.ofIndex h))
  rw [hrow, hcol]

/-- Stability of formulas passes from an elementary submodel to its elementary extension. -/
theorem HasStableFormulas.elementaryExtension (hstable : HasStableFormulas M) (e : ElementaryEmbedding M N) :
    HasStableFormulas N := by
  intro n Γ θ l r hlr
  let ε := (r - l) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hlr) (by norm_num)
  obtain ⟨k, hk⟩ := hstable n Γ θ (l + ε) (r - ε) (by dsimp [ε]; linarith)
  refine ⟨k, ?_⟩
  rintro ⟨a, b, hl, hr⟩
  let tuple := Context.prependSortsAssignment N (arrayContext k Γ) (arrayAssignment a)
    (arrayContext k θ.domain) (arrayAssignment b)
  obtain ⟨c, hc⟩ := exists_tuple_approximate_formulas_of_elementaryEmbedding e
    (fun ij : Fin k × Fin k => matrixFormula θ ij.1 ij.2) tuple hε
  apply hk
  refine ⟨matrixRow θ c, matrixColumn θ c, ?_, ?_⟩
  · intro i j hij
    have h := hc (i, j)
    rw [realize_matrixFormula, realize_matrixFormula_arrays] at h
    have hlow := hl i j hij
    change (θ.formula.value N (fun _ v => v.lookup (b j)) (a i) : ℝ) ≤ l at hlow
    change |(θ.formula.value M (fun _ v => v.lookup (matrixColumn θ c j)) (matrixRow θ c i) : ℝ) -
      (θ.formula.value N (fun _ v => v.lookup (b j)) (a i) : ℝ)| < ε at h
    change (θ.formula.value M (fun _ v => v.lookup (matrixColumn θ c j)) (matrixRow θ c i) : ℝ) ≤ l + ε
    linarith only [(abs_lt.mp h).2, hlow]
  · intro i j hji
    have h := hc (i, j)
    rw [realize_matrixFormula, realize_matrixFormula_arrays] at h
    have hhigh := hr i j hji
    change r ≤ (θ.formula.value N (fun _ v => v.lookup (b j)) (a i) : ℝ) at hhigh
    change |(θ.formula.value M (fun _ v => v.lookup (matrixColumn θ c j)) (matrixRow θ c i) : ℝ) -
      (θ.formula.value N (fun _ v => v.lookup (b j)) (a i) : ℝ)| < ε at h
    change r - ε ≤ (θ.formula.value M (fun _ v => v.lookup (matrixColumn θ c j)) (matrixRow θ c i) : ℝ)
    linarith only [(abs_lt.mp h).1, hhigh]

private theorem lookup_mapAssignment (e : ElementaryEmbedding M N) {m : ℕ} {Δ : Context L m}
    (b : M.Assignment Δ) {s : L.SortType} (v : Context.Variable Δ s) :
    v.lookup (e.toEmbedding.mapAssignment b) = e s (v.lookup b) := by
  cases v
  rfl

/-- A schema has the same value on a pair of tuples and on their elementary images. -/
theorem FormulaSchema.value_map_elementaryEmbedding (e : ElementaryEmbedding M N)
    (a : M.Assignment Γ) (b : M.Assignment θ.domain) :
    θ.formula.value N (fun _ v => v.lookup (e.toEmbedding.mapAssignment b)) (e.toEmbedding.mapAssignment a) =
      θ.formula.value M (fun _ v => v.lookup b) a := by
  have hv := congrArg (fun p => p.1 (θ.formula.reindexParameters (fun _ v => v.lookup b)))
    (typeOfElementaryExtension_mapAssignment (parameter := fun _ p => p) e a)
  simpa only [typeOfElementaryExtension_apply, realizedType_apply, ParameterizedFormula.value_reindexParameters,
    lookup_mapAssignment] using hv

/-- An elementary submodel of a stable model has stable formulas. -/
theorem HasStableFormulas.elementarySubmodel (hstable : HasStableFormulas N) (e : ElementaryEmbedding M N) :
    HasStableFormulas M := by
  intro n Γ θ l r hlr
  obtain ⟨k, hk⟩ := hstable n Γ θ l r hlr
  refine ⟨k, ?_⟩
  rintro ⟨a, b, hl, hr⟩
  apply hk
  refine ⟨fun i => e.toEmbedding.mapAssignment (a i), fun j => e.toEmbedding.mapAssignment (b j), ?_, ?_⟩
  · intro i j hij
    simpa only [θ.value_map_elementaryEmbedding e] using hl i j hij
  · intro i j hji
    simpa only [θ.value_map_elementaryEmbedding e] using hr i j hji

/-- Stability is unchanged on either side of an elementary embedding. -/
theorem hasStableFormulas_iff_of_elementaryEmbedding (e : ElementaryEmbedding M N) :
    HasStableFormulas M ↔ HasStableFormulas N :=
  ⟨fun h => h.elementaryExtension e, fun h => h.elementarySubmodel e⟩

end

end ContinuousLogic.CompleteTypeSpace
