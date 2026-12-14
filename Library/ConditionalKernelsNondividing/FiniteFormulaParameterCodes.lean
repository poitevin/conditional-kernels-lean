import ConditionalKernelsNondividing.FixedFormulaParameterExpansion

/-! Finite real tuple codes for a fixed formula parameter sort. -/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w x y z b

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}

namespace ParameterizedFormula

variable (φ : ParameterizedFormula L Names Γ)

/-- The distinct sorted parameter names occurring in one formula. -/
def finiteCodeNames : Finset (Σ s, Names s) := by
  classical
  exact Finset.univ.biUnion fun i : Fin φ.formulaArity =>
    match φ.source i with
    | .variable _ => ∅
    | .parameter p => {⟨φ.formulaDomain i, p⟩}

theorem mem_finiteCodeNames_of_source_parameter (i : Fin φ.formulaArity)
    (p : Names (φ.formulaDomain i)) (h : φ.source i = .parameter p) :
    (⟨φ.formulaDomain i, p⟩ : Σ s, Names s) ∈ φ.finiteCodeNames := by
  classical
  rw [finiteCodeNames, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ i, ?_⟩
  rw [h]
  exact Finset.mem_singleton_self _

/-- The real context with one coordinate per distinct parameter name. -/
def finiteCodeDomain : Context L (Fintype.card (↥φ.finiteCodeNames)) :=
  fun i => ((Fintype.equivFin (↥φ.finiteCodeNames)).symm i).1.1

variable (M : Prestructure.{u, v, w, x} L)

private def finiteCodeAssignmentEquiv :
    (∀ i : ↥φ.finiteCodeNames, M.Carrier i.1.1) ≃ M.Assignment φ.finiteCodeDomain :=
  Equiv.piCongrLeft' (fun i : ↥φ.finiteCodeNames => M.Carrier i.1.1) (Fintype.equivFin _)

/-- Restrict a full real code to the finite tuple of names actually used. -/
def restrictFormulaCode (c : ∀ s, Names s → M.Carrier s) : M.Assignment φ.finiteCodeDomain :=
  φ.finiteCodeAssignmentEquiv M (fun i => c i.1.1 i.1.2)

/-- Extend a finite code by supplying arbitrary values on unused names. -/
def extendFormulaCode (a : M.Assignment φ.finiteCodeDomain) : ∀ s, Names s → M.Carrier s := by
  classical
  exact fun s p =>
    if h : (⟨s, p⟩ : Σ s, Names s) ∈ φ.finiteCodeNames then
      (φ.finiteCodeAssignmentEquiv M).symm a ⟨⟨s, p⟩, h⟩
    else Classical.choice (M.carrierNonempty s)

@[simp]
theorem restrictFormulaCode_extendFormulaCode (a : M.Assignment φ.finiteCodeDomain) :
    φ.restrictFormulaCode M (φ.extendFormulaCode M a) = a := by
  classical
  calc
    _ = φ.finiteCodeAssignmentEquiv M ((φ.finiteCodeAssignmentEquiv M).symm a) := by
      apply congrArg (φ.finiteCodeAssignmentEquiv M)
      funext i
      exact dif_pos i.2
    _ = _ := (φ.finiteCodeAssignmentEquiv M).apply_symm_apply _

theorem extendFormulaCode_restrictFormulaCode_of_mem (c : ∀ s, Names s → M.Carrier s)
    (s : L.SortType) (p : Names s) (h : (⟨s, p⟩ : Σ s, Names s) ∈ φ.finiteCodeNames) :
    φ.extendFormulaCode M (φ.restrictFormulaCode M c) s p = c s p := by
  classical
  simp only [extendFormulaCode, dif_pos h, restrictFormulaCode, Equiv.symm_apply_apply]

/-- A formula value only depends on the interpretations of its used names. -/
theorem value_eq_of_agree_on_finiteCodeNames (c d : ∀ s, Names s → M.Carrier s)
    (h : ∀ s p, (⟨s, p⟩ : Σ t, Names t) ∈ φ.finiteCodeNames → c s p = d s p)
    (a : M.Assignment Γ) : φ.value M c a = φ.value M d a := by
  unfold value
  apply congrArg (φ.formula.realize M)
  funext i
  change (φ.source i).value M c a = (φ.source i).value M d a
  cases hi : φ.source i with
  | «variable» v => rfl
  | parameter p => exact h _ _ (φ.mem_finiteCodeNames_of_source_parameter i p hi)

private theorem transport_projection {A B : Type*} (f : A → B) (P : B → Type x)
    {i j : A} (h : i = j) (a : P (f i)) :
    (congrArg f h ▸ a : P (f j)) = h.ndrec (motive := fun k => P (f k)) a := by
  cases h
  rfl

/-- The real variable assigned to a used parameter name. -/
def finiteCodeVariable (s : L.SortType) (p : Names s)
    (h : (⟨s, p⟩ : Σ t, Names t) ∈ φ.finiteCodeNames) :
    Context.Variable φ.finiteCodeDomain s :=
  let r : ↥φ.finiteCodeNames := ⟨⟨s, p⟩, h⟩
  let e := Fintype.equivFin (↥φ.finiteCodeNames)
  have hsort : φ.finiteCodeDomain (e r) = s :=
    congrArg (fun i : ↥φ.finiteCodeNames => i.1.1) (e.symm_apply_apply r)
  hsort ▸ Context.Variable.ofIndex (e r)

theorem lookup_finiteCodeVariable (c : M.Assignment φ.finiteCodeDomain)
    (s : L.SortType) (p : Names s) (h : (⟨s, p⟩ : Σ t, Names t) ∈ φ.finiteCodeNames) :
    (φ.finiteCodeVariable s p h).lookup c = φ.extendFormulaCode M c s p := by
  classical
  let r : ↥φ.finiteCodeNames := ⟨⟨s, p⟩, h⟩
  let e := Fintype.equivFin (↥φ.finiteCodeNames)
  have hsort : φ.finiteCodeDomain (e r) = s :=
    congrArg (fun i : ↥φ.finiteCodeNames => i.1.1) (e.symm_apply_apply r)
  rw [show φ.finiteCodeVariable s p h = hsort ▸ Context.Variable.ofIndex (e r) from rfl]
  rw [Context.Variable.lookup_castSort]
  rw [extendFormulaCode, dif_pos h]
  exact transport_projection (fun i : ↥φ.finiteCodeNames => i.1.1) M.Carrier
    (e.symm_apply_apply r) (c (e r))

private def finiteCodeSchemaSource (i : Fin φ.formulaArity) :
    (source : TupleVariableSource Γ Names (φ.formulaDomain i)) → φ.source i = source →
      TupleVariableSource Γ (Context.Variable φ.finiteCodeDomain) (φ.formulaDomain i)
  | .variable v, _ => .variable v
  | .parameter p, h => .parameter
      (φ.finiteCodeVariable _ p (φ.mem_finiteCodeNames_of_source_parameter i p h))

private theorem value_finiteCodeSchemaSource (i : Fin φ.formulaArity)
    (source : TupleVariableSource Γ Names (φ.formulaDomain i)) (h : φ.source i = source)
    (c : M.Assignment φ.finiteCodeDomain) (a : M.Assignment Γ) :
    (φ.finiteCodeSchemaSource i source h).value M (fun _ v => v.lookup c) a =
      source.value M (φ.extendFormulaCode M c) a := by
  cases source with
  | «variable» v => rfl
  | parameter p =>
    exact φ.lookup_finiteCodeVariable M c (φ.formulaDomain i) p
      (φ.mem_finiteCodeNames_of_source_parameter i p h)

/-- The same formula schema with every used name replaced by its variable
in the finite real code context. -/
def finiteCodeSchema : ParameterizedFormula L (Context.Variable φ.finiteCodeDomain) Γ where
  formulaArity := φ.formulaArity
  formulaDomain := φ.formulaDomain
  formula := φ.formula
  source i := φ.finiteCodeSchemaSource i (φ.source i) rfl

private theorem reindex_finiteCodeSchemaSource (i : Fin φ.formulaArity)
    (source : TupleVariableSource Γ Names (φ.formulaDomain i)) (h : φ.source i = source)
    (c : ∀ s, Names s → M.Carrier s) :
    (φ.finiteCodeSchemaSource i source h).reindexParameters
        (fun _ v => v.lookup (φ.restrictFormulaCode M c)) =
      source.reindexParameters c := by
  cases source with
  | «variable» _ => rfl
  | parameter p =>
    change TupleVariableSource.parameter ((φ.finiteCodeVariable _ p
      (φ.mem_finiteCodeNames_of_source_parameter i p h)).lookup (φ.restrictFormulaCode M c)) =
        TupleVariableSource.parameter (c _ p)
    rw [φ.lookup_finiteCodeVariable, φ.extendFormulaCode_restrictFormulaCode_of_mem M c _ p
      (φ.mem_finiteCodeNames_of_source_parameter i p h)]

/-- Substituting the actual finite parameter tuple recovers the original formula with real names. -/
theorem reindex_finiteCodeSchema_restrictFormulaCode (c : ∀ s, Names s → M.Carrier s) :
    φ.finiteCodeSchema.reindexParameters (fun _ v => v.lookup (φ.restrictFormulaCode M c)) =
      φ.reindexParameters c := by
  have hs := funext fun i => φ.reindex_finiteCodeSchemaSource M i (φ.source i) rfl c
  unfold finiteCodeSchema reindexParameters
  rw [hs]

theorem value_finiteCodeSchema (c : M.Assignment φ.finiteCodeDomain) (a : M.Assignment Γ) :
    φ.finiteCodeSchema.value M (fun _ v => v.lookup c) a =
      φ.value M (φ.extendFormulaCode M c) a := by
  unfold value
  apply congrArg (φ.formula.realize M)
  funext i
  exact φ.value_finiteCodeSchemaSource M i (φ.source i) rfl c a

/-- Interpret named parameters as variables of a prepended real context. -/
def formulaWithParameterContext {m : ℕ} (Δ : Context L m)
    (name : ∀ s, Names s → Context.Variable Δ s) :
    Formula L (Context.prepend (Context.sorts Δ) Γ) := by
  apply φ.formula.substitute
  intro _ v
  cases v with
  | ofIndex i =>
    exact match φ.source i with
      | .variable v => .variable (v.prependSuffix (Context.sorts Δ))
      | .parameter p => .variable ((name _ p).inSortsPrepend (suffix := Γ))

theorem realize_formulaWithParameterContext {m : ℕ} (Δ : Context L m)
    (name : ∀ s, Names s → Context.Variable Δ s)
    (c : M.Assignment Δ) (a : M.Assignment Γ) :
    (φ.formulaWithParameterContext Δ name).realize M (Context.prependSortsAssignment M Δ c Γ a) =
      φ.value M (fun s p => (name s p).lookup c) a := by
  unfold formulaWithParameterContext
  rw [Formula.realize_substitute]
  unfold value
  apply congrArg (φ.formula.realize M)
  funext i
  change _ = (φ.source i).value M (fun s p => (name s p).lookup c) a
  cases h : φ.source i with
  | «variable» v =>
    simp only [h, TupleVariableSource.value, Term.realize_variable,
      Context.Variable.lookup_prependSuffix_prependSortsAssignment]
  | parameter p =>
    simp only [h, TupleVariableSource.value, Term.realize_variable,
      Context.Variable.lookup_inSortsPrepend_prependSortsAssignment]

/-- A real formula evaluates the predicate represented by the finite code. -/
def finiteCodeEvaluationFormula : Formula L (Context.prepend (Context.sorts φ.finiteCodeDomain) Γ) :=
  φ.finiteCodeSchema.formulaWithParameterContext φ.finiteCodeDomain (fun _ v => v)

theorem realize_finiteCodeEvaluationFormula (c : M.Assignment φ.finiteCodeDomain)
    (a : M.Assignment Γ) :
    φ.finiteCodeEvaluationFormula.realize M (Context.prependSortsAssignment M φ.finiteCodeDomain c Γ a) =
      φ.value M (φ.extendFormulaCode M c) a :=
  (φ.finiteCodeSchema.realize_formulaWithParameterContext M φ.finiteCodeDomain (fun _ v => v) c a).trans
    (φ.value_finiteCodeSchema M c a)

/-- The real context consisting of two consecutive finite code blocks. -/
def finiteCodePairDomain :
    Context L ((Fintype.card (↥φ.finiteCodeNames)) + (Context.sorts φ.finiteCodeDomain).length) :=
  Context.prepend (Context.sorts φ.finiteCodeDomain) φ.finiteCodeDomain

private def finiteCodePairVariable (s : L.SortType) :
    Context.Variable φ.finiteCodeDomain s ⊕ Context.Variable φ.finiteCodeDomain s →
      Context.Variable φ.finiteCodePairDomain s
  | .inl v => v.inSortsPrepend
  | .inr v => v.prependSuffix (Context.sorts φ.finiteCodeDomain)

/-- The distance between two coded parameters as a real formula in the
two finite blocks of code variables. -/
def finiteCodeDistanceFormula :
    Formula L (Context.prepend (Context.sorts φ.finiteCodePairDomain) (Context.empty L)) :=
  φ.finiteCodeSchema.canonicalParameterDistanceFormula.formulaWithParameterContext
    φ.finiteCodePairDomain φ.finiteCodePairVariable

theorem realize_finiteCodeDistanceFormula (c d : M.Assignment φ.finiteCodeDomain)
    (empty : M.Assignment (Context.empty L)) :
    (φ.finiteCodeDistanceFormula.realize M
      (Context.prependSortsAssignment M φ.finiteCodePairDomain
        (Context.prependSortsAssignment M φ.finiteCodeDomain c φ.finiteCodeDomain d)
        (Context.empty L) empty) : ℝ) =
      dist (φ.canonicalParameter M (φ.extendFormulaCode M c))
        (φ.canonicalParameter M (φ.extendFormulaCode M d)) := by
  let pair := Context.prependSortsAssignment M φ.finiteCodeDomain c φ.finiteCodeDomain d
  have hnames (s : L.SortType) (name : Context.Variable φ.finiteCodeDomain s ⊕
      Context.Variable φ.finiteCodeDomain s) :
      (φ.finiteCodePairVariable s name).lookup pair =
        Sum.elim (fun (v : Context.Variable φ.finiteCodeDomain s) => v.lookup c)
          (fun v => v.lookup d) name := by
    cases name with
    | inl v =>
      exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
        M φ.finiteCodeDomain c φ.finiteCodeDomain d v
    | inr v =>
      exact Context.Variable.lookup_prependSuffix_prependSortsAssignment
        M φ.finiteCodeDomain c φ.finiteCodeDomain d v
  unfold finiteCodeDistanceFormula
  rw [realize_formulaWithParameterContext]
  change (φ.finiteCodeSchema.canonicalParameterDistanceFormula.value M
    (fun s name => (φ.finiteCodePairVariable s name).lookup pair) empty : ℝ) = _
  rw [show (fun s name => (φ.finiteCodePairVariable s name).lookup pair) =
      (fun s => Sum.elim (fun (v : Context.Variable φ.finiteCodeDomain s) => v.lookup c)
        (fun v => v.lookup d)) from funext fun s => funext (hnames s),
    value_canonicalParameterDistanceFormula]
  simp only [dist_canonicalParameter, value_finiteCodeSchema]

end ParameterizedFormula

namespace PredicateParameterExpansion

variable (φ : ParameterizedFormula L Names Γ) (M : Prestructure.{u, v, w, x} L)

/-- The point of the fixed-formula expansion represented by a finite real tuple. -/
def finiteFormulaCode (a : M.Assignment φ.finiteCodeDomain) :
    PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M :=
  formulaCode φ M (φ.extendFormulaCode M a)

/-- On a finite real code, the evaluation symbol is interpreted by the
corresponding real formula. -/
theorem evaluate_finiteFormulaCode (c : M.Assignment φ.finiteCodeDomain) (a : M.Assignment Γ) :
    (expandFixedFormula φ M).predicateInterpretation Predicate.evaluate (Fin.cons (finiteFormulaCode φ M c) a) =
      φ.finiteCodeEvaluationFormula.realize M (Context.prependSortsAssignment M φ.finiteCodeDomain c Γ a) :=
  (φ.realize_finiteCodeEvaluationFormula M c a).symm

/-- The metric on two coded points of the added sort is interpreted by the
real formula in their two code blocks. -/
theorem dist_finiteFormulaCode (c d : M.Assignment φ.finiteCodeDomain)
    (empty : M.Assignment (Context.empty L)) :
    dist (finiteFormulaCode φ M c) (finiteFormulaCode φ M d) =
      (φ.finiteCodeDistanceFormula.realize M
        (Context.prependSortsAssignment M φ.finiteCodePairDomain
          (Context.prependSortsAssignment M φ.finiteCodeDomain c φ.finiteCodeDomain d)
          (Context.empty L) empty) : ℝ) :=
  (φ.realize_finiteCodeDistanceFormula M c d empty).symm

@[simp]
theorem finiteFormulaCode_restrictFormulaCode (c : ∀ s, Names s → M.Carrier s) :
    finiteFormulaCode φ M (φ.restrictFormulaCode M c) = formulaCode φ M c := by
  apply Subtype.ext
  apply UniformFun.toFun.injective
  funext a
  exact φ.value_eq_of_agree_on_finiteCodeNames M _ c
    (φ.extendFormulaCode_restrictFormulaCode_of_mem M c) a

/-- Applying an elementary embedding to the real code tuple gives the
image of its parameter point. -/
@[simp]
theorem embed_finiteFormulaCode {N : Prestructure.{u, v, w, y} L}
    (e : ElementaryEmbedding M N) (c : M.Assignment φ.finiteCodeDomain) :
    (finiteFormulaCode φ M c).embed e =
      finiteFormulaCode φ N (e.toEmbedding.mapAssignment c) := by
  have h (d : ∀ s, Names s → M.Carrier s) :
      φ.restrictFormulaCode N (fun s p => e s (d s p)) =
        e.toEmbedding.mapAssignment (φ.restrictFormulaCode M d) := rfl
  change (formulaCode φ M (φ.extendFormulaCode M c)).embed e = _
  rw [embed_formulaCode, ← finiteFormulaCode_restrictFormulaCode, h,
    ParameterizedFormula.restrictFormulaCode_extendFormulaCode]

theorem denseRange_finiteFormulaCode : DenseRange (finiteFormulaCode φ M) := by
  apply (denseRange_formulaCode φ M).mono
  rintro _ ⟨c, rfl⟩
  exact ⟨φ.restrictFormulaCode M c, finiteFormulaCode_restrictFormulaCode φ M c⟩

theorem iSup_formulaCode_eq_iSup_finiteFormulaCode {β : Type b} [CompleteLattice β]
    (f : PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M → β) :
    (⨆ c : (∀ s, Names s → M.Carrier s), f (formulaCode φ M c)) =
      ⨆ a : M.Assignment φ.finiteCodeDomain, f (finiteFormulaCode φ M a) := by
  apply le_antisymm
  · apply iSup_le
    intro c
    rw [← finiteFormulaCode_restrictFormulaCode φ M c]
    exact le_iSup (fun a => f (finiteFormulaCode φ M a)) (φ.restrictFormulaCode M c)
  · exact iSup_le fun a => le_iSup (fun c => f (formulaCode φ M c)) (φ.extendFormulaCode M a)

theorem iInf_formulaCode_eq_iInf_finiteFormulaCode {β : Type b} [CompleteLattice β]
    (f : PredicateCanonicalParameterSpace (fun _ : ℕ => φ) M → β) :
    (⨅ c : (∀ s, Names s → M.Carrier s), f (formulaCode φ M c)) =
      ⨅ a : M.Assignment φ.finiteCodeDomain, f (finiteFormulaCode φ M a) :=
  iSup_formulaCode_eq_iSup_finiteFormulaCode φ M (β := βᵒᵈ) f

/-- Quantifying by a supremum over the added sort reduces to quantifying
over assignments to one finite real context. -/
theorem realize_iSup_parameter_eq_iSup_finiteCodes {m : ℕ} {Δ : Context (signature (fun _ : ℕ => φ)) m}
    (body : Formula (signature (fun _ : ℕ => φ)) (Context.cons none Δ))
    (a : (expandFixedFormula φ M).Assignment Δ) :
    (Formula.iSup (Γ := Δ) none body).realize (expandFixedFormula φ M) a =
      ⨆ c : M.Assignment φ.finiteCodeDomain,
        body.realize (expandFixedFormula φ M) (prependFormulaParameter φ M (finiteFormulaCode φ M c) a) := by
  rw [realize_iSup_parameter_eq_iSup_codes]
  exact iSup_formulaCode_eq_iSup_finiteFormulaCode φ M
    (fun p => body.realize (expandFixedFormula φ M) (prependFormulaParameter φ M p a))

/-- Quantifying by an infimum over the added sort has the same finite
real reduction. -/
theorem realize_iInf_parameter_eq_iInf_finiteCodes {m : ℕ} {Δ : Context (signature (fun _ : ℕ => φ)) m}
    (body : Formula (signature (fun _ : ℕ => φ)) (Context.cons none Δ))
    (a : (expandFixedFormula φ M).Assignment Δ) :
    (Formula.iInf (Γ := Δ) none body).realize (expandFixedFormula φ M) a =
      ⨅ c : M.Assignment φ.finiteCodeDomain,
        body.realize (expandFixedFormula φ M) (prependFormulaParameter φ M (finiteFormulaCode φ M c) a) := by
  rw [realize_iInf_parameter_eq_iInf_codes]
  exact iInf_formulaCode_eq_iInf_finiteFormulaCode φ M
    (fun p => body.realize (expandFixedFormula φ M) (prependFormulaParameter φ M p a))

end PredicateParameterExpansion

end

end ContinuousLogic
