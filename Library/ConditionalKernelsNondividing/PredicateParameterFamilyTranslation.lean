import ConditionalKernelsNondividing.FixedFormulaParameterTranslation
import ConditionalKernelsNondividing.PredicateParameterFamilyExpansion

/-! Translation of formulas and lifting of elementary embeddings across
a family of fixed-formula parameter sorts. -/

namespace ContinuousLogic.PredicateParameterFamilyExpansion

noncomputable section

universe u v w a x y z t

variable {L : Signature.{u, v, w}} {ι : Type a} {arity : ι → ℕ}
  {domain : (i : ι) → Context L (arity i)} {Names : ι → L.SortType → Type z}
  (formula : (i : ι) → ParameterizedFormula L (Names i) (domain i))

/-- The signature adjoining the parameter sort of each formula in the family. -/
abbrev formulaSignature := signature (Family.ofFormulas formula)

variable {k m : ℕ} {Ξ : Context (formulaSignature formula) k} {Δ : Context L m}

/-- A real term or the finite tuple of terms for the selected parameter sort. -/
def TermCode (Δ : Context L m) : L.SortType ⊕ ι → Type (max u v)
  | .inl s => Term L Δ s
  | .inr i => PredicateParameterExpansion.TermCode (formula i) Δ none

/-- Choose a real term code for each free variable, in its own sort. -/
abbrev CodeSubstitution (Ξ : Context (formulaSignature formula) k) (Δ : Context L m) :=
  ∀ {s : L.SortType ⊕ ι}, @Context.Variable (formulaSignature formula) k Ξ s →
    TermCode formula Δ s

/-- Translate an expanded term to its real term code. -/
def translateTerm (σ : CodeSubstitution formula Ξ Δ) :
    {s : L.SortType ⊕ ι} → Term (formulaSignature formula) Ξ s → TermCode formula Δ s
  | _, .variable v => σ v
  | _, .func (.real f) args => .func f (fun i => translateTerm σ (args i))

variable (M : Prestructure.{u, v, w, x} L) (b : M.Assignment Δ)

/-- Evaluate a real term code in the selected sort. -/
def realizeTermCode : {s : L.SortType ⊕ ι} → TermCode formula Δ s →
    (expandFormulas M formula).Carrier s
  | .inl _, t => t.realize M b
  | .inr i, t => PredicateParameterExpansion.realizeTermCode (formula i) M b (s := none) t

/-- Interpret a simultaneous choice of codes as an expanded assignment. -/
def realizeCodeSubstitution (σ : CodeSubstitution formula Ξ Δ) :
    (expandFormulas M formula).Assignment Ξ :=
  fun i => realizeTermCode formula M b (σ (.ofIndex i))

theorem realize_translateTerm (σ : CodeSubstitution formula Ξ Δ) {s : L.SortType ⊕ ι}
    (t : Term (formulaSignature formula) Ξ s) :
    t.realize (expandFormulas M formula) (realizeCodeSubstitution formula M b σ) =
      realizeTermCode formula M b (translateTerm formula σ t) := by
  refine Term.rec (motive := fun s t =>
    t.realize (expandFormulas M formula) (realizeCodeSubstitution formula M b σ) =
      realizeTermCode formula M b (translateTerm formula σ (s := s) t)) ?_ ?_ t
  · intro s v
    cases v
    rfl
  · intro p domain codomain symbol args ih
    cases symbol with
    | real f => exact congrArg (M.functionInterpretation f) (funext ih)

/-- Translate a distance atom using the real formula for the selected sort. -/
def translateDistance (σ : CodeSubstitution formula Ξ Δ) :
    {s : L.SortType ⊕ ι} →
    Term (formulaSignature formula) Ξ s → Term (formulaSignature formula) Ξ s → Formula L Δ
  | .inl _, t, t' => .distance (translateTerm formula σ t) (translateTerm formula σ t')
  | .inr i, t, t' => PredicateParameterExpansion.translateParameterDistance (formula i)
      (translateTerm formula σ t) (translateTerm formula σ t')

theorem realize_translateDistance (σ : CodeSubstitution formula Ξ Δ)
    {s : L.SortType ⊕ ι} (t t' : Term (formulaSignature formula) Ξ s) :
    (translateDistance formula σ t t').realize M b =
      (Formula.distance t t').realize (expandFormulas M formula)
        (realizeCodeSubstitution formula M b σ) := by
  simp only [Formula.realize, realize_translateTerm]
  cases s with
  | inl s => rfl
  | inr i =>
    exact PredicateParameterExpansion.realize_translateParameterDistance (formula i) M b
      (translateTerm formula σ t) (translateTerm formula σ t')

/-- Translate a real predicate or the evaluation symbol of any parameter sort. -/
def translatePredicate (σ : CodeSubstitution formula Ξ Δ) :
    {p : ℕ} → {δ : Context (formulaSignature formula) p} →
    (formulaSignature formula).Predicate δ →
    (∀ i, Term (formulaSignature formula) Ξ (δ i)) → Formula L Δ
  | _, _, .real r, args => .predicate r (fun i => translateTerm formula σ (args i))
  | _, _, .evaluate i, args =>
    PredicateParameterExpansion.translateEvaluation (formula i) (translateTerm formula σ (args 0))
      (fun j => translateTerm formula σ (args j.succ))

theorem realize_translatePredicate (σ : CodeSubstitution formula Ξ Δ)
    {p : ℕ} {δ : Context (formulaSignature formula) p} (r : (formulaSignature formula).Predicate δ)
    (args : ∀ i, Term (formulaSignature formula) Ξ (δ i)) :
    (translatePredicate formula σ r args).realize M b =
      (Formula.predicate r args).realize (expandFormulas M formula)
        (realizeCodeSubstitution formula M b σ) := by
  simp only [Formula.realize, realize_translateTerm]
  cases r with
  | real r => rfl
  | evaluate i =>
    exact PredicateParameterExpansion.realize_translateEvaluation (formula i) M b
      (translateTerm formula σ (args 0)) (fun j => translateTerm formula σ (args j.succ))

private def binderArity : L.SortType ⊕ ι → ℕ
  | .inl _ => 1
  | .inr i => Fintype.card (↥(formula i).finiteCodeNames)

private def binderDomain : (s : L.SortType ⊕ ι) → Context L (binderArity formula s)
  | .inl r => fun _ => r
  | .inr i => (formula i).finiteCodeDomain

private def binderCode (Δ : Context L m) : (s : L.SortType ⊕ ι) →
    TermCode formula (Context.prepend (Context.sorts (binderDomain formula s)) Δ) s
  | .inl r =>
    .variable ((Context.Variable.ofIndex (Γ := binderDomain formula (.inl r)) (0 : Fin 1)).inSortsPrepend)
  | .inr i => fun j => .variable
      ((Context.Variable.ofIndex (Γ := binderDomain formula (.inr i)) j).inSortsPrepend)

private def renameTermCode {p : ℕ} {Θ : Context L p} (ρ : Context.Renaming Δ Θ) :
    {s : L.SortType ⊕ ι} → TermCode formula Δ s → TermCode formula Θ s
  | .inl _, t => t.rename ρ
  | .inr _, ts => fun j => (ts j).rename ρ

private def liftCodeSubstitution (s : L.SortType ⊕ ι) (σ : CodeSubstitution formula Ξ Δ) :
    CodeSubstitution formula (Context.cons s Ξ)
      (Context.prepend (Context.sorts (binderDomain formula s)) Δ) :=
  fun v =>
    match v with
    | .ofIndex j =>
      Fin.cases (binderCode formula Δ s)
        (fun j => renameTermCode formula (fun v => v.prependSuffix (Context.sorts (binderDomain formula s)))
          (σ (.ofIndex j))) j

private def realizeBinderCode : (s : L.SortType ⊕ ι) →
    M.Assignment (binderDomain formula s) → (expandFormulas M formula).Carrier s
  | .inl _, c => c (0 : Fin 1)
  | .inr i, c => PredicateParameterExpansion.finiteFormulaCode (formula i) M c

private theorem denseRange_realizeBinderCode (s : L.SortType ⊕ ι) :
    DenseRange (realizeBinderCode formula M s) := by
  cases s with
  | inl r =>
    apply Function.Surjective.denseRange
    exact fun x => ⟨fun _ => x, rfl⟩
  | inr i => exact PredicateParameterExpansion.denseRange_finiteFormulaCode (formula i) M

private theorem realize_binderCode (s : L.SortType ⊕ ι)
    (c : M.Assignment (binderDomain formula s)) :
    realizeTermCode formula M (Context.prependSortsAssignment M (binderDomain formula s) c Δ b)
      (binderCode formula Δ s) = realizeBinderCode formula M s c := by
  cases s with
  | inl r =>
    simp only [binderCode, realizeTermCode, realizeBinderCode, Term.realize_variable]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M (binderDomain formula (.inl r)) c Δ b (.ofIndex (0 : Fin 1))
  | inr i =>
    apply congrArg (PredicateParameterExpansion.finiteFormulaCode (formula i) M)
    funext j
    simp only [binderCode, Term.realize_variable]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M (binderDomain formula (.inr i)) c Δ b (.ofIndex j)

private theorem realize_renameTermCode_prepend {p : ℕ} (head : Context L p)
    (c : M.Assignment head) {s : L.SortType ⊕ ι} (t : TermCode formula Δ s) :
    realizeTermCode formula M (Context.prependSortsAssignment M head c Δ b)
      (renameTermCode formula (fun v => v.prependSuffix (Context.sorts head)) t) =
        realizeTermCode formula M b t := by
  have h : (fun j => ((Context.Variable.ofIndex (Γ := Δ) j).prependSuffix
      (Context.sorts head)).lookup (Context.prependSortsAssignment M head c Δ b)) = b :=
    funext fun j => Context.Variable.lookup_prependSuffix_prependSortsAssignment
      M head c Δ b (.ofIndex j)
  cases s with
  | inl r => simp only [renameTermCode, realizeTermCode, Term.realize_rename, h]
  | inr i =>
    simp only [renameTermCode, realizeTermCode, PredicateParameterExpansion.realizeTermCode,
      Term.realize_rename, h]

private theorem realize_liftCodeSubstitution (s : L.SortType ⊕ ι)
    (σ : CodeSubstitution formula Ξ Δ) (c : M.Assignment (binderDomain formula s)) :
    realizeCodeSubstitution formula M
      (Context.prependSortsAssignment M (binderDomain formula s) c Δ b)
      (liftCodeSubstitution formula s σ) =
      Fin.cons (realizeBinderCode formula M s c) (realizeCodeSubstitution formula M b σ) := by
  funext j
  cases j using Fin.cases with
  | zero => exact realize_binderCode formula M b s c
  | succ j => exact realize_renameTermCode_prepend formula M b (binderDomain formula s) c (σ (.ofIndex j))

/-- Translate every expanded formula on finite real codes. A quantifier over
a parameter sort binds the real coordinates of that sort's own code. -/
def translateFormula {k m : ℕ} {Ξ : Context (formulaSignature formula) k}
    {Δ : Context L m} (σ : CodeSubstitution formula Ξ Δ) :
    Formula (formulaSignature formula) Ξ → Formula L Δ
  | .distance t t' => translateDistance formula σ t t'
  | .predicate r args => translatePredicate formula σ r args
  | .constant r => .constant r
  | .connective gate children => .connective gate (fun j => translateFormula σ (children j))
  | .iSup s body =>
    Formula.iSupList (Context.sorts (binderDomain formula s)) Δ
      (translateFormula (liftCodeSubstitution formula s σ) body)
  | .iInf s body =>
    (translateFormula (liftCodeSubstitution formula s σ) body).iInfList
      (Context.sorts (binderDomain formula s)) Δ

/-- The real translation preserves truth values on assignments represented by
finite real term codes, including for nested quantification over different sorts. -/
theorem realize_translateFormula (σ : CodeSubstitution formula Ξ Δ)
    (f : Formula (formulaSignature formula) Ξ) :
    (translateFormula formula σ f).realize M b =
      f.realize (expandFormulas M formula) (realizeCodeSubstitution formula M b σ) := by
  induction f generalizing m with
  | distance t t' => exact realize_translateDistance formula M b σ t t'
  | predicate r args => exact realize_translatePredicate formula M b σ r args
  | constant r => rfl
  | connective gate children ih =>
    simp only [translateFormula, Formula.realize]
    exact congrArg (fun vals => gate vals) (funext fun j => ih j b σ)
  | iSup s body ih =>
    rw [translateFormula, Formula.realize_iSupList,
      Formula.realize_iSup_of_denseRange _ _ (realizeBinderCode formula M s)
        (denseRange_realizeBinderCode formula M s) body]
    apply iSup_congr
    intro c
    rw [ih, realize_liftCodeSubstitution]
  | iInf s body ih =>
    rw [translateFormula, Formula.realize_iInfList,
      Formula.realize_iInf_of_denseRange _ _ (realizeBinderCode formula M s)
        (denseRange_realizeBinderCode formula M s) body]
    apply iInf_congr
    intro c
    rw [ih, realize_liftCodeSubstitution]

/-- Specialize the formula translation to the quantifier-free case. -/
def translateQuantifierFree (σ : CodeSubstitution formula Ξ Δ)
    {f : Formula (formulaSignature formula) Ξ} (_h : f.IsQuantifierFree) : Formula L Δ :=
  translateFormula formula σ f

theorem realize_translateQuantifierFree (σ : CodeSubstitution formula Ξ Δ)
    {f : Formula (formulaSignature formula) Ξ} (h : f.IsQuantifierFree) :
    (translateQuantifierFree formula σ h).realize M b =
      f.realize (expandFormulas M formula) (realizeCodeSubstitution formula M b σ) :=
  realize_translateFormula formula M b σ f

variable {N : Prestructure.{u, v, w, y} L}

private theorem embedFormulas_realizeTermCode (e : ElementaryEmbedding M N)
    {s : L.SortType ⊕ ι} (t : TermCode formula Δ s) :
    embedFormulas formula e s (realizeTermCode formula M b t) =
      realizeTermCode formula N (e.toEmbedding.mapAssignment b) t := by
  cases s with
  | inl s => exact e.toEmbedding.realize_term t b
  | inr i =>
    exact PredicateParameterExpansion.embed_realizeTermCode (formula i) M b e (s := none) t

/-- Lifting an embedding commutes with interpreting a simultaneous assignment of codes. -/
theorem embedFormulas_mapAssignment_realizeCodeSubstitution (e : ElementaryEmbedding M N)
    (σ : CodeSubstitution formula Ξ Δ) :
    (embedFormulas formula e).mapAssignment (realizeCodeSubstitution formula M b σ) =
      realizeCodeSubstitution formula N (e.toEmbedding.mapAssignment b) σ := by
  funext j
  exact embedFormulas_realizeTermCode formula M b e (σ (.ofIndex j))

private def realizeBinderAssignments (Ξ : Context (formulaSignature formula) k)
    (c : ∀ j, M.Assignment (binderDomain formula (Ξ j))) :
    (expandFormulas M formula).Assignment Ξ :=
  fun j => realizeBinderCode formula M (Ξ j) (c j)

private theorem denseRange_realizeBinderAssignments :
    DenseRange (realizeBinderAssignments formula M Ξ) :=
  DenseRange.piMap fun j => denseRange_realizeBinderCode formula M (Ξ j)

private theorem exists_realizeBinderAssignments :
    {k : ℕ} → (Ξ : Context (formulaSignature formula) k) →
    ∀ c : (∀ j, M.Assignment (binderDomain formula (Ξ j))),
      ∃ (p : ℕ) (Θ : Context L p) (σ : CodeSubstitution formula Ξ Θ) (a : M.Assignment Θ),
        realizeCodeSubstitution formula M a σ = realizeBinderAssignments formula M Ξ c
  | 0, Ξ => by
    intro c
    refine ⟨0, Context.empty L, (fun v => nomatch v), (fun j => Fin.elim0 j), ?_⟩
    funext j
    exact Fin.elim0 j
  | k + 1, Ξ => by
    let head := Ξ 0
    let tail : Context (formulaSignature formula) k := fun j => Ξ j.succ
    have hΞ : Context.cons (L := formulaSignature formula) head tail = Ξ := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [← hΞ]
    intro c
    obtain ⟨p, Θ, σ, a, ha⟩ :=
      exists_realizeBinderAssignments tail (fun j => c j.succ)
    refine ⟨_, _, liftCodeSubstitution formula head σ,
      Context.prependSortsAssignment M (binderDomain formula head) (c 0) Θ a, ?_⟩
    rw [realize_liftCodeSubstitution, ha]
    funext j
    cases j using Fin.cases <;> rfl

/-- Real elementarity is preserved by simultaneously adjoining any indexed family
of fixed-formula parameter sorts. -/
theorem embedFormulas_isElementary (e : ElementaryEmbedding M N) :
    (embedFormulas formula e).IsElementary := by
  intro k Ξ f a
  have hleft : Continuous (f.realize (expandFormulas M formula)) :=
    (f.realize_uniformContinuous (expandFormulas M formula)).continuous
  have hright : Continuous (f.realize (expandFormulas N formula) ∘
      (embedFormulas formula e).mapAssignment) :=
    (f.realize_uniformContinuous (expandFormulas N formula)).continuous.comp
      (embedFormulas formula e).mapAssignment_continuous
  apply congrFun ((denseRange_realizeBinderAssignments (Ξ := Ξ) formula M).equalizer hleft hright ?_) a
  funext c
  obtain ⟨p, Θ, σ, b, hb⟩ := exists_realizeBinderAssignments formula M Ξ c
  simp only [Function.comp_apply, ← hb, embedFormulas_mapAssignment_realizeCodeSubstitution,
    ← realize_translateFormula]
  exact e.map_formula (translateFormula formula σ f) b

/-- The elementary embedding induced on the simultaneous fixed-formula expansions. -/
def elementaryEmbedFormulas (e : ElementaryEmbedding M N) :
    ElementaryEmbedding (expandFormulas M formula) (expandFormulas N formula) where
  toEmbedding := embedFormulas formula e
  map_formula := embedFormulas_isElementary formula M e

variable {d : ℕ} {Ω : Context L d}

private def realTuple (a : M.Assignment Ω) :
    (expandFormulas M formula).Assignment (Sum.inl ∘ Ω) :=
  fun j => a j

/-- Code a source of one free variable: object variables use the prepended
real tuple, and the parameter code uses only the suffix. -/
private def objectOrParameterCode {s : L.SortType ⊕ ι}
    (source : TupleVariableSource (L := formulaSignature formula) (Sum.inl ∘ Ω)
      (expandFormulas M formula).Carrier s) (t : TermCode formula Δ s) :
    TermCode formula (Context.prepend (Context.sorts Ω) Δ) s :=
  match source with
  | .variable v => match v with
    | @Context.Variable.ofIndex _ _ _ j =>
      .variable ((Context.Variable.ofIndex (Γ := Ω) j).inSortsPrepend (suffix := Δ))
  | .parameter _ => renameTermCode formula (fun v => v.prependSuffix (Context.sorts Ω)) t

private theorem realize_objectOrParameterCode {s : L.SortType ⊕ ι}
    (source : TupleVariableSource (L := formulaSignature formula) (Sum.inl ∘ Ω)
      (expandFormulas M formula).Carrier s) (t : TermCode formula Δ s)
    (a : N.Assignment Ω) (b : N.Assignment Δ) :
    realizeTermCode formula N (Context.prependSortsAssignment N Ω a Δ b)
      (objectOrParameterCode formula M source t) =
      match source with
      | .variable v => v.lookup (realTuple formula N a)
      | .parameter _ => realizeTermCode formula N b t := by
  cases source with
  | «variable» v =>
    refine Context.Variable.rec (L := formulaSignature formula) (Γ := Sum.inl ∘ Ω)
      (motive := fun s v => ∀ t : TermCode formula Δ s,
        realizeTermCode formula N (Context.prependSortsAssignment N Ω a Δ b)
          (objectOrParameterCode formula M (.variable v) t) =
            v.lookup (realTuple formula N a)) ?_ v t
    intro j t
    exact (Term.realize_variable _ _ _).trans
      (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment N Ω a Δ b (.ofIndex j))
  | parameter p => exact realize_renameTermCode_prepend formula N b Ω a t

private def objectSources (b : M.Assignment Δ) :
    {p : ℕ} → (head : Context L p) → (∀ j, Context.Variable Ω (head j)) →
    ∀ j, TupleVariableSource Ω M.Carrier (Context.prepend (Context.sorts head) Δ j)
  | 0, _, _ => fun j => .parameter (b j)
  | p + 1, head, vs =>
    Fin.cons (.variable (vs 0))
      (objectSources b (fun j : Fin p => head j.succ) (fun j => vs j.succ))

private theorem realize_objectSources (e : ElementaryEmbedding M N)
    (a : N.Assignment Ω) (b : M.Assignment Δ) :
    {p : ℕ} → (head : Context L p) → (vs : ∀ j, Context.Variable Ω (head j)) →
    (fun j => (objectSources M b head vs j).value N (fun s p => e s p) a) =
      Context.prependSortsAssignment N head (fun j => (vs j).lookup a)
        Δ (e.toEmbedding.mapAssignment b)
  | 0, _, _ => rfl
  | p + 1, head, vs => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (realize_objectSources e a b (fun i : Fin p => head i.succ)
        (fun i => vs i.succ)) j

private def valueWithParameterAssignment
    (e : ElementaryEmbedding M N) (a : N.Assignment Ω)
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω))
    (c : (expandFormulas M formula).Assignment f.formulaDomain) : TruthValue :=
  f.formula.realize (expandFormulas N formula) fun j =>
    match f.source j with
    | .variable v => v.lookup (realTuple formula N a)
    | .parameter _ => embedFormulas formula e (f.formulaDomain j) (c j)

private theorem continuous_valueWithParameterAssignment
    (e : ElementaryEmbedding M N) (a : N.Assignment Ω)
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω)) :
    Continuous (valueWithParameterAssignment formula M e a f) := by
  unfold valueWithParameterAssignment
  apply (f.formula.realize_uniformContinuous (expandFormulas N formula)).continuous.comp
  apply continuous_pi
  intro j
  cases f.source j with
  | «variable» v => exact continuous_const
  | parameter p =>
    exact ((embedFormulas formula e).isometry (f.formulaDomain j)).continuous.comp
      (continuous_apply j)

private def objectOrParameterSubstitution
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω))
    (σ : CodeSubstitution formula f.formulaDomain Δ) :
    CodeSubstitution formula f.formulaDomain (Context.prepend (Context.sorts Ω) Δ) :=
  fun {_} v =>
    Context.Variable.rec (L := formulaSignature formula) (Γ := f.formulaDomain)
      (motive := fun s _ => TermCode formula (Context.prepend (Context.sorts Ω) Δ) s)
      (fun j => objectOrParameterCode formula M (f.source j) (σ (.ofIndex j))) v

private def translateParameterizedFormula
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω))
    (σ : CodeSubstitution formula f.formulaDomain Δ) (b : M.Assignment Δ) :
    ParameterizedFormula L M.Carrier Ω where
  formulaArity := m + (Context.sorts Ω).length
  formulaDomain := Context.prepend (Context.sorts Ω) Δ
  source := objectSources M b Ω (fun j => .ofIndex j)
  formula := translateFormula formula (objectOrParameterSubstitution formula M f σ) f.formula

private theorem value_translateParameterizedFormula
    (e : ElementaryEmbedding M N) (a : N.Assignment Ω)
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω))
    (σ : CodeSubstitution formula f.formulaDomain Δ) (b : M.Assignment Δ) :
    (translateParameterizedFormula formula M f σ b).value N (fun s p => e s p) a =
      valueWithParameterAssignment formula M e a f (realizeCodeSubstitution formula M b σ) := by
  unfold ParameterizedFormula.value ParameterizedFormula.assignment
  simp only [translateParameterizedFormula, realize_objectSources, realize_translateFormula]
  apply congrArg (f.formula.realize (expandFormulas N formula))
  funext j
  change realizeTermCode formula N (Context.prependSortsAssignment N Ω a Δ
      (e.toEmbedding.mapAssignment b))
      (objectOrParameterCode formula M (f.source j) (σ (.ofIndex j))) = _
  rw [realize_objectOrParameterCode]
  cases h : f.source j with
  | «variable» v => rfl
  | parameter p =>
    exact (embedFormulas_realizeTermCode formula M b e (σ (.ofIndex j))).symm

private def actualParameterAssignment
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω)) : (expandFormulas M formula).Assignment f.formulaDomain :=
  fun j => match f.source j with
    | .variable _ => Classical.choice ((expandFormulas M formula).carrierNonempty (f.formulaDomain j))
    | .parameter p => p

private theorem valueWithParameterAssignment_actual
    (e : ElementaryEmbedding M N) (a : N.Assignment Ω)
    (f : ParameterizedFormula (formulaSignature formula) (expandFormulas M formula).Carrier
      (Sum.inl ∘ Ω)) :
    valueWithParameterAssignment formula M e a f (actualParameterAssignment formula M f) =
      f.value (expandFormulas N formula) (fun s p => embedFormulas formula e s p) (realTuple formula N a) := by
  apply congrArg (f.formula.realize (expandFormulas N formula))
  funext j
  dsimp only [ParameterizedFormula.assignment, actualParameterAssignment]
  cases h : f.source j <;> rfl

variable {P : Prestructure.{u, v, w, t} L}

/-- Realizations of the same real profile over a base have the same expanded
profile over its simultaneous fixed-formula parameter expansion, even when
the realizations are taken in different elementary extensions. -/
theorem realizedCompleteTypeProfile_expandFormulas_eq (e : ElementaryEmbedding M N)
    (e' : ElementaryEmbedding M P) (a : N.Assignment Ω) (a' : P.Assignment Ω)
    (h : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => e' s p) a') :
    realizedCompleteTypeProfile (expandFormulas N formula)
        (fun s (p : (expandFormulas M formula).Carrier s) => embedFormulas formula e s p)
        (realTuple formula N a) =
      realizedCompleteTypeProfile (expandFormulas P formula)
        (fun s (p : (expandFormulas M formula).Carrier s) => embedFormulas formula e' s p)
        (realTuple formula P a') := by
  funext f
  have hvalues := (denseRange_realizeBinderAssignments (Ξ := f.formulaDomain) formula M).equalizer
    (continuous_valueWithParameterAssignment formula M e a f)
    (continuous_valueWithParameterAssignment formula M e' a' f) (by
      funext cs
      obtain ⟨p, Θ, σ, b, hb⟩ := exists_realizeBinderAssignments formula M f.formulaDomain cs
      simp only [Function.comp_apply, ← hb, ← value_translateParameterizedFormula]
      exact congrFun h (translateParameterizedFormula formula M f σ b))
  change f.value (expandFormulas N formula) (fun s p => embedFormulas formula e s p) _ =
    f.value (expandFormulas P formula) (fun s p => embedFormulas formula e' s p) _
  exact (valueWithParameterAssignment_actual formula M e a f).symm.trans
    ((congrFun hvalues (actualParameterAssignment formula M f)).trans
      (valueWithParameterAssignment_actual formula M e' a' f))

end

end ContinuousLogic.PredicateParameterFamilyExpansion
