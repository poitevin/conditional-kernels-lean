import ConditionalKernelsNondividing.FiniteFormulaParameterCodes

/-! Formula translation on finite real codes and elementary embeddings of
fixed-formula parameter expansions. -/

namespace ContinuousLogic.PredicateParameterExpansion

open scoped NNReal

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n k m : ℕ} {Γ : Context L n}
  (φ : ParameterizedFormula L Names Γ)

variable {Ξ : Context (signature (fun _ : ℕ => φ)) k} {Δ : Context L m}

/-- A real term represents a real value. A tuple of real terms represents a
point of the parameter sort by its finite code. -/
def TermCode (Δ : Context L m) : Option L.SortType → Type (max u v)
  | some s => Term L Δ s
  | none => ∀ i, Term L Δ (φ.finiteCodeDomain i)

/-- A simultaneous choice of real term codes for the expanded variables. -/
abbrev CodeSubstitution (Ξ : Context (signature (fun _ : ℕ => φ)) k) (Δ : Context L m) :=
  ∀ {s : Option L.SortType}, @Context.Variable (signature (fun _ : ℕ => φ)) k Ξ s → TermCode φ Δ s

/-- Translate an expanded term to the real syntax that represents its value. -/
def translateTerm (σ : CodeSubstitution φ Ξ Δ) :
    {s : Option L.SortType} → Term (signature (fun _ : ℕ => φ)) Ξ s → TermCode φ Δ s
  | _, .variable v => σ v
  | _, .func (.real f) args => .func f (fun i => translateTerm σ (args i))

variable (M : Prestructure.{u, v, w, x} L) (a : M.Assignment Δ)

/-- Interpret a term code in the expansion. -/
def realizeTermCode : {s : Option L.SortType} → TermCode φ Δ s → (expandFixedFormula φ M).Carrier s
  | some _, t => t.realize M a
  | none, t => finiteFormulaCode φ M (fun i => (t i).realize M a)

/-- The expanded assignment represented by a substitution of real codes. -/
def realizeCodeSubstitution (σ : CodeSubstitution φ Ξ Δ) : (expandFixedFormula φ M).Assignment Ξ :=
  fun i => realizeTermCode φ M a (σ (.ofIndex i))

theorem realize_translateTerm (σ : CodeSubstitution φ Ξ Δ) {s : Option L.SortType}
    (t : Term (signature (fun _ : ℕ => φ)) Ξ s) :
    t.realize (expandFixedFormula φ M) (realizeCodeSubstitution φ M a σ) =
      realizeTermCode φ M a (translateTerm φ σ t) := by
  refine Term.rec (motive := fun s t =>
    t.realize (expandFixedFormula φ M) (realizeCodeSubstitution φ M a σ) =
      realizeTermCode φ M a (translateTerm φ σ (s := s) t)) ?_ ?_ t
  · intro s v
    cases v
    rfl
  · intro arity domain codomain symbol args ih
    cases symbol with
    | real f => exact congrArg (M.functionInterpretation f) (funext ih)

private def prependTerms (Δ : Context L m) :
    {p : ℕ} → (head : Context L p) → (∀ i, Term L Δ (head i)) →
    {q : ℕ} → (tail : Context L q) → (∀ i, Term L Δ (tail i)) →
    ∀ i, Term L Δ (Context.prepend (Context.sorts head) tail i)
  | 0, _, _, _, _, ys => ys
  | p + 1, head, xs, _, tail, ys =>
    Fin.cons (xs 0)
      (prependTerms Δ (fun i : Fin p => head i.succ) (fun i => xs i.succ) tail ys)

private theorem realize_prependTerms :
    {p : ℕ} → (head : Context L p) → (xs : ∀ i, Term L Δ (head i)) →
    {q : ℕ} → (tail : Context L q) → (ys : ∀ i, Term L Δ (tail i)) →
    (fun i => (prependTerms Δ head xs tail ys i).realize M a) =
      Context.prependSortsAssignment M head (fun i => (xs i).realize M a)
        tail (fun i => (ys i).realize M a)
  | 0, _, _, _, _, _ => rfl
  | p + 1, head, xs, _, tail, ys => by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrFun (realize_prependTerms (fun j : Fin p => head j.succ)
        (fun j => xs j.succ) tail ys) i

private def substituteTerms {p : ℕ} {head : Context L p} (f : Formula L head)
    (ts : ∀ i, Term L Δ (head i)) : Formula L Δ :=
  f.substitute (fun v => v.lookup ts)

private theorem realize_substituteTerms {p : ℕ} {head : Context L p} (f : Formula L head)
    (ts : ∀ i, Term L Δ (head i)) :
    (substituteTerms f ts).realize M a =
      f.realize M (fun i => (ts i).realize M a) :=
  f.realize_substitute M (fun v => v.lookup ts) a

/-- Substitute real terms for the code and argument variables of the evaluation formula. -/
def translateEvaluation (c : TermCode φ Δ none) (args : ∀ i, Term L Δ (Γ i)) :
    Formula L Δ :=
  substituteTerms φ.finiteCodeEvaluationFormula (prependTerms Δ φ.finiteCodeDomain c Γ args)

theorem realize_translateEvaluation (c : TermCode φ Δ none)
    (args : ∀ i, Term L Δ (Γ i)) :
    (translateEvaluation φ c args).realize M a =
      (expandFixedFormula φ M).predicateInterpretation Predicate.evaluate
        (Fin.cons (realizeTermCode φ M a c) (fun i => (args i).realize M a)) := by
  rw [translateEvaluation, realize_substituteTerms, realize_prependTerms]
  exact (evaluate_finiteFormulaCode φ M _ _).symm

/-- Substitute two real term codes into the formula for distance in the parameter sort. -/
def translateParameterDistance (c d : TermCode φ Δ none) : Formula L Δ :=
  substituteTerms φ.finiteCodeDistanceFormula
    (prependTerms Δ φ.finiteCodePairDomain
      (prependTerms Δ φ.finiteCodeDomain c φ.finiteCodeDomain d)
      (Context.empty L) (fun i => Fin.elim0 i))

theorem realize_translateParameterDistance (c d : TermCode φ Δ none) :
    (translateParameterDistance φ c d).realize M a =
      normalizedDistance (expandFixedFormula φ M) none
        (realizeTermCode φ M a c) (realizeTermCode φ M a d) := by
  apply Subtype.ext
  rw [normalizedDistance_coe]
  change _ = ((nndist (realizeTermCode φ M a c) (realizeTermCode φ M a d) / 1 : ℝ≥0) : ℝ)
  rw [div_one]
  rw [translateParameterDistance, realize_substituteTerms, realize_prependTerms]
  erw [realize_prependTerms M a φ.finiteCodeDomain c φ.finiteCodeDomain d]
  exact (dist_finiteFormulaCode φ M
    (fun i => (c i).realize M a) (fun i => (d i).realize M a) _).symm

/-- Translate an expanded distance atom on real term codes. -/
def translateDistance (σ : CodeSubstitution φ Ξ Δ) :
    {s : Option L.SortType} →
    Term (signature (fun _ : ℕ => φ)) Ξ s → Term (signature (fun _ : ℕ => φ)) Ξ s → Formula L Δ
  | some _, t, u => .distance (translateTerm φ σ t) (translateTerm φ σ u)
  | none, t, u => translateParameterDistance φ (translateTerm φ σ t) (translateTerm φ σ u)

theorem realize_translateDistance (σ : CodeSubstitution φ Ξ Δ)
    {s : Option L.SortType} (t u : Term (signature (fun _ : ℕ => φ)) Ξ s) :
    (translateDistance φ σ t u).realize M a =
      (Formula.distance t u).realize (expandFixedFormula φ M) (realizeCodeSubstitution φ M a σ) := by
  simp only [Formula.realize, realize_translateTerm]
  cases s with
  | none => exact realize_translateParameterDistance φ M a _ _
  | some s => rfl

/-- Translate an original predicate or the new evaluation predicate on term codes. -/
def translatePredicate (σ : CodeSubstitution φ Ξ Δ) :
    {p : ℕ} → {domain : Context (signature (fun _ : ℕ => φ)) p} →
    (signature (fun _ : ℕ => φ)).Predicate domain →
    (∀ i, Term (signature (fun _ : ℕ => φ)) Ξ (domain i)) → Formula L Δ
  | _, _, .real f, args => .predicate f (fun i => translateTerm φ σ (args i))
  | _, _, .evaluate, args =>
    translateEvaluation φ (translateTerm φ σ (args 0))
      (fun i => translateTerm φ σ (args i.succ))

theorem realize_translatePredicate (σ : CodeSubstitution φ Ξ Δ)
    {p : ℕ} {domain : Context (signature (fun _ : ℕ => φ)) p}
    (f : (signature (fun _ : ℕ => φ)).Predicate domain)
    (args : ∀ i, Term (signature (fun _ : ℕ => φ)) Ξ (domain i)) :
    (translatePredicate φ σ f args).realize M a =
      (Formula.predicate f args).realize (expandFixedFormula φ M) (realizeCodeSubstitution φ M a σ) := by
  simp only [Formula.realize, realize_translateTerm]
  cases f with
  | real f => rfl
  | evaluate =>
    rw [translatePredicate, realize_translateEvaluation]
    apply congrArg ((expandFixedFormula φ M).predicateInterpretation Predicate.evaluate)
    funext i
    cases i using Fin.cases <;> rfl

private def binderArity : Option L.SortType → ℕ
  | some _ => 1
  | none => Fintype.card (↥φ.finiteCodeNames)

private def binderDomain : (s : Option L.SortType) → Context L (binderArity φ s)
  | some r => fun _ => r
  | none => φ.finiteCodeDomain

private def binderCode (Δ : Context L m) : (s : Option L.SortType) →
    TermCode φ (Context.prepend (Context.sorts (binderDomain φ s)) Δ) s
  | some r =>
    .variable ((Context.Variable.ofIndex (Γ := binderDomain φ (some r)) (0 : Fin 1)).inSortsPrepend)
  | none => fun i => .variable
      ((Context.Variable.ofIndex (Γ := binderDomain φ none) i).inSortsPrepend)

private def renameTermCode {p : ℕ} {Θ : Context L p} (ρ : Context.Renaming Δ Θ) :
    {s : Option L.SortType} → TermCode φ Δ s → TermCode φ Θ s
  | some _, t => t.rename ρ
  | none, ts => fun i => (ts i).rename ρ

private def liftCodeSubstitution (s : Option L.SortType) (σ : CodeSubstitution φ Ξ Δ) :
    CodeSubstitution φ (Context.cons s Ξ)
      (Context.prepend (Context.sorts (binderDomain φ s)) Δ) :=
  fun v =>
    match v with
    | .ofIndex i =>
      Fin.cases (binderCode φ Δ s)
        (fun j => renameTermCode φ (fun v => v.prependSuffix (Context.sorts (binderDomain φ s)))
          (σ (.ofIndex j))) i

private def realizeBinderCode : (s : Option L.SortType) →
    M.Assignment (binderDomain φ s) → (expandFixedFormula φ M).Carrier s
  | some _, c => c (0 : Fin 1)
  | none, c => finiteFormulaCode φ M c

private theorem realize_binderCode (s : Option L.SortType) (c : M.Assignment (binderDomain φ s)) :
    realizeTermCode φ M (Context.prependSortsAssignment M (binderDomain φ s) c Δ a)
      (binderCode φ Δ s) = realizeBinderCode φ M s c := by
  cases s with
  | none =>
    apply congrArg (finiteFormulaCode φ M)
    funext i
    simp only [binderCode, Term.realize_variable]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M (binderDomain φ none) c Δ a (.ofIndex i)
  | some r =>
    simp only [binderCode, realizeTermCode, realizeBinderCode, Term.realize_variable]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M (binderDomain φ (some r)) c Δ a (.ofIndex (0 : Fin 1))

private theorem realize_renameTermCode_prepend {p : ℕ} (head : Context L p)
    (c : M.Assignment head) {s : Option L.SortType} (t : TermCode φ Δ s) :
    realizeTermCode φ M (Context.prependSortsAssignment M head c Δ a)
      (renameTermCode φ (fun v => v.prependSuffix (Context.sorts head)) t) =
        realizeTermCode φ M a t := by
  have h : (fun i => ((Context.Variable.ofIndex (Γ := Δ) i).prependSuffix
      (Context.sorts head)).lookup (Context.prependSortsAssignment M head c Δ a)) = a :=
    funext fun i => Context.Variable.lookup_prependSuffix_prependSortsAssignment
      M head c Δ a (.ofIndex i)
  cases s <;> simp only [renameTermCode, realizeTermCode, Term.realize_rename, h]

private theorem realize_liftCodeSubstitution (s : Option L.SortType)
    (σ : CodeSubstitution φ Ξ Δ) (c : M.Assignment (binderDomain φ s)) :
    realizeCodeSubstitution φ M (Context.prependSortsAssignment M (binderDomain φ s) c Δ a)
      (liftCodeSubstitution φ s σ) =
      Fin.cons (realizeBinderCode φ M s c) (realizeCodeSubstitution φ M a σ) := by
  funext i
  cases i using Fin.cases with
  | zero => exact realize_binderCode φ M a s c
  | succ i => exact realize_renameTermCode_prepend φ M a (binderDomain φ s) c (σ (.ofIndex i))

private theorem realize_iSup_binderCode (s : Option L.SortType)
    (body : Formula (signature (fun _ : ℕ => φ)) (Context.cons s Ξ))
    (a' : (expandFixedFormula φ M).Assignment Ξ) :
    (Formula.iSup s body).realize (expandFixedFormula φ M) a' =
      ⨆ c : M.Assignment (binderDomain φ s),
        body.realize (expandFixedFormula φ M)
          (Fin.cons (α := fun i => (expandFixedFormula φ M).Carrier
            (Context.cons (L := signature (fun _ : ℕ => φ)) s Ξ i))
            (realizeBinderCode φ M s c) a') := by
  cases s with
  | none =>
    rw [realize_iSup_parameter_eq_iSup_finiteCodes]
    apply iSup_congr
    intro c
    apply congrArg (body.realize (expandFixedFormula φ M))
    funext i
    cases i using Fin.cases <;> rfl
  | some r =>
    simp only [Formula.realize, realizeBinderCode]
    apply le_antisymm
    · exact iSup_le fun x => le_iSup_of_le (fun _ => x) le_rfl
    · exact iSup_le fun c => le_iSup_of_le (c (0 : Fin 1)) le_rfl

private theorem realize_iInf_binderCode (s : Option L.SortType)
    (body : Formula (signature (fun _ : ℕ => φ)) (Context.cons s Ξ))
    (a' : (expandFixedFormula φ M).Assignment Ξ) :
    (Formula.iInf s body).realize (expandFixedFormula φ M) a' =
      ⨅ c : M.Assignment (binderDomain φ s),
        body.realize (expandFixedFormula φ M)
          (Fin.cons (α := fun i => (expandFixedFormula φ M).Carrier
            (Context.cons (L := signature (fun _ : ℕ => φ)) s Ξ i))
            (realizeBinderCode φ M s c) a') := by
  cases s with
  | none =>
    rw [realize_iInf_parameter_eq_iInf_finiteCodes]
    apply iInf_congr
    intro c
    apply congrArg (body.realize (expandFixedFormula φ M))
    funext i
    cases i using Fin.cases <;> rfl
  | some r =>
    simp only [Formula.realize, realizeBinderCode]
    apply le_antisymm
    · exact le_iInf fun c => iInf_le_of_le (c (0 : Fin 1)) le_rfl
    · exact le_iInf fun x => iInf_le_of_le (fun _ => x) le_rfl

/-- Interpret an expanded formula in the original language on real term codes.
A bound variable of the parameter sort is replaced by a finite block of real
quantifiers, using density of the codes in the completed sort. -/
def translateFormula {k m : ℕ} {Ξ : Context (signature (fun _ : ℕ => φ)) k}
    {Δ : Context L m} (σ : CodeSubstitution φ Ξ Δ) :
    Formula (signature (fun _ : ℕ => φ)) Ξ → Formula L Δ
  | .distance t u => translateDistance φ σ t u
  | .predicate f args => translatePredicate φ σ f args
  | .constant r => .constant r
  | .connective gate children => .connective gate (fun i => translateFormula σ (children i))
  | .iSup s body =>
    Formula.iSupList (Context.sorts (binderDomain φ s)) Δ
      (translateFormula (liftCodeSubstitution φ s σ) body)
  | .iInf s body =>
    (translateFormula (liftCodeSubstitution φ s σ) body).iInfList
      (Context.sorts (binderDomain φ s)) Δ

/-- Exact truth-value agreement between the expansion and the real translation,
for every expanded formula and every assignment of real term codes. -/
theorem realize_translateFormula (σ : CodeSubstitution φ Ξ Δ)
    (f : Formula (signature (fun _ : ℕ => φ)) Ξ) :
    (translateFormula φ σ f).realize M a =
      f.realize (expandFixedFormula φ M) (realizeCodeSubstitution φ M a σ) := by
  induction f generalizing m with
  | distance t u => exact realize_translateDistance φ M a σ t u
  | predicate f args => exact realize_translatePredicate φ M a σ f args
  | constant r => rfl
  | connective gate children ih =>
    simp only [translateFormula, Formula.realize]
    exact congrArg (fun values => gate values) (funext fun i => ih i a σ)
  | iSup s body ih =>
    rw [translateFormula, Formula.realize_iSupList, realize_iSup_binderCode]
    apply iSup_congr
    intro c
    rw [ih, realize_liftCodeSubstitution]
  | iInf s body ih =>
    rw [translateFormula, Formula.realize_iInfList, realize_iInf_binderCode]
    apply iInf_congr
    intro c
    rw [ih, realize_liftCodeSubstitution]

/-- Specialize the translation to a formula supplied with a proof of quantifier-freeness. -/
def translateQuantifierFree (σ : CodeSubstitution φ Ξ Δ)
    {f : Formula (signature (fun _ : ℕ => φ)) Ξ} (_h : f.IsQuantifierFree) : Formula L Δ :=
  translateFormula φ σ f

theorem realize_translateQuantifierFree (σ : CodeSubstitution φ Ξ Δ)
    {f : Formula (signature (fun _ : ℕ => φ)) Ξ} (h : f.IsQuantifierFree) :
    (translateQuantifierFree φ σ h).realize M a =
      f.realize (expandFixedFormula φ M) (realizeCodeSubstitution φ M a σ) :=
  realize_translateFormula φ M a σ f

variable {N : Prestructure.{u, v, w, y} L}

/-- The structure embedding induced by an elementary embedding on the
fixed-formula parameter expansion. -/
def embedFixedFormula (e : ElementaryEmbedding M N) :
    Embedding (expandFixedFormula φ M) (expandFixedFormula φ N) :=
  embed (fun _ : ℕ => φ) e ((expandFixedFormula φ M).carrierNonempty none)
    ((expandFixedFormula φ N).carrierNonempty none)

/-- An elementary embedding commutes with evaluating a real term code. -/
theorem embed_realizeTermCode (e : ElementaryEmbedding M N)
    {s : Option L.SortType} (t : TermCode φ Δ s) :
    embedFixedFormula φ M e s (realizeTermCode φ M a t) =
      realizeTermCode φ N (e.toEmbedding.mapAssignment a) t := by
  cases s with
  | some r => exact e.toEmbedding.realize_term t a
  | none =>
    change (finiteFormulaCode φ M (fun i => (t i).realize M a)).embed e =
      finiteFormulaCode φ N (fun i => (t i).realize N (e.toEmbedding.mapAssignment a))
    rw [embed_finiteFormulaCode]
    exact congrArg (finiteFormulaCode φ N) (funext fun i => e.toEmbedding.realize_term (t i) a)

/-- The map on expanded assignments commutes with interpreting finite real term codes. -/
theorem embedFixedFormula_mapAssignment_realizeCodeSubstitution (e : ElementaryEmbedding M N)
    (σ : CodeSubstitution φ Ξ Δ) :
    (embedFixedFormula φ M e).mapAssignment (realizeCodeSubstitution φ M a σ) =
      realizeCodeSubstitution φ N (e.toEmbedding.mapAssignment a) σ := by
  funext i
  exact embed_realizeTermCode φ M a e (σ (.ofIndex i))

private def realizeBinderAssignments (Ξ : Context (signature (fun _ : ℕ => φ)) k)
    (c : ∀ i, M.Assignment (binderDomain φ (Ξ i))) : (expandFixedFormula φ M).Assignment Ξ :=
  fun i => realizeBinderCode φ M (Ξ i) (c i)

private theorem denseRange_realizeBinderAssignments :
    DenseRange (realizeBinderAssignments φ M Ξ) := by
  apply DenseRange.piMap
  intro i
  cases h : Ξ i with
  | none => exact denseRange_finiteFormulaCode φ M
  | some r =>
    apply Function.Surjective.denseRange
    exact fun x => ⟨fun _ => x, rfl⟩

private theorem exists_realizeBinderAssignments :
    {k : ℕ} → (Ξ : Context (signature (fun _ : ℕ => φ)) k) →
    ∀ c : (∀ i, M.Assignment (binderDomain φ (Ξ i))),
      ∃ (p : ℕ) (Θ : Context L p) (σ : CodeSubstitution φ Ξ Θ) (b : M.Assignment Θ),
        realizeCodeSubstitution φ M b σ = realizeBinderAssignments φ M Ξ c
  | 0, Ξ => by
    intro c
    refine ⟨0, Context.empty L, (fun v => nomatch v), (fun i => Fin.elim0 i), ?_⟩
    funext i
    exact Fin.elim0 i
  | k + 1, Ξ => by
    let head := Ξ 0
    let tail : Context (signature (fun _ : ℕ => φ)) k := fun i => Ξ i.succ
    have hΞ : Context.cons (L := signature (fun _ : ℕ => φ)) head tail = Ξ := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [← hΞ]
    intro c
    obtain ⟨p, Θ, σ, b, hb⟩ :=
      exists_realizeBinderAssignments tail (fun i => c i.succ)
    refine ⟨_, _, liftCodeSubstitution φ head σ,
      Context.prependSortsAssignment M (binderDomain φ head) (c 0) Θ b, ?_⟩
    rw [realize_liftCodeSubstitution, hb]
    funext i
    cases i using Fin.cases <;> rfl

/-- A real elementary embedding remains elementary after adjoining the
completed parameter sort for a fixed formula. -/
theorem embedFixedFormula_isElementary (e : ElementaryEmbedding M N) :
    (embedFixedFormula φ M e).IsElementary := by
  intro k Ξ f b
  have hleft : Continuous (f.realize (expandFixedFormula φ M)) :=
    (f.realize_uniformContinuous (expandFixedFormula φ M)).continuous
  have hright : Continuous (f.realize (expandFixedFormula φ N) ∘
      (embedFixedFormula φ M e).mapAssignment) :=
    (f.realize_uniformContinuous (expandFixedFormula φ N)).continuous.comp
      (embedFixedFormula φ M e).mapAssignment_continuous
  apply congrFun ((denseRange_realizeBinderAssignments (Ξ := Ξ) φ M).equalizer hleft hright ?_) b
  funext c
  obtain ⟨p, Θ, σ, a, ha⟩ := exists_realizeBinderAssignments φ M Ξ c
  simp only [Function.comp_apply, ← ha, embedFixedFormula_mapAssignment_realizeCodeSubstitution,
    ← realize_translateFormula]
  exact e.map_formula (translateFormula φ σ f) a

/-- The elementary embedding of fixed-formula expansions induced by a real
elementary embedding. -/
def elementaryEmbedFixedFormula (e : ElementaryEmbedding M N) :
    ElementaryEmbedding (expandFixedFormula φ M) (expandFixedFormula φ N) where
  toEmbedding := embedFixedFormula φ M e
  map_formula := embedFixedFormula_isElementary φ M e

end

end ContinuousLogic.PredicateParameterExpansion
