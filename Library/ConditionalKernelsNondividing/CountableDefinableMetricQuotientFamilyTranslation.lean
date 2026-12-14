import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamily
import ConditionalKernelsNondividing.CountableDefinableMetricQuotientTranslation

/-! Approximate real translation and elementarity for simultaneous countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open Filter
open CountableDefinableMetricQuotient (Tuple prefixContext truncate extendPrefix
  truncate_extendPrefix profileCode denseRange_profileCode prefixFormula prefixEvaluation mapTuple
  formulaOnTermBlocks realize_formulaOnTermBlocks dist_prefixFormula_prefixEvaluation_le)
open scoped NNReal Topology

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {k m : ℕ} {Ξ : Context (signature F) k} {Δ : Context L m}

/-- A full code is a real element or a countable tuple coding a quotient point. -/
def ValueCode (F : Schema L ι) (M : Prestructure.{u, v, w, x} L) : L.SortType ⊕ ι → Type x
  | .inl s => M.Carrier s
  | .inr i => Tuple (F.domain i) M

/-- The length of the real code used for a variable at this stage. -/
abbrev codeArity (stage : ℕ) : L.SortType ⊕ ι → ℕ
  | .inl _ => 1
  | .inr i => (F.distances i).arity stage

/-- The real context of a code at the given stage. -/
abbrev codeContext (stage : ℕ) : (s : L.SortType ⊕ ι) → Context L (codeArity F stage s)
  | .inl r => fun _ => r
  | .inr i => prefixContext (F.domain i) ((F.distances i).arity stage)

variable {M : Prestructure.{u, v, w, x} L}

private def firstCoordinate : Fin 1 := 0

/-- Read the finite part of a full code needed at this stage. -/
def truncateCode (stage : ℕ) : {s : L.SortType ⊕ ι} → ValueCode F M s → M.Assignment (codeContext F stage s)
  | .inl _, a => fun _ => a
  | .inr i, a => truncate ((F.distances i).arity stage) a

/-- Enumerate the real coordinates of a code, repeating a real element at every index. -/
def codeCoordinate : {s : L.SortType ⊕ ι} → ValueCode F M s → ℕ → Σ r, M.Carrier r
  | .inl r, p, _ => ⟨r, p⟩
  | .inr i, c, j => ⟨F.domain i j, c j⟩

/-- All real coordinates of a code belong to the indicated parameter set. -/
def CodeIn (A : ∀ r, Set (M.Carrier r)) {s : L.SortType ⊕ ι} (c : ValueCode F M s) : Prop :=
  ∀ j, (codeCoordinate F c j).2 ∈ A (codeCoordinate F c j).1

private theorem truncateCode_mem (A : ∀ r, Set (M.Carrier r)) {s : L.SortType ⊕ ι}
    (c : ValueCode F M s) (hc : CodeIn F A c) (stage : ℕ) (j : Fin (codeArity F stage s)) :
    truncateCode F stage c j ∈ A (codeContext F stage s j) := by
  cases s with
  | inl r => exact hc 0
  | inr i => exact hc j.val

private def extendCode (stage : ℕ) : {s : L.SortType ⊕ ι} →
    M.Assignment (codeContext F stage s) → ValueCode F M s
  | .inl _, a => a firstCoordinate
  | .inr _, a => extendPrefix a

@[simp]
private theorem truncateCode_extendCode (stage : ℕ) {s : L.SortType ⊕ ι}
    (a : M.Assignment (codeContext F stage s)) : truncateCode F stage (extendCode F stage a) = a := by
  cases s with
  | inl r =>
    funext i
    have hi : i = firstCoordinate := Subsingleton.elim _ _
    subst i
    rfl
  | inr i => exact truncate_extendPrefix a

private theorem surjective_truncateCode (stage : ℕ) (s : L.SortType ⊕ ι) :
    Function.Surjective (truncateCode F (M := M) stage (s := s)) :=
  fun a => ⟨extendCode F stage a, truncateCode_extendCode F stage a⟩

instance valueCodeNonempty (s : L.SortType ⊕ ι) : Nonempty (ValueCode F M s) :=
  match s with
  | .inl r => M.carrierNonempty r
  | .inr i => ⟨fun j => Classical.choice (M.carrierNonempty (F.domain i j))⟩

/-- A tuple of real terms representing the finite part of an expanded term's code. -/
abbrev TermCode (stage : ℕ) (Δ : Context L m) (s : L.SortType ⊕ ι) :=
  ∀ i, Term L Δ (codeContext F stage s i)

/-- A choice of term code for every free variable, with the code context of its own sort. -/
abbrev CodeSubstitution (stage : ℕ) (Ξ : Context (signature F) k) (Δ : Context L m) :=
  ∀ {s : L.SortType ⊕ ι}, @Context.Variable (signature F) k Ξ s → TermCode F stage Δ s

/-- Translate an expanded term into the real terms for its code at one stage. -/
def translateTerm (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ) :
    {s : L.SortType ⊕ ι} → Term (signature F) Ξ s → TermCode F stage Δ s
  | _, .variable v => σ v
  | _, .func (.real f) args => fun _ => .func f (fun j => translateTerm stage σ (args j) firstCoordinate)

/-- A real assignment realizes the finite parts of a given choice of full codes. -/
def Matches (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ)
    (c : ∀ j, ValueCode F M (Ξ j)) : Prop :=
  ∀ j, (fun i => (σ (.ofIndex j) i).realize M a) = truncateCode F stage (c j)

private def evaluateTermCode (c : ∀ j, ValueCode F M (Ξ j)) :
    {s : L.SortType ⊕ ι} → Term (signature F) Ξ s → ValueCode F M s
  | _, .variable v => v.lookup c
  | _, .func (.real f) args => M.functionInterpretation f (fun j => evaluateTermCode c (args j))

private theorem realize_translateTerm_prefix (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ)
    (c : ∀ j, ValueCode F M (Ξ j)) (hc : Matches F stage σ a c)
    {s : L.SortType ⊕ ι} (t : Term (signature F) Ξ s) :
    (fun i => (translateTerm F stage σ t i).realize M a) = truncateCode F stage (evaluateTermCode F c t) := by
  refine Term.rec (motive := fun s t =>
    (fun i => (translateTerm F stage σ (s := s) t i).realize M a) = truncateCode F stage (evaluateTermCode F c t))
    ?_ ?_ t
  · intro s v
    cases v with
    | ofIndex j => exact hc j
  · intro p domain codomain f args ih
    cases f with
    | real f =>
      funext i
      exact congrArg (M.functionInterpretation f) (funext fun j => congrFun (ih j) firstCoordinate)

variable (δ : Distances F M) (h : Approximates F δ)

/-- A full code represents its value in the expanded sort. -/
def realizeValueCode : {s : L.SortType ⊕ ι} → ValueCode F M s → (expand F δ h).Carrier s
  | .inl _, a => a
  | .inr i, a => profileCode M (δ i) a

/-- Realize all the full codes as an expanded assignment. -/
def realizeCodes (c : ∀ j, ValueCode F M (Ξ j)) : (expand F δ h).Assignment Ξ :=
  fun j => realizeValueCode F δ h (c j)

private theorem realizeCodes_cons {s : L.SortType ⊕ ι} (d : ValueCode F M s)
    (c : ∀ j, ValueCode F M (Ξ j)) :
    realizeCodes F δ h (Ξ := Context.cons (L := signature F) s Ξ)
        (Fin.cons (α := fun j => ValueCode F M (Context.cons (L := signature F) s Ξ j)) d c) =
      Fin.cons (α := fun j => (expand F δ h).Carrier (Context.cons (L := signature F) s Ξ j))
        (realizeValueCode F δ h d) (realizeCodes F δ h c) := by
  funext j
  cases j using Fin.cases <;> rfl

private theorem realizeTerm_evaluateTermCode (c : ∀ j, ValueCode F M (Ξ j))
    {s : L.SortType ⊕ ι} (t : Term (signature F) Ξ s) :
    t.realize (expand F δ h) (realizeCodes F δ h c) =
      realizeValueCode F δ h (evaluateTermCode F c t) := by
  refine Term.rec (motive := fun s t =>
    t.realize (expand F δ h) (realizeCodes F δ h c) =
      realizeValueCode F δ h (evaluateTermCode F c (s := s) t)) ?_ ?_ t
  · intro s v
    cases v
    rfl
  · intro p domain codomain f args ih
    cases f with
    | real f => exact congrArg (M.functionInterpretation f) (funext ih)

private def translateDistance (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ) :
    {s : L.SortType ⊕ ι} →
    Term (signature F) Ξ s → Term (signature F) Ξ s → Formula L Δ
  | .inl _, t, u => .distance (translateTerm F stage σ t 0) (translateTerm F stage σ u 0)
  | .inr i, t, u => formulaOnTermBlocks ((F.distances i).formulas stage) (translateTerm F stage σ t) (translateTerm F stage σ u)

private theorem normalizedDistance_profileCode (hδ : IsPseudometric F δ) (i : ι) (a b : Tuple (F.domain i) M) :
    normalizedDistance (expand F δ h) (.inr i) (profileCode M (δ i) a) (profileCode M (δ i) b) = δ i a b := by
  apply Subtype.ext
  rw [normalizedDistance_coe]
  change ((nndist (profileCode M (δ i) a) (profileCode M (δ i) b) / 1 : ℝ≥0) : ℝ) = _
  rw [div_one]
  exact (hδ i).isometry_profileCode.dist_eq a b

private theorem dist_translateDistance_le (hδ : IsPseudometric F δ) (stage : ℕ)
    (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ) (c : ∀ j, ValueCode F M (Ξ j))
    (hc : Matches F stage σ a c) {s : L.SortType ⊕ ι} (t u : Term (signature F) Ξ s) :
    dist ((translateDistance F stage σ t u).realize M a)
      ((Formula.distance t u).realize (expand F δ h) (realizeCodes F δ h c)) ≤
      predicateApproximationError stage := by
  simp only [Formula.realize, realizeTerm_evaluateTermCode]
  cases s with
  | inl r =>
    simp only [translateDistance, Formula.realize]
    rw [congrFun (realize_translateTerm_prefix F stage σ a c hc t) 0,
      congrFun (realize_translateTerm_prefix F stage σ a c hc u) 0]
    change dist (normalizedDistance M r (evaluateTermCode F c t) (evaluateTermCode F c u)) _ ≤ _
    rw [show normalizedDistance (expand F δ h) (.inl r)
      (realizeValueCode F δ h (evaluateTermCode F c t)) (realizeValueCode F δ h (evaluateTermCode F c u)) =
        normalizedDistance M r (evaluateTermCode F c t) (evaluateTermCode F c u) from rfl, dist_self]
    exact (predicateApproximationError_pos stage).le
  | inr i =>
    have ht : (fun j : Fin ((F.distances i).arity stage) => (translateTerm F stage σ t j).realize M a) =
        truncate ((F.distances i).arity stage) (evaluateTermCode F c t) := realize_translateTerm_prefix F stage σ a c hc t
    have hu : (fun j : Fin ((F.distances i).arity stage) => (translateTerm F stage σ u j).realize M a) =
        truncate ((F.distances i).arity stage) (evaluateTermCode F c u) := realize_translateTerm_prefix F stage σ a c hc u
    rw [translateDistance, realize_formulaOnTermBlocks, ht, hu]
    change dist _ (normalizedDistance (expand F δ h) (.inr i)
      (profileCode M (δ i) (evaluateTermCode F c t)) (profileCode M (δ i) (evaluateTermCode F c u))) ≤ _
    rw [normalizedDistance_profileCode F δ h hδ i]
    exact h i stage _ _

private def translatePredicate (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ) :
    {p : ℕ} → {domain : Context (signature F) p} → (signature F).Predicate domain →
    (∀ j, Term (signature F) Ξ (domain j)) → Formula L Δ
  | _, _, .real r, args => .predicate r (fun j => translateTerm F stage σ (args j) firstCoordinate)
  | _, _, .evaluate i n, args => formulaOnTermBlocks (prefixFormula n ((F.distances i).formulas stage))
    (translateTerm F stage σ (args 0)) (fun j => translateTerm F stage σ (args j.succ) firstCoordinate)

private theorem dist_translatePredicate_le (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ)
    (a : M.Assignment Δ) (c : ∀ j, ValueCode F M (Ξ j)) (hc : Matches F stage σ a c)
    {p : ℕ} {domain : Context (signature F) p} (r : (signature F).Predicate domain)
    (args : ∀ j, Term (signature F) Ξ (domain j)) :
    dist ((translatePredicate F stage σ r args).realize M a)
      ((Formula.predicate r args).realize (expand F δ h) (realizeCodes F δ h c)) ≤
      predicateApproximationError stage := by
  simp only [Formula.realize, realizeTerm_evaluateTermCode]
  cases r with
  | real r =>
    simp only [translatePredicate, Formula.realize]
    have hr := funext fun j => congrFun (realize_translateTerm_prefix F stage σ a c hc (args j)) firstCoordinate
    exact (dist_eq_zero.mpr (congrArg (M.predicateInterpretation r) hr)).le.trans
      (predicateApproximationError_pos stage).le
  | evaluate i n =>
    have ht : (fun j : Fin ((F.distances i).arity stage) => (translateTerm F stage σ (args 0) j).realize M a) =
        truncate ((F.distances i).arity stage) (evaluateTermCode F c (args 0)) :=
      realize_translateTerm_prefix F stage σ a c hc (args 0)
    rw [translatePredicate, realize_formulaOnTermBlocks]
    have hr := funext fun j : Fin n =>
      congrFun (realize_translateTerm_prefix F stage σ a c hc (args j.succ)) firstCoordinate
    have he := congrArg ((prefixFormula n ((F.distances i).formulas stage)).realize M)
      (congrArg₂ (fun p q => Context.prependSortsAssignment M (prefixContext (F.domain i) ((F.distances i).arity stage)) p
        (prefixContext (F.domain i) n) q) ht hr)
    calc
      _ = _ := congrArg (fun v => dist v (prefixEvaluation (profileCode M (δ i) (evaluateTermCode F c (args 0)))
        (fun j => evaluateTermCode F c (args j.succ)))) he
      _ ≤ _ := dist_prefixFormula_prefixEvaluation_le (F.distances i) (h i) stage (evaluateTermCode F c (args 0))
        (fun j => evaluateTermCode F c (args j.succ))

private def liftCodeSubstitution (stage : ℕ) (s : L.SortType ⊕ ι) (σ : CodeSubstitution F stage Ξ Δ) :
    CodeSubstitution F stage (Context.cons s Ξ) (Context.prepend (Context.sorts (codeContext F stage s)) Δ) :=
  fun v =>
    match v with
    | .ofIndex j =>
      Fin.cases (fun i => .variable ((Context.Variable.ofIndex (Γ := codeContext F stage s) i).inSortsPrepend))
        (fun j i => (σ (.ofIndex j) i).rename (fun v => v.prependSuffix (Context.sorts (codeContext F stage s)))) j

private theorem matches_liftCodeSubstitution (stage : ℕ) (s : L.SortType ⊕ ι)
    (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ) (c : ∀ j, ValueCode F M (Ξ j))
    (hc : Matches F stage σ a c) (d : ValueCode F M s) :
    Matches F stage (liftCodeSubstitution F stage s σ)
      (Context.prependSortsAssignment M (codeContext F stage s) (truncateCode F stage d) Δ a)
      (Fin.cons d c) := by
  let head := codeContext F stage s
  let b := truncateCode F stage d
  intro j
  cases j using Fin.cases with
  | zero =>
    funext i
    exact (Term.realize_variable _ _ _).trans
      (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment M head b Δ a (.ofIndex i))
  | succ j =>
    funext i
    have ha : (fun j => ((Context.Variable.ofIndex (Γ := Δ) j).prependSuffix
        (Context.sorts head)).lookup (Context.prependSortsAssignment M head b Δ a)) = a :=
      funext fun j => Context.Variable.lookup_prependSuffix_prependSortsAssignment M head b Δ a (.ofIndex j)
    change ((σ (.ofIndex j) i).rename (fun v => v.prependSuffix (Context.sorts head))).realize M
      (Context.prependSortsAssignment M head b Δ a) = _
    rw [Term.realize_rename, ha]
    exact congrFun (hc j) i

/-- Translate a formula using the finite code contexts selected by its stage. -/
def translateFormula (stage : ℕ) {k m : ℕ} {Ξ : Context (signature F) k} {Δ : Context L m}
    (σ : CodeSubstitution F stage Ξ Δ) : Formula (signature F) Ξ → Formula L Δ
  | .distance t u => translateDistance F stage σ t u
  | .predicate r args => translatePredicate F stage σ r args
  | .constant r => .constant r
  | .connective gate children => .connective gate (fun j => translateFormula stage σ (children j))
  | .iSup s body => Formula.iSupList (Context.sorts (codeContext F stage s)) Δ
    (translateFormula stage (liftCodeSubstitution F stage s σ) body)
  | .iInf s body => (translateFormula stage (liftCodeSubstitution F stage s σ) body).iInfList
    (Context.sorts (codeContext F stage s)) Δ

/-- Tuple codes are dense in each completed carrier, and real elements code themselves. -/
theorem denseRange_realizeValueCode (s : L.SortType ⊕ ι) :
    DenseRange (realizeValueCode F δ h (s := s)) := by
  cases s with
  | inl r => exact Function.Surjective.denseRange fun x => ⟨x, rfl⟩
  | inr i => exact denseRange_profileCode M (δ i)

/-- Above a formula-dependent stage, the translations approximate its value uniformly
for all full codes and all real assignments representing their finite parts. -/
theorem eventually_dist_translateFormula_lt (hδ : IsPseudometric F δ)
    (f : Formula (signature F) Ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ stage in atTop, ∀ {m : ℕ} {Δ : Context L m}
      (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ) (c : ∀ j, ValueCode F M (Ξ j)),
      Matches F stage σ a c →
        dist ((translateFormula F stage σ f).realize M a)
          (f.realize (expand F δ h) (realizeCodes F δ h c)) < ε := by
  have herr : Tendsto predicateApproximationError atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  induction f generalizing ε with
  | distance t u =>
    filter_upwards [herr.eventually_lt_const hε] with stage hs m Δ σ a c hc
    exact (dist_translateDistance_le F δ h hδ stage σ a c hc t u).trans_lt hs
  | predicate r args =>
    filter_upwards [herr.eventually_lt_const hε] with stage hs m Δ σ a c hc
    exact (dist_translatePredicate_le F δ h stage σ a c hc r args).trans_lt hs
  | constant r =>
    exact Eventually.of_forall fun _ _ _ _ _ _ _ => by
      simpa only [translateFormula, Formula.realize, dist_self] using hε
  | connective gate children ih =>
    obtain ⟨η, hη, hgate⟩ := gate.exists_coordinatewise_tolerance hε
    filter_upwards [eventually_all.2 (fun j => ih j hη)] with stage hs m Δ σ a c hc
    simp only [translateFormula, Formula.realize]
    exact hgate _ _ (fun j => hs j σ a c hc)
  | iSup s body ih =>
    filter_upwards [ih (half_pos hε)] with stage hs m Δ σ a c hc
    rw [translateFormula, Formula.realize_iSupList,
      Formula.realize_iSup_of_denseRange _ _ (realizeValueCode F δ h (s := s))
        (denseRange_realizeValueCode F δ h s) body]
    rw [← (surjective_truncateCode F (M := M) stage s).iSup_comp]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply abs_coe_iSup_sub_coe_iSup_le
    intro d
    simpa only [realizeCodes_cons] using (hs (liftCodeSubstitution F stage s σ)
      (Context.prependSortsAssignment M (codeContext F stage s) (truncateCode F stage d) Δ a)
      (Fin.cons d c) (matches_liftCodeSubstitution F stage s σ a c hc d)).le
  | iInf s body ih =>
    filter_upwards [ih (half_pos hε)] with stage hs m Δ σ a c hc
    rw [translateFormula, Formula.realize_iInfList,
      Formula.realize_iInf_of_denseRange _ _ (realizeValueCode F δ h (s := s))
        (denseRange_realizeValueCode F δ h s) body]
    rw [← (surjective_truncateCode F (M := M) stage s).iInf_comp]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply abs_coe_iInf_sub_coe_iInf_le
    intro d
    simpa only [realizeCodes_cons] using (hs (liftCodeSubstitution F stage s σ)
      (Context.prependSortsAssignment M (codeContext F stage s) (truncateCode F stage d) Δ a)
      (Fin.cons d c) (matches_liftCodeSubstitution F stage s σ a c hc d)).le

private theorem prependSortsAssignment_mem (A : ∀ r, Set (M.Carrier r))
    {m : ℕ} {Δ : Context L m} (b : M.Assignment Δ) (hb : ∀ j, b j ∈ A (Δ j)) :
    {n : ℕ} → (D : Context L n) → (a : M.Assignment D) → (∀ j, a j ∈ A (D j)) →
      ∀ j, Context.prependSortsAssignment M D a Δ b j ∈ A (Context.prepend (Context.sorts D) Δ j)
  | 0, _, _, _, j => hb j
  | n + 1, D, a, ha, j => by
    cases j using Fin.cases with
    | zero => exact ha 0
    | succ j =>
      exact prependSortsAssignment_mem A b hb (fun i : Fin n => D i.succ)
        (fun i => a i.succ) (fun i => ha i.succ) j

/-- Finite stage codes can be matched using only real coordinates from the prescribed set. -/
theorem exists_matching_codes_in (stage : ℕ) (A : ∀ r, Set (M.Carrier r)) :
    {k : ℕ} → (Ξ : Context (signature F) k) → (c : ∀ j, ValueCode F M (Ξ j)) →
      (∀ j, CodeIn F A (c j)) →
      ∃ (m : ℕ) (Δ : Context L m) (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ),
        Matches F stage σ a c ∧ ∀ j, a j ∈ A (Δ j)
  | 0, Ξ, c, _ =>
    ⟨0, Context.empty L, (fun v => nomatch v), (fun j => Fin.elim0 j), (fun j => Fin.elim0 j), fun j => Fin.elim0 j⟩
  | k + 1, Ξ, c, hc => by
    let s := Ξ 0
    let tail : Context (signature F) k := fun j => Ξ j.succ
    have hΞ : Context.cons (L := signature F) s tail = Ξ := by
      funext j
      cases j using Fin.cases <;> rfl
    revert c hc
    rw [← hΞ]
    intro c hc
    obtain ⟨m, Δ, σ, a, htail, ha⟩ :=
      exists_matching_codes_in stage A tail (fun j => c j.succ) (fun j => hc j.succ)
    refine ⟨_, _, liftCodeSubstitution F stage s σ,
      Context.prependSortsAssignment M (codeContext F stage s) (truncateCode F stage (c 0)) Δ a, ?_, ?_⟩
    · simpa only [← Fin.tail_def, Fin.cons_self_tail] using
        matches_liftCodeSubstitution F stage s σ a (fun j => c j.succ) htail (c 0)
    · exact prependSortsAssignment_mem A a ha (codeContext F stage s) (truncateCode F stage (c 0))
        (truncateCode_mem F A (c 0) (hc 0) stage)

/-- A finite list of full codes can be represented at each stage in one finite real context. -/
theorem exists_matching_codes (stage : ℕ) {k : ℕ} (Ξ : Context (signature F) k)
    (c : ∀ j, ValueCode F M (Ξ j)) :
    ∃ (m : ℕ) (Δ : Context L m) (σ : CodeSubstitution F stage Ξ Δ) (a : M.Assignment Δ),
      Matches F stage σ a c := by
  obtain ⟨m, Δ, σ, a, ha, _⟩ :=
    exists_matching_codes_in F stage (fun r => Set.univ : ∀ r, Set (M.Carrier r)) Ξ c
      (fun _ _ => Set.mem_univ _)
  exact ⟨m, Δ, σ, a, ha⟩

variable {N : Prestructure.{u, v, w, y} L} (e : ElementaryEmbedding M N)

/-- Transport a real value or a full countable tuple code coordinatewise. -/
def mapValueCode : {s : L.SortType ⊕ ι} → ValueCode F M s → ValueCode F N s
  | .inl r, a => e r a
  | .inr _, a => mapTuple e.toEmbedding a

private theorem truncateCode_mapValueCode (stage : ℕ) {s : L.SortType ⊕ ι} (c : ValueCode F M s) :
    truncateCode F stage (mapValueCode F e c) = e.toEmbedding.mapAssignment (truncateCode F stage c) := by
  cases s <;> rfl

theorem matches_mapAssignment (stage : ℕ) (σ : CodeSubstitution F stage Ξ Δ)
    (a : M.Assignment Δ) (c : ∀ j, ValueCode F M (Ξ j)) (hc : Matches F stage σ a c) :
    Matches F stage σ (e.toEmbedding.mapAssignment a) (fun j => mapValueCode F e (c j)) := by
  intro j
  rw [truncateCode_mapValueCode, ← hc j]
  funext i
  exact (e.toEmbedding.realize_term (σ (.ofIndex j) i) a).symm

variable (hδ : IsPseudometric F δ)

private theorem embed_mapAssignment_realizeCodes (c : ∀ j, ValueCode F M (Ξ j)) :
    (embed F δ h hδ e).mapAssignment (realizeCodes F δ h c) =
      realizeCodes F (extendDistances F δ h e) (h.extend e) (fun j => mapValueCode F e (c j)) := by
  funext j
  let E := embed F δ h hδ e
  change E (Ξ j) (realizeValueCode F δ h (c j)) =
    realizeValueCode F (extendDistances F δ h e) (h.extend e) (mapValueCode F e (c j))
  have he {s : L.SortType ⊕ ι} (a : ValueCode F M s) :
      E s (realizeValueCode F δ h a) =
        realizeValueCode F (extendDistances F δ h e) (h.extend e) (mapValueCode F e a) := by
    cases s with
    | inl r => rfl
    | inr i => exact embed_profileCode F δ h hδ e i a
  exact he (c j)

theorem denseRange_realizeCodes : DenseRange (realizeCodes (Ξ := Ξ) F δ h) :=
  DenseRange.piMap fun j => denseRange_realizeValueCode F δ h (Ξ j)

/-- Real elementary embeddings preserve all formulas after adjoining the family of countable quotient sorts. -/
theorem embed_isElementary : (embed F δ h hδ e).IsElementary := by
  intro k Ξ f a
  let M' := expand F δ h
  let N' := expand F (extendDistances F δ h e) (h.extend e)
  let E := embed F δ h hδ e
  have hleft : Continuous (f.realize M') := (f.realize_uniformContinuous M').continuous
  have hright : Continuous (f.realize N' ∘ E.mapAssignment) :=
    (f.realize_uniformContinuous N').continuous.comp E.mapAssignment_continuous
  apply congrFun ((denseRange_realizeCodes (Ξ := Ξ) F δ h).equalizer hleft hright ?_) a
  funext c
  simp only [Function.comp_apply, E, embed_mapAssignment_realizeCodes]
  let p := f.realize M' (realizeCodes F δ h c)
  let q := f.realize N'
    (realizeCodes F (extendDistances F δ h e) (h.extend e) (fun j => mapValueCode F e (c j)))
  change p = q
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  by_contra! hpos
  let ε := dist p q / 2
  have hε : 0 < ε := half_pos hpos
  obtain ⟨stage, ht, hu⟩ := ((eventually_dist_translateFormula_lt F δ h hδ f hε).and
    (eventually_dist_translateFormula_lt F (extendDistances F δ h e) (h.extend e)
      (hδ.extend h e) f hε)).exists
  obtain ⟨m, Δ, σ, b, hb⟩ := exists_matching_codes F stage Ξ c
  let r := (translateFormula F stage σ f).realize M b
  let s := (translateFormula F stage σ f).realize N (e.toEmbedding.mapAssignment b)
  have hr : r = s := e.map_formula _ _
  have hp : dist r p < ε := ht σ b c hb
  have hq : dist s q < ε :=
    hu σ (e.toEmbedding.mapAssignment b) (fun j => mapValueCode F e (c j)) (matches_mapAssignment F e stage σ b c hb)
  apply lt_irrefl (dist p q)
  calc
    _ ≤ dist p r + dist r q := dist_triangle _ _ _
    _ = dist r p + dist s q := by rw [dist_comm p r, hr]
    _ < ε + ε := add_lt_add hp hq
    _ = _ := add_halves _

/-- The elementary lift of a real elementary embedding to the simultaneous countable quotient expansions. -/
def elementaryEmbed : ElementaryEmbedding (expand F δ h)
    (expand F (extendDistances F δ h e) (h.extend e)) where
  toEmbedding := embed F δ h hδ e
  map_formula := embed_isElementary F δ h e hδ

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
