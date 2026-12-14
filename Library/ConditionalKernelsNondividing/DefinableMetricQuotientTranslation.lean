import ConditionalKernelsNondividing.DefinableMetricQuotientExpansion

/-! Approximate translation of quotient formulas on real tuple codes. -/

namespace ContinuousLogic.DefinableMetricQuotient

open Filter
open scoped NNReal Topology UniformConvergence

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  (φ : ℕ → Formula L (Context.double Γ))

/-- The common evaluation signature for the chosen sequence of approximating formulas. -/
abbrev quotientSignature := PredicateParameterExpansion.signature (evaluationFormulas φ)

variable {k m : ℕ} {Ξ : Context (quotientSignature φ) k} {Δ : Context L m}

/-- A term code is a real term for a real sort, or a tuple of real terms for the quotient. -/
def QuotientTermCode (Γ : Context L n) (Δ : Context L m) : Option L.SortType → Type (max u v)
  | some s => Term L Δ s
  | none => ∀ i, Term L Δ (Γ i)

/-- Assign real term codes to the variables of an expanded context. -/
abbrev QuotientCodeSubstitution (Ξ : Context (quotientSignature φ) k) (Δ : Context L m) :=
  ∀ {s : Option L.SortType}, @Context.Variable (quotientSignature φ) k Ξ s → QuotientTermCode Γ Δ s

/-- Translate expanded terms to the real syntax which represents their values. -/
def translateQuotientTerm (σ : QuotientCodeSubstitution φ Ξ Δ) :
    {s : Option L.SortType} → Term (quotientSignature φ) Ξ s → QuotientTermCode Γ Δ s
  | _, .variable v => σ v
  | _, .func (.real f) args => .func f (fun i => translateQuotientTerm σ (args i))

variable {M : Prestructure.{u, v, w, x} L} (δ : DefinableDistance (Γ := Γ) M) (h : Approximates φ δ)

/-- Interpret a real term code as a value in its expanded sort. -/
def realizeQuotientTermCode (a : M.Assignment Δ) :
    {s : Option L.SortType} → QuotientTermCode Γ Δ s → (expandQuotient φ δ h).Carrier s
  | some _, t => t.realize M a
  | none, ts => profileCode M δ (fun i => (ts i).realize M a)

/-- The expanded assignment given by a substitution of real term codes. -/
def realizeQuotientCodeSubstitution (a : M.Assignment Δ) (σ : QuotientCodeSubstitution φ Ξ Δ) :
    (expandQuotient φ δ h).Assignment Ξ :=
  fun i => realizeQuotientTermCode φ δ h a (σ (.ofIndex i))

theorem realize_translateQuotientTerm (a : M.Assignment Δ) (σ : QuotientCodeSubstitution φ Ξ Δ)
    {s : Option L.SortType} (t : Term (quotientSignature φ) Ξ s) :
    t.realize (expandQuotient φ δ h) (realizeQuotientCodeSubstitution φ δ h a σ) =
      realizeQuotientTermCode φ δ h a (translateQuotientTerm φ σ t) := by
  refine Term.rec (motive := fun s t =>
    t.realize (expandQuotient φ δ h) (realizeQuotientCodeSubstitution φ δ h a σ) =
      realizeQuotientTermCode φ δ h a (translateQuotientTerm φ σ (s := s) t)) ?_ ?_ t
  · intro s v
    cases v
    rfl
  · intro p domain codomain f args ih
    cases f with
    | real f => exact congrArg (M.functionInterpretation f) (funext ih)

private def prependTerms (Δ : Context L m) :
    {p : ℕ} → (head : Context L p) → (∀ i, Term L Δ (head i)) →
    {q : ℕ} → (tail : Context L q) → (∀ i, Term L Δ (tail i)) →
    ∀ i, Term L Δ (Context.prepend (Context.sorts head) tail i)
  | 0, _, _, _, _, ts => ts
  | p + 1, head, ts, _, tail, us =>
    Fin.cons (ts 0) (prependTerms Δ (fun i : Fin p => head i.succ) (fun i => ts i.succ) tail us)

private theorem realize_prependTerms (a : M.Assignment Δ) :
    {p : ℕ} → (head : Context L p) → (ts : ∀ i, Term L Δ (head i)) →
    {q : ℕ} → (tail : Context L q) → (us : ∀ i, Term L Δ (tail i)) →
    (fun i => (prependTerms Δ head ts tail us i).realize M a) =
      Context.prependSortsAssignment M head (fun i => (ts i).realize M a)
        tail (fun i => (us i).realize M a)
  | 0, _, _, _, _, _ => rfl
  | p + 1, head, ts, _, tail, us => by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrFun (realize_prependTerms a (fun j : Fin p => head j.succ)
        (fun j => ts j.succ) tail us) i

/-- Substitute two real tuples of terms into a formula in a doubled context. -/
def binaryFormulaOnTerms (f : Formula L (Context.double Γ))
    (ts us : ∀ i, Term L Δ (Γ i)) : Formula L Δ :=
  f.substitute (fun v => v.lookup (prependTerms Δ Γ ts Γ us))

theorem realize_binaryFormulaOnTerms (a : M.Assignment Δ)
    (f : Formula L (Context.double Γ)) (ts us : ∀ i, Term L Δ (Γ i)) :
    (binaryFormulaOnTerms f ts us).realize M a =
      f.realize M (Context.doubleAssignment M Γ (fun i => (ts i).realize M a)
        (fun i => (us i).realize M a)) := by
  rw [binaryFormulaOnTerms, Formula.realize_substitute]
  exact congrArg (f.realize M) (realize_prependTerms a Γ ts Γ us)

private def translateDistance (stage : ℕ) (σ : QuotientCodeSubstitution φ Ξ Δ) :
    {s : Option L.SortType} →
    Term (quotientSignature φ) Ξ s → Term (quotientSignature φ) Ξ s → Formula L Δ
  | some _, t, u => .distance (translateQuotientTerm φ σ t) (translateQuotientTerm φ σ u)
  | none, t, u =>
    binaryFormulaOnTerms (φ stage) (translateQuotientTerm φ σ t) (translateQuotientTerm φ σ u)

/-- A distance atom between two coded tuples has the value of the defining pseudometric. -/
theorem normalizedDistance_profileCode (hδ : IsPseudometric M δ) (a b : M.Assignment Γ) :
    normalizedDistance (expandQuotient φ δ h) none (profileCode M δ a) (profileCode M δ b) =
      distanceValue M δ a b := by
  apply Subtype.ext
  rw [normalizedDistance_coe]
  change ((nndist (profileCode M δ a) (profileCode M δ b) / 1 : ℝ≥0) : ℝ) = _
  rw [div_one]
  exact hδ.isometry_profileCode.dist_eq a b

private theorem dist_translateDistance_le (hδ : IsPseudometric M δ) (a : M.Assignment Δ)
    (stage : ℕ) (σ : QuotientCodeSubstitution φ Ξ Δ)
    {s : Option L.SortType} (t u : Term (quotientSignature φ) Ξ s) :
    dist ((translateDistance φ stage σ t u).realize M a)
      ((Formula.distance t u).realize (expandQuotient φ δ h)
        (realizeQuotientCodeSubstitution φ δ h a σ)) ≤ predicateApproximationError stage := by
  simp only [Formula.realize, realize_translateQuotientTerm]
  cases s with
  | some s =>
    rw [show (translateDistance φ stage σ t u).realize M a =
      normalizedDistance (expandQuotient φ δ h) (some s)
        (realizeQuotientTermCode φ δ h a (translateQuotientTerm φ σ t))
        (realizeQuotientTermCode φ δ h a (translateQuotientTerm φ σ u)) from rfl, dist_self]
    exact (predicateApproximationError_pos stage).le
  | none =>
    rw [translateDistance, realize_binaryFormulaOnTerms]
    change dist _ (normalizedDistance (expandQuotient φ δ h) none
      (profileCode M δ (fun j => (translateQuotientTerm φ σ t j).realize M a))
      (profileCode M δ (fun j => (translateQuotientTerm φ σ u j).realize M a))) ≤ _
    rw [normalizedDistance_profileCode φ δ h hδ]
    exact h stage _

private def translatePredicate (stage : ℕ) (σ : QuotientCodeSubstitution φ Ξ Δ) :
    {p : ℕ} → {domain : Context (quotientSignature φ) p} →
    (quotientSignature φ).Predicate domain →
    (∀ i, Term (quotientSignature φ) Ξ (domain i)) → Formula L Δ
  | _, _, .real r, args => .predicate r (fun i => translateQuotientTerm φ σ (args i))
  | _, _, .evaluate, args => binaryFormulaOnTerms (φ stage)
    (translateQuotientTerm φ σ (args 0)) (fun i => translateQuotientTerm φ σ (args i.succ))

private theorem dist_translatePredicate_le (a : M.Assignment Δ) (stage : ℕ)
    (σ : QuotientCodeSubstitution φ Ξ Δ)
    {p : ℕ} {domain : Context (quotientSignature φ) p} (r : (quotientSignature φ).Predicate domain)
    (args : ∀ i, Term (quotientSignature φ) Ξ (domain i)) :
    dist ((translatePredicate φ stage σ r args).realize M a)
      ((Formula.predicate r args).realize (expandQuotient φ δ h)
        (realizeQuotientCodeSubstitution φ δ h a σ)) ≤ predicateApproximationError stage := by
  simp only [Formula.realize, realize_translateQuotientTerm]
  cases r with
  | real r =>
    rw [show (translatePredicate φ stage σ (.real r) args).realize M a =
      M.predicateInterpretation r (fun i => (translateQuotientTerm φ σ (args i)).realize M a)
      from rfl]
    exact (dist_self _).le.trans (predicateApproximationError_pos stage).le
  | evaluate =>
    rw [translatePredicate, realize_binaryFormulaOnTerms]
    exact h stage _

private def binderArity : Option L.SortType → ℕ
  | some _ => 1
  | none => n

private def binderDomain (Γ : Context L n) : (s : Option L.SortType) → Context L (binderArity (n := n) s)
  | some r => fun _ => r
  | none => Γ

private def binderCode (Δ : Context L m) : (s : Option L.SortType) →
    QuotientTermCode Γ (Context.prepend (Context.sorts (binderDomain Γ s)) Δ) s
  | some r =>
    .variable ((Context.Variable.ofIndex (Γ := binderDomain Γ (some r)) (0 : Fin 1)).inSortsPrepend)
  | none => fun i => .variable
    ((Context.Variable.ofIndex (Γ := binderDomain Γ none) i).inSortsPrepend)

private def renameTermCode {p : ℕ} {Θ : Context L p} (ρ : Context.Renaming Δ Θ) :
    {s : Option L.SortType} → QuotientTermCode Γ Δ s → QuotientTermCode Γ Θ s
  | some _, t => t.rename ρ
  | none, ts => fun i => (ts i).rename ρ

private def liftCodeSubstitution (s : Option L.SortType) (σ : QuotientCodeSubstitution φ Ξ Δ) :
    QuotientCodeSubstitution φ (Context.cons s Ξ) (Context.prepend (Context.sorts (binderDomain Γ s)) Δ) :=
  fun v =>
    match v with
    | .ofIndex i =>
      Fin.cases (binderCode (Γ := Γ) Δ s)
        (fun j => renameTermCode (fun v => v.prependSuffix (Context.sorts (binderDomain Γ s)))
          (σ (.ofIndex j))) i

private def realizeBinderCode : (s : Option L.SortType) →
    M.Assignment (binderDomain Γ s) → (expandQuotient φ δ h).Carrier s
  | some _, c => c (0 : Fin 1)
  | none, c => profileCode M δ c

private theorem denseRange_realizeBinderCode (s : Option L.SortType) :
    DenseRange (realizeBinderCode φ δ h s) := by
  cases s with
  | some r => exact Function.Surjective.denseRange fun x => ⟨fun _ => x, rfl⟩
  | none => exact denseRange_profileCode M δ

private theorem realize_binderCode (a : M.Assignment Δ) (s : Option L.SortType)
    (c : M.Assignment (binderDomain Γ s)) :
    realizeQuotientTermCode φ δ h (Context.prependSortsAssignment M (binderDomain Γ s) c Δ a)
      (binderCode (Γ := Γ) Δ s) = realizeBinderCode φ δ h s c := by
  cases s with
  | some r =>
    simp only [binderCode, realizeQuotientTermCode, realizeBinderCode, Term.realize_variable]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M (binderDomain Γ (some r)) c Δ a (.ofIndex (0 : Fin 1))
  | none =>
    apply congrArg (profileCode M δ)
    funext i
    simp only [binderCode, Term.realize_variable]
    exact Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
      M (binderDomain Γ none) c Δ a (.ofIndex i)

private theorem realize_renameTermCode_prepend (a : M.Assignment Δ) {p : ℕ} (head : Context L p)
    (c : M.Assignment head) {s : Option L.SortType} (t : QuotientTermCode Γ Δ s) :
    realizeQuotientTermCode φ δ h (Context.prependSortsAssignment M head c Δ a)
      (renameTermCode (fun v => v.prependSuffix (Context.sorts head)) t) =
        realizeQuotientTermCode φ δ h a t := by
  have he : (fun i => ((Context.Variable.ofIndex (Γ := Δ) i).prependSuffix
      (Context.sorts head)).lookup (Context.prependSortsAssignment M head c Δ a)) = a :=
    funext fun i => Context.Variable.lookup_prependSuffix_prependSortsAssignment M head c Δ a (.ofIndex i)
  cases s <;> simp only [renameTermCode, realizeQuotientTermCode, Term.realize_rename, he]

private theorem realize_liftCodeSubstitution (a : M.Assignment Δ) (s : Option L.SortType)
    (σ : QuotientCodeSubstitution φ Ξ Δ) (c : M.Assignment (binderDomain Γ s)) :
    realizeQuotientCodeSubstitution φ δ h (Context.prependSortsAssignment M (binderDomain Γ s) c Δ a)
      (liftCodeSubstitution φ s σ) =
      Fin.cons (realizeBinderCode φ δ h s c) (realizeQuotientCodeSubstitution φ δ h a σ) := by
  funext i
  cases i using Fin.cases with
  | zero => exact realize_binderCode φ δ h a s c
  | succ i => exact realize_renameTermCode_prepend φ δ h a (binderDomain Γ s) c (σ (.ofIndex i))

/-- Approximate an expanded formula by a real formula on real term codes.
Each quotient quantifier is replaced by a finite real quantifier block. -/
def translateQuotientFormula (stage : ℕ) {k m : ℕ} {Ξ : Context (quotientSignature φ) k}
    {Δ : Context L m} (σ : QuotientCodeSubstitution φ Ξ Δ) : Formula (quotientSignature φ) Ξ → Formula L Δ
  | .distance t u => translateDistance φ stage σ t u
  | .predicate r args => translatePredicate φ stage σ r args
  | .constant r => .constant r
  | .connective gate children => .connective gate (fun i => translateQuotientFormula stage σ (children i))
  | .iSup s body => Formula.iSupList (Context.sorts (binderDomain Γ s)) Δ
    (translateQuotientFormula stage (liftCodeSubstitution φ s σ) body)
  | .iInf s body => (translateQuotientFormula stage (liftCodeSubstitution φ s σ) body).iInfList
    (Context.sorts (binderDomain Γ s)) Δ

/-- At sufficiently large stages the real translations approximate the quotient formula
uniformly on all realizations of the chosen term codes. -/
theorem eventually_dist_translateQuotientFormula_lt (hδ : IsPseudometric M δ)
    (σ : QuotientCodeSubstitution φ Ξ Δ) (f : Formula (quotientSignature φ) Ξ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ stage in atTop, ∀ a : M.Assignment Δ,
      dist ((translateQuotientFormula φ stage σ f).realize M a)
        (f.realize (expandQuotient φ δ h) (realizeQuotientCodeSubstitution φ δ h a σ)) < ε := by
  have herror : Tendsto predicateApproximationError atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  induction f generalizing m ε with
  | distance t u =>
    filter_upwards [herror.eventually_lt_const hε] with stage hs a
    exact (dist_translateDistance_le φ δ h hδ a stage σ t u).trans_lt hs
  | predicate r args =>
    filter_upwards [herror.eventually_lt_const hε] with stage hs a
    exact (dist_translatePredicate_le φ δ h a stage σ r args).trans_lt hs
  | constant r =>
    exact Eventually.of_forall fun _ _ => by simpa only [translateQuotientFormula, Formula.realize, dist_self] using hε
  | connective gate children ih =>
    obtain ⟨η, hη, hgate⟩ := gate.exists_coordinatewise_tolerance hε
    filter_upwards [eventually_all.2 (fun i => ih i σ hη)] with stage hs a
    simp only [translateQuotientFormula, Formula.realize]
    exact hgate _ _ (fun i => hs i a)
  | iSup s body ih =>
    filter_upwards [ih (liftCodeSubstitution φ s σ) (half_pos hε)] with stage hs a
    rw [translateQuotientFormula, Formula.realize_iSupList,
      Formula.realize_iSup_of_denseRange _ _ (realizeBinderCode φ δ h s)
        (denseRange_realizeBinderCode φ δ h s) body]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply abs_coe_iSup_sub_coe_iSup_le
    intro c
    rw [← realize_liftCodeSubstitution]
    exact (hs (Context.prependSortsAssignment M (binderDomain Γ s) c Δ a)).le
  | iInf s body ih =>
    filter_upwards [ih (liftCodeSubstitution φ s σ) (half_pos hε)] with stage hs a
    rw [translateQuotientFormula, Formula.realize_iInfList,
      Formula.realize_iInf_of_denseRange _ _ (realizeBinderCode φ δ h s)
        (denseRange_realizeBinderCode φ δ h s) body]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply abs_coe_iInf_sub_coe_iInf_le
    intro c
    rw [← realize_liftCodeSubstitution]
    exact (hs (Context.prependSortsAssignment M (binderDomain Γ s) c Δ a)).le

variable {N : Prestructure.{u, v, w, y} L} (hδ : IsPseudometric M δ) (e : ElementaryEmbedding M N)

include hδ in
/-- The stage evaluations converge to the expanded value at each coded assignment. -/
theorem tendsto_translateQuotientFormula (a : M.Assignment Δ)
    (σ : QuotientCodeSubstitution φ Ξ Δ) (f : Formula (quotientSignature φ) Ξ) :
    Tendsto (fun stage => (translateQuotientFormula φ stage σ f).realize M a) atTop
      (𝓝 (f.realize (expandQuotient φ δ h) (realizeQuotientCodeSubstitution φ δ h a σ))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  exact (eventually_dist_translateQuotientFormula_lt φ δ h hδ σ f hε).mono fun _ hs => hs a

private theorem embedQuotient_realizeTermCode (a : M.Assignment Δ)
    {s : Option L.SortType} (t : QuotientTermCode Γ Δ s) :
    embedQuotient φ δ h hδ e s (realizeQuotientTermCode φ δ h a t) =
      realizeQuotientTermCode φ (extendDistance δ e) (h.extend e) (e.toEmbedding.mapAssignment a) t := by
  cases s with
  | some r => exact e.toEmbedding.realize_term t a
  | none =>
    change embedQuotient φ δ h hδ e none (profileCode M δ (fun i => (t i).realize M a)) =
      profileCode N (extendDistance δ e) (fun i => (t i).realize N (e.toEmbedding.mapAssignment a))
    rw [embedQuotient_profileCode]
    exact congrArg (profileCode N (extendDistance δ e)) (funext fun i => e.toEmbedding.realize_term (t i) a)

private theorem embedQuotient_mapAssignment_realizeCodeSubstitution (a : M.Assignment Δ)
    (σ : QuotientCodeSubstitution φ Ξ Δ) :
    (embedQuotient φ δ h hδ e).mapAssignment (realizeQuotientCodeSubstitution φ δ h a σ) =
      realizeQuotientCodeSubstitution φ (extendDistance δ e) (h.extend e) (e.toEmbedding.mapAssignment a) σ := by
  funext i
  exact embedQuotient_realizeTermCode φ δ h hδ e a (σ (.ofIndex i))

private def realizeBinderAssignments (Ξ : Context (quotientSignature φ) k)
    (c : ∀ i, M.Assignment (binderDomain Γ (Ξ i))) : (expandQuotient φ δ h).Assignment Ξ :=
  fun i => realizeBinderCode φ δ h (Ξ i) (c i)

private theorem denseRange_realizeBinderAssignments :
    DenseRange (realizeBinderAssignments φ δ h Ξ) :=
  DenseRange.piMap fun i => denseRange_realizeBinderCode φ δ h (Ξ i)

private theorem exists_realizeBinderAssignments :
    {k : ℕ} → (Ξ : Context (quotientSignature φ) k) →
    ∀ c : (∀ i, M.Assignment (binderDomain Γ (Ξ i))),
      ∃ (p : ℕ) (Θ : Context L p) (σ : QuotientCodeSubstitution φ Ξ Θ) (a : M.Assignment Θ),
        realizeQuotientCodeSubstitution φ δ h a σ = realizeBinderAssignments φ δ h Ξ c
  | 0, Ξ => by
    intro c
    refine ⟨0, Context.empty L, (fun v => nomatch v), (fun i => Fin.elim0 i), ?_⟩
    funext i
    exact Fin.elim0 i
  | k + 1, Ξ => by
    let head := Ξ 0
    let tail : Context (quotientSignature φ) k := fun i => Ξ i.succ
    have hΞ : Context.cons (L := quotientSignature φ) head tail = Ξ := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [← hΞ]
    intro c
    obtain ⟨p, Θ, σ, a, ha⟩ := exists_realizeBinderAssignments tail (fun i => c i.succ)
    refine ⟨_, _, liftCodeSubstitution φ head σ,
      Context.prependSortsAssignment M (binderDomain Γ head) (c 0) Θ a, ?_⟩
    rw [realize_liftCodeSubstitution, ha]
    funext i
    cases i using Fin.cases <;> rfl

/-- Real elementary embeddings remain elementary after adjoining the completed quotient. -/
theorem embedQuotient_isElementary : (embedQuotient φ δ h hδ e).IsElementary := by
  intro k Ξ f a
  let M' := expandQuotient φ δ h
  let N' := expandQuotient φ (extendDistance δ e) (h.extend e)
  let e' := embedQuotient φ δ h hδ e
  have hleft : Continuous (f.realize M') := (f.realize_uniformContinuous M').continuous
  have hright : Continuous (f.realize N' ∘ e'.mapAssignment) :=
    (f.realize_uniformContinuous N').continuous.comp e'.mapAssignment_continuous
  apply congrFun ((denseRange_realizeBinderAssignments (Ξ := Ξ) φ δ h).equalizer hleft hright ?_) a
  funext c
  obtain ⟨p, Θ, σ, b, hb⟩ := exists_realizeBinderAssignments φ δ h Ξ c
  simp only [Function.comp_apply, ← hb, e', embedQuotient_mapAssignment_realizeCodeSubstitution]
  exact tendsto_nhds_unique (tendsto_translateQuotientFormula φ δ h hδ b σ f)
    ((tendsto_translateQuotientFormula φ (extendDistance δ e) (h.extend e) (hδ.extend e)
      (e.toEmbedding.mapAssignment b) σ f).congr
        (fun stage => (e.map_formula (translateQuotientFormula φ stage σ f) b).symm))

/-- The elementary lift to the completed quotient expansions. -/
def elementaryEmbedQuotient :
    ElementaryEmbedding (expandQuotient φ δ h) (expandQuotient φ (extendDistance δ e) (h.extend e)) where
  toEmbedding := embedQuotient φ δ h hδ e
  map_formula := embedQuotient_isElementary φ δ h hδ e

section CodeLift

variable {φ δ h} {δN : DefinableDistance (Γ := Γ) N} {hN : Approximates φ δN}

/-- An expanded embedding lifts the real map and carries each real tuple to its quotient code. -/
def IsCodeLift (e : ElementaryEmbedding M N)
    (E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)) : Prop :=
  (∀ s (p : M.Carrier s), E (some s) p = e s p) ∧
    (∀ a : M.Assignment Γ, E none (profileCode M δ a) =
      profileCode N δN (e.toEmbedding.mapAssignment a))

theorem embedQuotient_isCodeLift : IsCodeLift e (embedQuotient φ δ h hδ e) :=
  ⟨fun _ _ => rfl, embedQuotient_profileCode φ δ h hδ e⟩

theorem IsCodeLift.comp {P : Prestructure.{u, v, w, z} L}
    {δP : DefinableDistance (Γ := Γ) P} {hP : Approximates φ δP}
    {e : ElementaryEmbedding M N} {g : ElementaryEmbedding N P}
    {E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)}
    {G : Embedding (expandQuotient φ δN hN) (expandQuotient φ δP hP)}
    (hg : IsCodeLift g G) (he : IsCodeLift e E) : IsCodeLift (g.comp e) (G.comp E) := by
  constructor
  · intro s p
    change G (some s) (E (some s) p) = g s (e s p)
    rw [he.1, hg.1]
  · intro a
    change G none (E none (profileCode M δ a)) =
      profileCode P δP (g.toEmbedding.mapAssignment (e.toEmbedding.mapAssignment a))
    rw [he.2, hg.2]

private theorem IsCodeLift.realizeTermCode {e : ElementaryEmbedding M N}
    {E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)}
    (he : IsCodeLift e E) (a : M.Assignment Δ) {s : Option L.SortType} (t : QuotientTermCode Γ Δ s) :
    E s (realizeQuotientTermCode φ δ h a t) =
      realizeQuotientTermCode φ δN hN (e.toEmbedding.mapAssignment a) t := by
  cases s with
  | some r =>
    exact (he.1 r (t.realize M a)).trans (e.toEmbedding.realize_term t a)
  | none =>
    exact (he.2 (fun i => (t i).realize M a)).trans
      (congrArg (profileCode N δN) (funext fun i => e.toEmbedding.realize_term (t i) a))

end CodeLift

variable {d : ℕ} {Ω : Context L d}

/-- Regard a tuple of real elements as a tuple in the real sorts of the quotient expansion. -/
def realAssignment (a : M.Assignment Ω) : (expandQuotient φ δ h).Assignment (some ∘ Ω) :=
  fun j => a j

private def objectOrParameterCode {s : Option L.SortType}
    (source : TupleVariableSource (L := quotientSignature φ) (some ∘ Ω)
      (expandQuotient φ δ h).Carrier s) (t : QuotientTermCode Γ Δ s) :
    QuotientTermCode Γ (Context.prepend (Context.sorts Ω) Δ) s :=
  match source with
  | .variable v => match v with
    | @Context.Variable.ofIndex _ _ _ j =>
      .variable ((Context.Variable.ofIndex (Γ := Ω) j).inSortsPrepend (suffix := Δ))
  | .parameter _ => renameTermCode (fun v => v.prependSuffix (Context.sorts Ω)) t

variable {δN : DefinableDistance (Γ := Γ) N} {hN : Approximates φ δN}

private theorem realize_objectOrParameterCode {s : Option L.SortType}
    (source : TupleVariableSource (L := quotientSignature φ) (some ∘ Ω)
      (expandQuotient φ δ h).Carrier s) (t : QuotientTermCode Γ Δ s)
    (a : N.Assignment Ω) (b : N.Assignment Δ) :
    realizeQuotientTermCode φ δN hN (Context.prependSortsAssignment N Ω a Δ b)
      (objectOrParameterCode φ δ h source t) =
      match source with
      | .variable v => v.lookup (realAssignment φ δN hN a)
      | .parameter _ => realizeQuotientTermCode φ δN hN b t := by
  cases source with
  | «variable» v =>
    refine Context.Variable.rec (L := quotientSignature φ) (Γ := some ∘ Ω)
      (motive := fun s v => ∀ t : QuotientTermCode Γ Δ s,
        realizeQuotientTermCode φ δN hN (Context.prependSortsAssignment N Ω a Δ b)
          (objectOrParameterCode φ δ h (.variable v) t) = v.lookup (realAssignment φ δN hN a)) ?_ v t
    intro j t
    exact (Term.realize_variable _ _ _).trans
      (Context.Variable.lookup_inSortsPrepend_prependSortsAssignment N Ω a Δ b (.ofIndex j))
  | parameter p => exact realize_renameTermCode_prepend φ δN hN b Ω a t

/-- Use the object variables for a prepended block and name the suffix by real parameters. -/
def objectSources {Names : L.SortType → Type z} (b : ∀ j, Names (Δ j)) :
    {p : ℕ} → (head : Context L p) → (∀ j, Context.Variable Ω (head j)) →
    ∀ j, TupleVariableSource Ω Names (Context.prepend (Context.sorts head) Δ j)
  | 0, _, _ => fun j => .parameter (b j)
  | p + 1, head, vs =>
    Fin.cons (.variable (vs 0)) (objectSources b (fun j : Fin p => head j.succ) (fun j => vs j.succ))

theorem reindex_objectSources {Names : L.SortType → Type z} (b : ∀ j, Names (Δ j))
    (parameter : ∀ r, Names r → M.Carrier r) :
    {p : ℕ} → (head : Context L p) → (vs : ∀ j, Context.Variable Ω (head j)) → ∀ j,
      (objectSources b head vs j).reindexParameters parameter =
        objectSources (fun i => parameter (Δ i) (b i)) head vs j
  | 0, _, _, _ => rfl
  | p + 1, head, vs, j => by
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact reindex_objectSources b parameter (fun i : Fin p => head i.succ)
        (fun i => vs i.succ) j

theorem realize_objectSources (a : N.Assignment Ω) (b : M.Assignment Δ) :
    {p : ℕ} → (head : Context L p) → (vs : ∀ j, Context.Variable Ω (head j)) →
    (fun j => (objectSources b head vs j).value N (fun s p => e s p) a) =
      Context.prependSortsAssignment N head (fun j => (vs j).lookup a) Δ (e.toEmbedding.mapAssignment b)
  | 0, _, _ => rfl
  | p + 1, head, vs => by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (realize_objectSources a b (fun i : Fin p => head i.succ) (fun i => vs i.succ)) j

private abbrev RealObjectFormula :=
  ParameterizedFormula (quotientSignature φ) (expandQuotient φ δ h).Carrier (some ∘ Ω)

private def valueWithParameterAssignment
    (E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) φ δ h) (c : (expandQuotient φ δ h).Assignment f.formulaDomain) :
    TruthValue :=
  f.formula.realize (expandQuotient φ δN hN) fun j =>
    match f.source j with
    | .variable v => v.lookup (realAssignment φ δN hN a)
    | .parameter _ => E (f.formulaDomain j) (c j)

private theorem continuous_valueWithParameterAssignment
    (E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) φ δ h) : Continuous (valueWithParameterAssignment φ δ h E a f) := by
  unfold valueWithParameterAssignment
  apply (f.formula.realize_uniformContinuous (expandQuotient φ δN hN)).continuous.comp
  apply continuous_pi
  intro j
  cases f.source j with
  | «variable» v => exact continuous_const
  | parameter p => exact (E.isometry (f.formulaDomain j)).continuous.comp (continuous_apply j)

private def objectOrParameterSubstitution (f : RealObjectFormula (Ω := Ω) φ δ h)
    (σ : QuotientCodeSubstitution φ f.formulaDomain Δ) :
    QuotientCodeSubstitution φ f.formulaDomain (Context.prepend (Context.sorts Ω) Δ) :=
  fun {_} v =>
    Context.Variable.rec (L := quotientSignature φ) (Γ := f.formulaDomain)
      (motive := fun s _ => QuotientTermCode Γ (Context.prepend (Context.sorts Ω) Δ) s)
      (fun j => objectOrParameterCode φ δ h (f.source j) (σ (.ofIndex j))) v

private def translateParameterizedFormula (stage : ℕ) (f : RealObjectFormula (Ω := Ω) φ δ h)
    (σ : QuotientCodeSubstitution φ f.formulaDomain Δ) (b : M.Assignment Δ) :
    ParameterizedFormula L M.Carrier Ω where
  formulaArity := m + (Context.sorts Ω).length
  formulaDomain := Context.prepend (Context.sorts Ω) Δ
  source := objectSources b Ω (fun j => .ofIndex j)
  formula := translateQuotientFormula φ stage (objectOrParameterSubstitution φ δ h f σ) f.formula

private theorem tendsto_value_translateParameterizedFormula (hδN : IsPseudometric N δN)
    (E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)) (he : IsCodeLift e E)
    (a : N.Assignment Ω) (f : RealObjectFormula (Ω := Ω) φ δ h)
    (σ : QuotientCodeSubstitution φ f.formulaDomain Δ) (b : M.Assignment Δ) :
    Tendsto (fun stage => (translateParameterizedFormula φ δ h stage f σ b).value N (fun s p => e s p) a)
      atTop (𝓝 (valueWithParameterAssignment φ δ h E a f (realizeQuotientCodeSubstitution φ δ h b σ))) := by
  let c := Context.prependSortsAssignment N Ω a Δ (e.toEmbedding.mapAssignment b)
  let ρ : QuotientCodeSubstitution φ f.formulaDomain (Context.prepend (Context.sorts Ω) Δ) :=
    objectOrParameterSubstitution φ δ h f σ
  have hfun : (fun stage => (translateParameterizedFormula φ δ h stage f σ b).value N (fun s p => e s p) a) =
      fun stage => (translateQuotientFormula φ stage ρ f.formula).realize N c := by
    funext stage
    unfold ParameterizedFormula.value ParameterizedFormula.assignment
    simp only [translateParameterizedFormula, realize_objectSources, Context.Variable.lookup, c, ρ]
  have hv : f.formula.realize (expandQuotient φ δN hN) (realizeQuotientCodeSubstitution φ δN hN c ρ) =
      valueWithParameterAssignment φ δ h E a f (realizeQuotientCodeSubstitution φ δ h b σ) := by
    apply congrArg (f.formula.realize (expandQuotient φ δN hN))
    funext j
    change realizeQuotientTermCode φ δN hN c (objectOrParameterCode φ δ h (f.source j) (σ (.ofIndex j))) = _
    rw [realize_objectOrParameterCode]
    cases f.source j with
    | «variable» v => rfl
    | parameter p => exact (he.realizeTermCode b (σ (.ofIndex j))).symm
  rw [hfun, ← hv]
  exact tendsto_translateQuotientFormula φ δN hN hδN c ρ f.formula

private def actualParameterAssignment (f : RealObjectFormula (Ω := Ω) φ δ h) :
    (expandQuotient φ δ h).Assignment f.formulaDomain :=
  fun j => match f.source j with
    | .variable _ => Classical.choice ((expandQuotient φ δ h).carrierNonempty (f.formulaDomain j))
    | .parameter p => p

private theorem valueWithParameterAssignment_actual
    (E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN)) (a : N.Assignment Ω)
    (f : RealObjectFormula (Ω := Ω) φ δ h) :
    valueWithParameterAssignment φ δ h E a f (actualParameterAssignment φ δ h f) =
      f.value (expandQuotient φ δN hN) (fun s p => E s p) (realAssignment φ δN hN a) := by
  apply congrArg (f.formula.realize (expandQuotient φ δN hN))
  funext j
  dsimp only [ParameterizedFormula.assignment, actualParameterAssignment]
  cases f.source j <;> rfl

variable {P : Prestructure.{u, v, w, z} L} {δP : DefinableDistance (Γ := Γ) P} {hP : Approximates φ δP}

/-- Expanded profiles of real tuples depend only on their original profiles over the base. -/
theorem realizedCompleteTypeProfile_expandQuotient_eq_of_isCodeLift
    (hδN : IsPseudometric N δN) (hδP : IsPseudometric P δP)
    (g : ElementaryEmbedding M P)
    (E : Embedding (expandQuotient φ δ h) (expandQuotient φ δN hN))
    (G : Embedding (expandQuotient φ δ h) (expandQuotient φ δP hP))
    (he : IsCodeLift e E) (hg : IsCodeLift g G) (a : N.Assignment Ω) (b : P.Assignment Ω)
    (hsame : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => g s p) b) :
    realizedCompleteTypeProfile (expandQuotient φ δN hN)
        (fun s (p : (expandQuotient φ δ h).Carrier s) => E s p) (realAssignment φ δN hN a) =
      realizedCompleteTypeProfile (expandQuotient φ δP hP)
        (fun s (p : (expandQuotient φ δ h).Carrier s) => G s p) (realAssignment φ δP hP b) := by
  funext f
  have hvalues := (denseRange_realizeBinderAssignments (Ξ := f.formulaDomain) φ δ h).equalizer
    (continuous_valueWithParameterAssignment φ δ h E a f)
    (continuous_valueWithParameterAssignment φ δ h G b f) (by
      funext cs
      obtain ⟨p, Θ, σ, c, hc⟩ := exists_realizeBinderAssignments φ δ h f.formulaDomain cs
      simp only [Function.comp_apply, ← hc]
      exact tendsto_nhds_unique (tendsto_value_translateParameterizedFormula φ δ h e hδN E he a f σ c)
        ((tendsto_value_translateParameterizedFormula φ δ h g hδP G hg b f σ c).congr
          (fun stage => (congrFun hsame (translateParameterizedFormula φ δ h stage f σ c)).symm)))
  exact (valueWithParameterAssignment_actual φ δ h E a f).symm.trans
    ((congrFun hvalues (actualParameterAssignment φ δ h f)).trans
      (valueWithParameterAssignment_actual φ δ h G b f))

/-- The canonical quotient lifts give the same expanded profile for every realization
of a given real profile. -/
theorem realizedCompleteTypeProfile_expandQuotient_eq (g : ElementaryEmbedding M P)
    (a : N.Assignment Ω) (b : P.Assignment Ω)
    (hsame : realizedCompleteTypeProfile N (fun s (p : M.Carrier s) => e s p) a =
      realizedCompleteTypeProfile P (fun s (p : M.Carrier s) => g s p) b) :
    realizedCompleteTypeProfile (expandQuotient φ (extendDistance δ e) (h.extend e))
        (fun s (p : (expandQuotient φ δ h).Carrier s) => embedQuotient φ δ h hδ e s p)
        (realAssignment φ (extendDistance δ e) (h.extend e) a) =
      realizedCompleteTypeProfile (expandQuotient φ (extendDistance δ g) (h.extend g))
        (fun s (p : (expandQuotient φ δ h).Carrier s) => embedQuotient φ δ h hδ g s p)
        (realAssignment φ (extendDistance δ g) (h.extend g) b) :=
  realizedCompleteTypeProfile_expandQuotient_eq_of_isCodeLift φ δ h e (hδ.extend e) (hδ.extend g) g
    _ _ (embedQuotient_isCodeLift hδ e) (embedQuotient_isCodeLift hδ g) a b hsame

end

end ContinuousLogic.DefinableMetricQuotient
