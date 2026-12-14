import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyTranslation
import ConditionalKernelsNondividing.CountableQuotientCodes

/-! Uniform finite real code contexts for simultaneous countable quotient families. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- Concatenate the stage code blocks of the expanded context, independently of their values. -/
def finiteCodeContext (stage : ℕ) :
    {k : ℕ} → (Ξ : Context (signature F) k) → Σ m : ℕ, Context L m
  | 0, _ => ⟨0, Context.empty L⟩
  | k + 1, Ξ =>
    let tail := finiteCodeContext stage (fun j : Fin k => Ξ j.succ)
    ⟨tail.1 + (Context.sorts (codeContext F stage (Ξ 0))).length,
      Context.prepend (Context.sorts (codeContext F stage (Ξ 0))) tail.2⟩

abbrev finiteCodeArity (stage : ℕ) {k : ℕ} (Ξ : Context (signature F) k) : ℕ :=
  (finiteCodeContext F stage Ξ).1

abbrev finiteCodeDomain (stage : ℕ) {k : ℕ} (Ξ : Context (signature F) k) :
    Context L (finiteCodeArity F stage Ξ) :=
  (finiteCodeContext F stage Ξ).2

/-- The fixed substitution selecting each variable's code block. -/
def finiteCodeSubstitution (stage : ℕ) : {k : ℕ} → (Ξ : Context (signature F) k) →
    CodeSubstitution F stage Ξ (finiteCodeDomain F stage Ξ)
  | 0, _ => fun v => nomatch v
  | k + 1, Ξ => fun v =>
    match v with
    | .ofIndex j => Fin.cases
      (fun i => .variable ((Context.Variable.ofIndex (Γ := codeContext F stage (Ξ 0)) i).inSortsPrepend))
      (fun j i => (finiteCodeSubstitution stage (fun j : Fin k => Ξ j.succ) (.ofIndex j) i).rename
        (fun v => v.prependSuffix (Context.sorts (codeContext F stage (Ξ 0))))) j

/-- Fill the fixed finite real context with the finite prefixes of the full codes. -/
def finiteCodeAssignment (stage : ℕ) (M : Prestructure.{u, v, w, x} L) :
    {k : ℕ} → (Ξ : Context (signature F) k) → (∀ j, ValueCode F M (Ξ j)) →
      M.Assignment (finiteCodeDomain F stage Ξ)
  | 0, _, _ => fun j => Fin.elim0 j
  | k + 1, Ξ, c =>
    Context.prependSortsAssignment M (codeContext F stage (Ξ 0)) (truncateCode F stage (c 0))
      (finiteCodeDomain F stage (fun j : Fin k => Ξ j.succ))
      (finiteCodeAssignment stage M (fun j : Fin k => Ξ j.succ) (fun j => c j.succ))

/-- Every full code array matches the same context and substitution, in every real model. -/
theorem finiteCodeAssignment_matches (stage : ℕ) (M : Prestructure.{u, v, w, x} L) :
    {k : ℕ} → (Ξ : Context (signature F) k) → (c : ∀ j, ValueCode F M (Ξ j)) →
      Matches F stage (finiteCodeSubstitution F stage Ξ) (finiteCodeAssignment F stage M Ξ c) c
  | 0, _, _ => fun j => Fin.elim0 j
  | k + 1, Ξ, c => by
    let tail : Context (signature F) k := fun j => Ξ j.succ
    let head := codeContext F stage (Ξ 0)
    let Δ := finiteCodeDomain F stage tail
    let b := truncateCode F stage (c 0)
    let a := finiteCodeAssignment F stage M tail (fun j => c j.succ)
    have hc := finiteCodeAssignment_matches stage M tail (fun j => c j.succ)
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
      change ((finiteCodeSubstitution F stage tail (.ofIndex j) i).rename
        (fun v => v.prependSuffix (Context.sorts head))).realize M
          (Context.prependSortsAssignment M head b Δ a) = _
      rw [Term.realize_rename, ha]
      exact congrFun (hc j) i

variable {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

private theorem truncateCode_mapValueCode (e : ElementaryEmbedding M N) (stage : ℕ)
    {s : (signature F).SortType} (c : ValueCode F M s) :
    truncateCode F stage (mapValueCode F e c) = e.toEmbedding.mapAssignment (truncateCode F stage c) := by
  cases s <;> rfl

/-- The fixed code assignment commutes with real elementary embeddings. -/
theorem mapAssignment_finiteCodeAssignment (e : ElementaryEmbedding M N) (stage : ℕ) :
    {k : ℕ} → (Ξ : Context (signature F) k) → (c : ∀ j, ValueCode F M (Ξ j)) →
      e.toEmbedding.mapAssignment (finiteCodeAssignment F stage M Ξ c) =
        finiteCodeAssignment F stage N Ξ (fun j => mapValueCode F e (c j))
  | 0, _, _ => by funext j; exact Fin.elim0 j
  | k + 1, Ξ, c => by
    change e.toEmbedding.mapAssignment
      (Context.prependSortsAssignment M (codeContext F stage (Ξ 0)) (truncateCode F stage (c 0))
        (finiteCodeDomain F stage (fun j : Fin k => Ξ j.succ))
        (finiteCodeAssignment F stage M (fun j : Fin k => Ξ j.succ) (fun j => c j.succ))) = _
    rw [DefinableMetricQuotient.mapAssignment_prependSortsAssignment,
      ← truncateCode_mapValueCode F e stage,
      mapAssignment_finiteCodeAssignment e stage (fun j : Fin k => Ξ j.succ) (fun j => c j.succ)]
    rfl

/-- In an uncountably saturated source, every point of every expanded sort has a full real code. -/
theorem realizeValueCode_surjective_of_isSaturated
    {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F U.toPrestructure) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    (s : (signature F).SortType) :
    Function.Surjective (realizeValueCode F δ h (s := s)) := by
  cases s with
  | inl r => exact fun a => ⟨a, rfl⟩
  | inr i =>
    exact CountableDefinableMetricQuotient.profileCode_surjective_of_isSaturated
      hsat hκ (F.distances i) (δ i) (h i) (hδ i)

/-- A finite mixed real/imaginary assignment has a full code for each coordinate. -/
theorem realizeCodes_surjective_of_isSaturated
    {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F U.toPrestructure) (h : Approximates F δ) (hδ : IsPseudometric F δ)
    {k : ℕ} (Ξ : Context (signature F) k) :
    Function.Surjective (realizeCodes (Ξ := Ξ) F δ h) := by
  intro a
  choose c hc using fun j => realizeValueCode_surjective_of_isSaturated F hsat hκ δ h hδ (Ξ j) (a j)
  exact ⟨c, funext hc⟩

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
