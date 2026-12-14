import ConditionalKernelsNondividing.StableStationaryExtensions

/-! Coherent stationary extensions of arbitrarily indexed real tuples.

An indexed type is recorded by all its finite ordered restrictions. Selections may
repeat coordinates or permute them. Coherence ensures that these restrictions
describe one tuple, rather than unrelated finite types.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x z

namespace ParameterizedFormula

theorem reindexVariables_reindexParameters
    {L : Signature.{u, v, w}} {P : L.SortType → Type*} {Q : L.SortType → Type*}
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    (φ : ParameterizedFormula L P Γ) (rename : Context.Renaming Γ Δ)
    (names : ∀ s, P s → Q s) :
    (φ.reindexVariables rename).reindexParameters names =
      (φ.reindexParameters names).reindexVariables rename := by
  cases φ with
  | mk arity domain source formula =>
    simp only [reindexVariables, reindexParameters]
    congr 1
    funext i
    cases source i <;> rfl

end ParameterizedFormula

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {I : Type z} (sorts : I → L.SortType)

/-- The typed renaming induced by selecting coordinates of a finite tuple. -/
def indexedRenaming {m n : ℕ} (indices : Fin n → I) (select : Fin m → Fin n) :
    Context.Renaming (sorts ∘ indices ∘ select) (sorts ∘ indices) :=
  fun {s} v => match v with
    | .ofIndex j => .ofIndex (select j)

/-- A complete global type in an indexed tuple, represented by its coherent finite
ordered restrictions. No cardinality bound on the tuple is built into this definition. -/
structure IndexedGlobalType (M : Prestructure.{u, v, w, x} L) (sorts : I → L.SortType) where
  finiteType : ∀ (n : ℕ) (indices : Fin n → I), OverModel M (sorts ∘ indices)
  coherent : ∀ {m n : ℕ} (indices : Fin n → I) (select : Fin m → Fin n),
    variableRestriction (indexedRenaming sorts indices select) M (fun _ a => a)
      (finiteType n indices) = finiteType m (indices ∘ select)

namespace IndexedGlobalType

@[ext]
theorem ext {q r : IndexedGlobalType M sorts}
    (h : ∀ n indices, q.finiteType n indices = r.finiteType n indices) : q = r := by
  cases q
  cases r
  congr
  funext n indices
  exact h n indices

end IndexedGlobalType

theorem isInvariantOver_variableRestriction
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    {Names : L.SortType → Type*} {parameter : ∀ s, Names s → M.Carrier s}
    (rename : Context.Renaming Γ Δ) {q : OverModel M Δ}
    (hq : IsInvariantOver parameter q) :
    IsInvariantOver parameter (variableRestriction rename M (fun _ a => a) q) := by
  intro σ hσ φ
  change q.1 ((φ.reindexParameters (fun s a => σ s a)).reindexVariables rename) =
    q.1 (φ.reindexVariables rename)
  rw [← ParameterizedFormula.reindexVariables_reindexParameters]
  exact hq σ hσ (φ.reindexVariables rename)

theorem parameterRestriction_variableRestriction
    {m n : ℕ} {Γ : Context L m} {Δ : Context L n}
    {Names : L.SortType → Type*} (parameter : ∀ s, Names s → M.Carrier s)
    (rename : Context.Renaming Γ Δ) (q : OverModel M Δ) :
    parameterRestriction parameter M (fun _ a => a)
      (variableRestriction rename M (fun _ a => a) q) =
    variableRestriction rename M parameter (parameterRestriction parameter M (fun _ a => a) q) := by
  apply CompleteTypeSpace.ext
  intro φ
  exact congrArg q.1 (ParameterizedFormula.reindexVariables_reindexParameters φ rename parameter).symm

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    {A : ∀ s, Set (U.Carrier s)}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 ≤ κ) (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U A)

/-- The stationary extension of an indexed tuple is coherent under every finite
selection, including repetitions and changes of order. -/
def indexedInvariantExtension (tuple : ∀ i, U.Carrier (sorts i)) :
    IndexedGlobalType U.toPrestructure sorts where
  finiteType n indices := invariantExtension hsat hhom hκ hA hstable hexists
    (realizedType U.toPrestructure (liftedSubsetParameter U A) (fun j => tuple (indices j)))
  coherent indices select := by
    apply eq_of_invariant_of_restriction_eq_of_stable hsat hhom hκ hA hstable
      (HasInvariantExtensions.exists_definableExtension hsat hhom hκ hA hstable hexists)
    · exact isInvariantOver_variableRestriction _
        (invariantExtension_isInvariant hsat hhom hκ hA hstable hexists _)
    · exact invariantExtension_isInvariant hsat hhom hκ hA hstable hexists _
    · rw [parameterRestriction_variableRestriction, restrict_invariantExtension,
        restrict_invariantExtension, variableRestriction_realizedType]
      rfl

include hsat hhom hκ hA hstable hexists in
/-- Finite stationary extensions assemble uniquely to an invariant indexed type.
This is the stationarity step for arbitrary small tuples; the argument itself needs
no bound on the index set, since each formula uses finitely many coordinates. -/
theorem existsUnique_indexedInvariantExtension (tuple : ∀ i, U.Carrier (sorts i)) :
    ∃! q : IndexedGlobalType U.toPrestructure sorts,
      ∀ n indices,
        IsInvariantOver (liftedSubsetParameter U A) (q.finiteType n indices) ∧
        parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
          (q.finiteType n indices) =
            realizedType U.toPrestructure (liftedSubsetParameter U A) (fun j => tuple (indices j)) := by
  refine ⟨indexedInvariantExtension sorts hsat hhom hκ hA hstable hexists tuple, ?_, ?_⟩
  · intro n indices
    exact ⟨invariantExtension_isInvariant hsat hhom hκ hA hstable hexists _,
      restrict_invariantExtension hsat hhom hκ hA hstable hexists _⟩
  · intro r hr
    apply IndexedGlobalType.ext
    intro n indices
    exact eq_of_invariant_of_restriction_eq_of_stable hsat hhom hκ hA hstable
      (HasInvariantExtensions.exists_definableExtension hsat hhom hκ hA hstable hexists)
      (hr n indices).1 (invariantExtension_isInvariant hsat hhom hκ hA hstable hexists _)
      ((hr n indices).2.trans (restrict_invariantExtension hsat hhom hκ hA hstable hexists _).symm)

end CompleteTypeSpace

end

end ContinuousLogic
