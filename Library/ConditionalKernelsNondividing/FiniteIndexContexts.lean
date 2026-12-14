import ConditionalKernelsNondividing.IndexedTypeFiniteRealizations
import ContinuousLogic.Syntax.CountableEncoding
import ContinuousLogic.Syntax.FiniteQuantification

/-! Finite sorted contexts for an arbitrary indexed family.

This reuses the existing finite-index enumeration and supplies intrinsically
typed coordinate maps, including maps whose source and target sorts are only
propositionally equal. These maps support compact inverse systems of types.
-/

namespace ContinuousLogic

noncomputable section

universe u v w x z

namespace Context.Renaming

variable {L : Signature.{u, v, w}} {m n p : ℕ}
  {Γ : Context L m} {Δ : Context L n} {Θ : Context L p}

private theorem index_castSort {first second : L.SortType} (h : first = second)
    (vbl : Context.Variable Δ first) :
    Term.VariableSymbol.index ⟨second, h ▸ vbl⟩ = Term.VariableSymbol.index ⟨first, vbl⟩ := by
  cases h
  rfl

/-- A coordinate map with explicit sort compatibility determines a typed
variable renaming. -/
def ofIndexMap (select : Fin m → Fin n) (hsort : ∀ i, Δ (select i) = Γ i) :
    Context.Renaming Γ Δ :=
  fun {_} vbl => match vbl with
    | .ofIndex i => hsort i ▸ .ofIndex (select i)

/-- The underlying coordinate of the intrinsically typed renaming. -/
theorem index_ofIndexMap (select : Fin m → Fin n) (hsort : ∀ i, Δ (select i) = Γ i)
    {sort : L.SortType} (vbl : Context.Variable Γ sort) :
    Term.VariableSymbol.index ⟨sort, ofIndexMap select hsort vbl⟩ =
      select (Term.VariableSymbol.index ⟨sort, vbl⟩) := by
  cases vbl with
  | ofIndex i => exact index_castSort (hsort i) (.ofIndex (select i))

/-- These renamings compose as the underlying coordinate maps do. -/
theorem ofIndexMap_comp
    (first : Fin m → Fin n) (hfirst : ∀ i, Δ (first i) = Γ i)
    (second : Fin n → Fin p) (hsecond : ∀ i, Θ (second i) = Δ i) :
    (fun {sort} => comp (ofIndexMap second hsecond) (ofIndexMap first hfirst) (sort := sort)) =
      (fun {sort} => ofIndexMap (second ∘ first)
        (fun i => (hsecond (first i)).trans (hfirst i)) (sort := sort)) := by
  funext sort vbl
  apply eq_of_heq
  apply (Sigma.mk.inj_iff.mp (Term.VariableSymbol.index_injective ?_)).2
  change Term.VariableSymbol.index ⟨sort, ofIndexMap second hsecond (ofIndexMap first hfirst vbl)⟩ = _
  rw [index_ofIndexMap, index_ofIndexMap, index_ofIndexMap]
  rfl

/-- The identity coordinate map gives the identity typed renaming. -/
theorem ofIndexMap_id :
    (fun {sort} => ofIndexMap (Γ := Γ) (Δ := Γ) (fun i : Fin m => i) (fun _ => rfl) (sort := sort)) =
      (fun {sort} => Context.Renaming.id (Γ := Γ) (sort := sort)) := by
  funext sort vbl
  apply eq_of_heq
  apply (Sigma.mk.inj_iff.mp (Term.VariableSymbol.index_injective ?_)).2
  exact index_ofIndexMap (Γ := Γ) (Δ := Γ) (fun i : Fin m => i) (fun _ => rfl) vbl

/-- Reading a selected coordinate has exactly the specified sort transport. -/
theorem lookup_ofIndexMap
    (select : Fin m → Fin n) (hsort : ∀ i, Δ (select i) = Γ i)
    {Carrier : L.SortType → Type x} (assignment : Assignment Carrier Δ) (i : Fin m) :
    (ofIndexMap select hsort (.ofIndex i)).lookup assignment = hsort i ▸ assignment (select i) := by
  exact Context.Variable.lookup_castSort (hsort i) (.ofIndex (select i)) assignment

end Context.Renaming

namespace ParameterizedFormula

theorem reindexVariables_comp
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type*}
    {m n p : ℕ} {Γ : Context L m} {Δ : Context L n} {Θ : Context L p}
    (formula : ParameterizedFormula L Parameters Γ)
    (first : Context.Renaming Γ Δ) (second : Context.Renaming Δ Θ) :
    (formula.reindexVariables first).reindexVariables second =
      formula.reindexVariables (Context.Renaming.comp second first) := by
  cases formula with
  | mk arity domain source formula =>
    simp only [reindexVariables]
    congr 1
    funext i
    cases source i <;> rfl

theorem reindexVariables_id
    {L : Signature.{u, v, w}} {Parameters : L.SortType → Type*}
    {m : ℕ} {Γ : Context L m} (formula : ParameterizedFormula L Parameters Γ) :
    formula.reindexVariables Context.Renaming.id = formula := by
  cases formula with
  | mk arity domain source formula =>
    simp only [reindexVariables]
    congr 1
    funext i
    cases source i <;> rfl

end ParameterizedFormula

namespace CompleteTypeSpace

theorem variableRestriction_comp
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {Parameters : L.SortType → Type*} (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {m n p : ℕ} {Γ : Context L m} {Δ : Context L n} {Θ : Context L p}
    (first : Context.Renaming Γ Δ) (second : Context.Renaming Δ Θ)
    (q : CompleteTypeSpace M parameter Θ) :
    variableRestriction first M parameter (variableRestriction second M parameter q) =
      variableRestriction (Context.Renaming.comp second first) M parameter q := by
  apply CompleteTypeSpace.ext
  intro formula
  exact congrArg q.1 (formula.reindexVariables_comp first second)

theorem variableRestriction_id
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {Parameters : L.SortType → Type*} (parameter : ∀ sort, Parameters sort → M.Carrier sort)
    {m : ℕ} {Γ : Context L m} (q : CompleteTypeSpace M parameter Γ) :
    variableRestriction Context.Renaming.id M parameter q = q := by
  apply CompleteTypeSpace.ext
  intro formula
  exact congrArg q.1 formula.reindexVariables_id

variable {L : Signature.{u, v, w}} {I : Type z} (sorts : I → L.SortType)

/-- The context enumerating a finite subset of the original coordinate indices. -/
def finiteIndexContext (S : Finset I) : Context L (Fintype.card S) :=
  sorts ∘ IndexedGlobalType.finiteIndices S

/-- Locate an arbitrary finite ordered selection inside an enumerated set. -/
def finiteSelectionIndex (S : Finset I) {n : ℕ} (indices : Fin n → I)
    (hindices : ∀ j, indices j ∈ S) : Fin n → Fin (Fintype.card S) :=
  fun j => Fintype.equivFin S ⟨indices j, hindices j⟩

@[simp]
theorem finiteIndices_finiteSelectionIndex (S : Finset I) {n : ℕ} (indices : Fin n → I)
    (hindices : ∀ j, indices j ∈ S) (j : Fin n) :
    IndexedGlobalType.finiteIndices S (finiteSelectionIndex S indices hindices j) = indices j :=
  congrArg Subtype.val ((Fintype.equivFin S).symm_apply_apply ⟨indices j, hindices j⟩)

/-- Select variables from the finite-set context, retaining their intrinsic sorts. -/
def finiteSelectionRenaming (S : Finset I) {n : ℕ} (indices : Fin n → I)
    (hindices : ∀ j, indices j ∈ S) :
    Context.Renaming (sorts ∘ indices) (finiteIndexContext sorts S) :=
  Context.Renaming.ofIndexMap (finiteSelectionIndex S indices hindices)
    (fun j => congrArg sorts (finiteIndices_finiteSelectionIndex S indices hindices j))

/-- Inclusion of finite supports induces restriction of their sorted contexts. -/
def finiteInclusionRenaming {S T : Finset I} (hST : S ⊆ T) :
    Context.Renaming (finiteIndexContext sorts S) (finiteIndexContext sorts T) :=
  finiteSelectionRenaming sorts T (IndexedGlobalType.finiteIndices S)
    (fun j => hST ((Fintype.equivFin S).symm j).2)

/-- An ordered subselection agrees with selecting its composite directly. -/
theorem finiteSelectionRenaming_reindex (S : Finset I) {m n : ℕ}
    (indices : Fin n → I) (hindices : ∀ j, indices j ∈ S) (select : Fin m → Fin n) :
    (fun {sort} => Context.Renaming.comp (finiteSelectionRenaming sorts S indices hindices)
      (indexedRenaming sorts indices select) (sort := sort)) =
      (fun {sort} => finiteSelectionRenaming sorts S (indices ∘ select)
        (fun j => hindices (select j)) (sort := sort)) := by
  funext sort vbl
  cases vbl
  rfl

theorem finiteSelectionIndex_comp {S T : Finset I} (hST : S ⊆ T)
    {n : ℕ} (indices : Fin n → I) (hindices : ∀ j, indices j ∈ S) (j : Fin n) :
    finiteSelectionIndex T (IndexedGlobalType.finiteIndices S)
        (fun k => hST ((Fintype.equivFin S).symm k).2)
        (finiteSelectionIndex S indices hindices j) =
      finiteSelectionIndex T indices (fun k => hST (hindices k)) j := by
  apply congrArg (Fintype.equivFin T)
  apply Subtype.ext
  exact finiteIndices_finiteSelectionIndex S indices hindices j

/-- Selecting through an intermediate finite support gives the same typed map. -/
theorem finiteSelectionRenaming_comp {S T : Finset I} (hST : S ⊆ T)
    {n : ℕ} (indices : Fin n → I) (hindices : ∀ j, indices j ∈ S) :
    (fun {sort} => Context.Renaming.comp (finiteInclusionRenaming sorts hST)
      (finiteSelectionRenaming sorts S indices hindices) (sort := sort)) =
    (fun {sort} => finiteSelectionRenaming sorts T indices
      (fun j => hST (hindices j)) (sort := sort)) := by
  funext sort vbl
  apply eq_of_heq
  apply (Sigma.mk.inj_iff.mp (Term.VariableSymbol.index_injective ?_)).2
  change Term.VariableSymbol.index ⟨sort,
    Context.Renaming.ofIndexMap _ _ (Context.Renaming.ofIndexMap _ _ vbl)⟩ =
      Term.VariableSymbol.index ⟨sort, Context.Renaming.ofIndexMap _ _ vbl⟩
  rw [Context.Renaming.index_ofIndexMap, Context.Renaming.index_ofIndexMap,
    Context.Renaming.index_ofIndexMap]
  exact finiteSelectionIndex_comp hST indices hindices _

/-- Finite support inclusions compose as typed variable maps. -/
theorem finiteInclusionRenaming_comp {S T H : Finset I} (hST : S ⊆ T) (hTH : T ⊆ H) :
    (fun {sort} => Context.Renaming.comp (finiteInclusionRenaming sorts hTH)
      (finiteInclusionRenaming sorts hST) (sort := sort)) =
    (fun {sort} => finiteInclusionRenaming sorts (hST.trans hTH) (sort := sort)) :=
  finiteSelectionRenaming_comp sorts hTH (IndexedGlobalType.finiteIndices S)
    (fun j => hST ((Fintype.equivFin S).symm j).2)

theorem finiteSelectionIndex_self (S : Finset I) (j : Fin (Fintype.card S)) :
    finiteSelectionIndex S (IndexedGlobalType.finiteIndices S)
      (fun k => ((Fintype.equivFin S).symm k).2) j = j := by
  have hsub : (⟨IndexedGlobalType.finiteIndices S j,
      ((Fintype.equivFin S).symm j).2⟩ : S) = (Fintype.equivFin S).symm j :=
    Subtype.ext rfl
  exact (congrArg (Fintype.equivFin S) hsub).trans ((Fintype.equivFin S).apply_symm_apply j)

theorem finiteInclusionRenaming_refl (S : Finset I) :
    (fun {sort} => finiteInclusionRenaming sorts (S := S) (by intro i hi; exact hi) (sort := sort)) =
      (fun {sort} => Context.Renaming.id (Γ := finiteIndexContext sorts S) (sort := sort)) := by
  funext sort vbl
  apply eq_of_heq
  apply (Sigma.mk.inj_iff.mp (Term.VariableSymbol.index_injective ?_)).2
  change Term.VariableSymbol.index ⟨sort, Context.Renaming.ofIndexMap _ _ vbl⟩ =
    Term.VariableSymbol.index ⟨sort, vbl⟩
  rw [Context.Renaming.index_ofIndexMap]
  exact finiteSelectionIndex_self S _

private theorem cast_indexedValue {Carrier : L.SortType → Type x}
    (tuple : ∀ i, Carrier (sorts i)) {first second : I} (h : first = second) :
    (congrArg sorts h ▸ tuple first : Carrier (sorts second)) = tuple second := by
  cases h
  rfl

/-- Typed selection reads the actual indexed tuple, even for repeated or
permuted selections and propositionally equal context sorts. -/
theorem lookup_finiteSelectionRenaming
    (S : Finset I) {n : ℕ} (indices : Fin n → I) (hindices : ∀ j, indices j ∈ S)
    {Carrier : L.SortType → Type x} (tuple : ∀ i, Carrier (sorts i)) (j : Fin n) :
    (finiteSelectionRenaming sorts S indices hindices (.ofIndex j)).lookup
        (fun k => tuple (IndexedGlobalType.finiteIndices S k)) = tuple (indices j) := by
  exact (Context.Renaming.lookup_ofIndexMap
    (Γ := sorts ∘ indices) (Δ := finiteIndexContext sorts S)
    (finiteSelectionIndex S indices hindices)
    (fun j => congrArg sorts (finiteIndices_finiteSelectionIndex S indices hindices j))
    (fun k => tuple (IndexedGlobalType.finiteIndices S k)) j).trans
      (cast_indexedValue sorts tuple (finiteIndices_finiteSelectionIndex S indices hindices j))

end CompleteTypeSpace

end

end ContinuousLogic
