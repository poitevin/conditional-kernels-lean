import ConditionalKernelsNondividing.ArbitraryNondividing
import ConditionalKernelsNondividing.ProjectiveDefinability
import ConditionalKernelsNondividing.Stationarity
import ContinuousLogic.Elementary.TransfiniteZigzag

/-! Adjoining definable closure on either side of nondividing. -/

namespace ContinuousLogic

open ConditionalKernelsNondividing HomogeneousChainConstruction Set

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

local notation "named(" A ")" => liftedSubsetParameter U A

/-- Nondividing persists when the object family and the right-hand
parameter family are closed under definability over the base. The
right-hand family is assumed to contain the base. -/
theorem FamilyDoesNotDivideOverInExtensions.definableClosure
    {A R X : ∀ r, Set (U.Carrier r)} (hAR : ∀ r, A r ⊆ R r)
    (h : FamilyDoesNotDivideOverInExtensions (U := U) named(A) named(R) named(X)) :
    FamilyDoesNotDivideOverInExtensions (U := U) named(A)
      named(ContinuousLogic.definableClosure U R)
      named(ContinuousLogic.definableClosure U (fun r => A r ∪ X r)) := by
  intro V e copies hfirst hind
  let C := ContinuousLogic.definableClosure U R
  let H := ContinuousLogic.definableClosure U (fun r => A r ∪ X r)
  let includeRight := CompleteTypeSpace.subsetNameInclusion (U := U) (subset_definableClosure U R)
  let originalCopies (i : ℕ) (r : L.SortType) (a : LiftedSubsetNames U R r) :=
    copies i r (includeRight r a)
  have hfirstRight : originalCopies 0 = fun r a => e r (named(R) r a) :=
    funext fun r => funext fun a => congrFun (congrFun hfirst r) (includeRight r a)
  obtain ⟨W, f, objects, hobjects⟩ := h V e originalCopies hfirstRight (hind.reindex_names includeRight)
  let RightNames (r : L.SortType) := LiftedSubsetNames U A r ⊕ LiftedSubsetNames U C r
  let RealizationNames (r : L.SortType) := LiftedSubsetNames U R r ⊕ LiftedSubsetNames U X r
  let bound := max Cardinal.aleph0
    (max (Cardinal.mk (Σ r, RightNames r)) (Cardinal.mk (Σ r, RealizationNames r)))
  let κ := Order.succ bound
  have hbound : bound < κ := Order.lt_succ bound
  have hinfinite : Cardinal.aleph0 ≤ κ := (le_max_left _ _).trans hbound.le
  have hsmallRight : Cardinal.mk (Σ r, RightNames r) < κ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbound
  have hsmallRealization : Cardinal.mk (Σ r, RealizationNames r) < κ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbound
  have hmodels : Theory.Models (∅ : Theory L) W.completion.toPrestructure := by
    intro s hs
    exact False.elim hs
  let P := universalDomain W.completion ∅ hmodels κ hinfinite
  let g := (universalDomainEmbedding W.completion ∅ hmodels κ hinfinite).comp W.completionElementaryEmbedding
  let v := g.comp f
  let u := v.comp e
  let sourceRight (r : L.SortType) (a : RightNames r) :=
    Sum.elim (fun b => u r (named(A) r b)) (fun b => u r (named(C) r b)) a
  let targetRight (i : ℕ) (r : L.SortType) (a : RightNames r) :=
    Sum.elim (fun b => u r (named(A) r b)) (fun b => v r (copies i r b)) a
  have hrightType (i : ℕ) : ParameterInterpretationsHaveSameType
      P.model.toPrestructure P.model.toPrestructure sourceRight (targetRight i) := by
    have htype : ParameterInterpretationsHaveSameType (Parameters := RightNames)
        V.toPrestructure V.toPrestructure
        (fun r => Sum.elim (fun b => e r (named(A) r b)) (copies 0 r))
        (fun r => Sum.elim (fun b => e r (named(A) r b)) (copies i r)) :=
      hind.sameTypeAt 0 i
    rw [hfirst] at htype
    intro m Δ φ names
    let old (j : Fin m) := Sum.elim (fun b => e (Δ j) (named(A) (Δ j) b))
      (fun b => e (Δ j) (named(C) (Δ j) b)) (names j)
    let new (j : Fin m) := Sum.elim (fun b => e (Δ j) (named(A) (Δ j) b)) (copies i (Δ j)) (names j)
    have hold (j : Fin m) : v (Δ j) (old j) = sourceRight (Δ j) (names j) := by
      dsimp only [old, sourceRight]
      cases names j <;> rfl
    have hnew (j : Fin m) : v (Δ j) (new j) = targetRight i (Δ j) (names j) := by
      dsimp only [new, targetRight]
      cases names j <;> rfl
    have heq := (v.map_formula φ old).symm.trans ((htype φ names).trans (v.map_formula φ new))
    change (φ.realize P.model.toPrestructure (fun j => v (Δ j) (old j))) =
      φ.realize P.model.toPrestructure (fun j => v (Δ j) (new j)) at heq
    simpa only [hold, hnew] using heq
  have hrightAutomorphism (i : ℕ) : ∃ σ : Isomorphism P.model.toPrestructure P.model.toPrestructure,
      ∀ r a, σ r (sourceRight r a) = targetRight i r a :=
    P.stronglyHomogeneous RightNames hsmallRight sourceRight (targetRight i) (hrightType i)
  choose σ hσ using hrightAutomorphism
  let sourceObjects (r : L.SortType) (a : RealizationNames r) :=
    Sum.elim (fun b => u r (named(R) r b)) (fun b => u r (named(X) r b)) a
  let targetObjects (i : ℕ) (r : L.SortType) (a : RealizationNames r) :=
    Sum.elim (fun b => v r (originalCopies i r b)) (fun b => g r (objects r b)) a
  have hobjectsType (i : ℕ) : ParameterInterpretationsHaveSameType
      P.model.toPrestructure P.model.toPrestructure sourceObjects (targetObjects i) := by
    intro m Δ φ names
    let old (j : Fin m) := Sum.elim (named(R) (Δ j)) (named(X) (Δ j)) (names j)
    let new (j : Fin m) := Sum.elim (fun b => f (Δ j) (originalCopies i (Δ j) b)) (objects (Δ j)) (names j)
    have hold (j : Fin m) : u (Δ j) (old j) = sourceObjects (Δ j) (names j) := by
      dsimp only [old, sourceObjects]
      cases names j <;> rfl
    have hnew (j : Fin m) : g (Δ j) (new j) = targetObjects i (Δ j) (names j) := by
      dsimp only [new, targetObjects]
      cases names j <;> rfl
    have heq := (u.map_formula φ old).symm.trans ((hobjects i φ names).trans (g.map_formula φ new))
    change (φ.realize P.model.toPrestructure (fun j => u (Δ j) (old j))) =
      φ.realize P.model.toPrestructure (fun j => g (Δ j) (new j)) at heq
    simpa only [hold, hnew] using heq
  have hobjectsAutomorphism (i : ℕ) : ∃ τ : Isomorphism P.model.toPrestructure P.model.toPrestructure,
      ∀ r a, τ r (sourceObjects r a) = targetObjects i r a :=
    P.stronglyHomogeneous RealizationNames hsmallRealization sourceObjects (targetObjects i) (hobjectsType i)
  choose τ hτ using hobjectsAutomorphism
  let throughC (i : ℕ) := (ElementaryEmbedding.ofIsomorphism (σ i)).comp u
  let throughX (i : ℕ) := (ElementaryEmbedding.ofIsomorphism (τ i)).comp u
  have hagreeRight (i : ℕ) (r : L.SortType) (b : U.Carrier r) (hb : b ∈ R r) :
      throughX i r b = throughC i r b := by
    let name : LiftedSubsetNames U R r := ULift.up ⟨b, hb⟩
    exact (hτ i r (.inl name)).trans (hσ i r (.inr (includeRight r name))).symm
  have hagreeObjects (i : ℕ) (r : L.SortType) (b : U.Carrier r) (hb : b ∈ A r ∪ X r) :
      throughX i r b = throughX 0 r b := by
    rcases hb with hb | hb
    · let name : LiftedSubsetNames U A r := ULift.up ⟨b, hb⟩
      exact ((hagreeRight i r b (hAR r hb)).trans (hσ i r (.inl name))).trans
        ((hagreeRight 0 r b (hAR r hb)).trans (hσ 0 r (.inl name))).symm
    · let name : LiftedSubsetNames U X r := ULift.up ⟨b, hb⟩
      exact (hτ i r (.inr name)).trans (hτ 0 r (.inr name)).symm
  refine ⟨P.model.toPrestructure, v, fun r a => throughX 0 r (named(H) r a), ?_⟩
  intro i k Δ φ names
  have hright (r : L.SortType) (b : LiftedSubsetNames U C r) :
      throughX i r (named(C) r b) = v r (copies i r b) :=
    (elementaryEmbeddings_eq_of_mem_definableClosure (throughX i) (throughC i)
      (hagreeRight i) b.down.2).trans (hσ i r (.inr b))
  have hleft (r : L.SortType) (b : LiftedSubsetNames U H r) :
      throughX i r (named(H) r b) = throughX 0 r (named(H) r b) :=
    elementaryEmbeddings_eq_of_mem_definableClosure (throughX i) (throughX 0) (hagreeObjects i) b.down.2
  have hvalue (r : L.SortType) (b : LiftedSubsetNames U C r ⊕ LiftedSubsetNames U H r) :
      throughX i r (Sum.elim (named(C) r) (named(H) r) b) =
        Sum.elim (fun a => v r (copies i r a)) (fun a => throughX 0 r (named(H) r a)) b := by
    cases b with
    | inl a => exact hright r a
    | inr a => exact hleft r a
  have hφ := (throughX i).map_formula φ (fun j => Sum.elim (named(C) (Δ j)) (named(H) (Δ j)) (names j))
  change _ = φ.realize P.model.toPrestructure
    (fun j => throughX i (Δ j) (Sum.elim (named(C) (Δ j)) (named(H) (Δ j)) (names j))) at hφ
  simpa only [hvalue] using hφ

/-- In the small-parameter setting, adjoining the real definable closures
on both sides is equivalent to the original nondividing assertion. -/
theorem familyDoesNotDivideOverInExtensions_iff_definableClosure
    {A R X : ∀ r, Set (U.Carrier r)} (hAR : ∀ r, A r ⊆ R r)
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hC : Cardinal.mk (Σ r, LiftedSubsetNames U (definableClosure U R) r) < κ) :
    FamilyDoesNotDivideOverInExtensions (U := U) named(A) named(R) named(X) ↔
      FamilyDoesNotDivideOverInExtensions (U := U) named(A)
        named(definableClosure U R) named(definableClosure U (fun r => A r ∪ X r)) := by
  constructor
  · exact fun h => h.definableClosure hAR
  · intro h
    let includeRight := CompleteTypeSpace.subsetNameInclusion (U := U) (subset_definableClosure U R)
    have hR : Cardinal.mk (Σ r, LiftedSubsetNames U R r) < κ := by
      let lift (i : Σ r, LiftedSubsetNames U R r) : Σ r, LiftedSubsetNames U (definableClosure U R) r :=
        ⟨i.1, includeRight i.1 i.2⟩
      have hinjective : Function.Injective lift := by
        rintro ⟨r, a⟩ ⟨s, b⟩ heq
        have hrs := congrArg Sigma.fst heq
        change r = s at hrs
        subst s
        have hab := eq_of_heq (Sigma.ext_iff.mp heq).2
        exact congrArg (Sigma.mk r) (ULift.down_injective (Subtype.ext (congrArg (fun n => n.down.1) hab)))
      exact (Cardinal.mk_le_of_injective hinjective).trans_lt hC
    let includeLeft := CompleteTypeSpace.subsetNameInclusion (U := U)
      (A := X) (D := definableClosure U (fun r => A r ∪ X r))
      (fun r _ hb => subset_definableClosure U (fun r => A r ∪ X r) r (Or.inr hb))
    exact (h.restrictParameters hsat hhom hcountable hA hR hC includeRight).restrictObjects includeLeft

end ContinuousLogic
