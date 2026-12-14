import ConditionalKernelsNondividing.GlobalTypeCanonicalBase
import ConditionalKernelsNondividing.CountableQuotientRealization
import ConditionalKernelsNondividing.Stationarity

/-! Invariance and algebraic-closure restriction in countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace
open CountableDefinableMetricQuotient (ProfileSpace prefixContext prefixEvaluation eq_of_prefixEvaluation_eq)

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} {M : Prestructure.{u, v, w, x} L}
  (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)

/-- An automorphism of the expansion restricts to the original real language. -/
def restrictAutomorphism (τ : Isomorphism (expand F δ h) (expand F δ h)) : Isomorphism M M where
  toFun s p := τ (.inl s) p
  isometry s := τ.isometry (.inl s)
  map_function f b := τ.map_function (.real f) b
  map_predicate r b := τ.map_predicate (.real r) b
  bijective s := τ.bijective (.inl s)

include hδ in
private theorem automorphism_ext_of_agree_on_real
    {σ τ : Isomorphism (expand F δ h) (expand F δ h)}
    (he : ∀ s p, σ (.inl s) p = τ (.inl s) p) : σ = τ := by
  have hpoint : ∀ s p, σ s p = τ s p := by
    intro s p
    cases s with
    | inl r => exact he r p
    | inr i =>
      apply eq_of_prefixEvaluation_eq (h i) (hδ i)
      intro n b
      let c : M.Assignment (prefixContext (F.domain i) n) :=
        fun j => (σ.toEquiv (.inl (prefixContext (F.domain i) n j))).symm (b j)
      have hc (j : Fin n) : σ (.inl (prefixContext (F.domain i) n j)) (c j) = b j :=
        (σ.toEquiv _).apply_symm_apply _
      have hargs (ρ : Isomorphism (expand F δ h) (expand F δ h))
          (hr : ∀ j : Fin n, ρ (.inl (prefixContext (F.domain i) n j)) (c j) = b j) :
          ρ.toEmbedding.mapAssignment
            (Γ := Fin.cons (.inr i) (Sum.inl ∘ prefixContext (F.domain i) n)) (Fin.cons p c) =
            Fin.cons (ρ (.inr i) p) b := by
        funext j
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact hr j
      have heval (ρ : Isomorphism (expand F δ h) (expand F δ h))
          (hr : ∀ j : Fin n, ρ (.inl (prefixContext (F.domain i) n j)) (c j) = b j) :
          prefixEvaluation p c = prefixEvaluation (ρ (.inr i) p) b := by
        change (expand F δ h).predicateInterpretation (.evaluate i n) (Fin.cons p c) =
          (expand F δ h).predicateInterpretation (.evaluate i n) (Fin.cons (ρ (.inr i) p) b)
        exact (ρ.map_predicate (.evaluate i n) (Fin.cons p c)).trans
          (congrArg ((expand F δ h).predicateInterpretation (.evaluate i n)) (hargs ρ hr))
      exact (heval σ hc).symm.trans (heval τ (fun j => (he _ _).symm.trans (hc j)))
  have hEmb := congrArg ElementaryEmbedding.toEmbedding
    (ElementaryEmbedding.ext (f := ElementaryEmbedding.ofIsomorphism σ)
      (g := ElementaryEmbedding.ofIsomorphism τ) hpoint)
  cases σ
  cases τ
  congr

/-- Every automorphism of the expansion is the lift of its real restriction. -/
theorem mapAutomorphism_restrictAutomorphism (τ : Isomorphism (expand F δ h) (expand F δ h)) :
    mapAutomorphism F δ h hδ (restrictAutomorphism F δ h τ) = τ := by
  apply automorphism_ext_of_agree_on_real F δ h hδ
  exact (mapAutomorphism_isCodeLift F δ h hδ (restrictAutomorphism F δ h τ)).1

/-- A real parameter set regarded as a subset of the expansion. -/
def realBase (A : ∀ s, Set (M.Carrier s)) : (s : (signature F).SortType) → Set ((expand F δ h).Carrier s)
  | .inl r => A r
  | .inr _ => ∅

theorem restrictAutomorphism_fixes (τ : Isomorphism (expand F δ h) (expand F δ h))
    {A : ∀ s, Set (M.Carrier s)} (hτ : τ.Fixes (realBase F δ h A)) :
    (restrictAutomorphism F δ h τ).Fixes A :=
  fun r p hp => hτ (.inl r) p hp

section AlgebraicClosure

variable {U : Structure.{u, v, w, x} L} {n : ℕ} {Γ : Context L n}
  (δU : Distances F U.toPrestructure) (hU : Approximates F δU) (hδU : IsPseudometric F δU)

local notation "V" => expandStructure F U δU hU
local notation "E" => Structure.toPrestructure V
local notation "Areal(" A ")" => realBase F δU hU A
local notation "TypesOver(" A ")" => CompleteTypeSpace E (liftedSubsetParameter V A) (Sum.inl ∘ Γ)
local notation "restrictTo(" A ")" => parameterRestriction (liftedSubsetParameter V A) E (fun _ p => p)

/-- A global real type invariant over a real base remains invariant in the full expansion. -/
theorem isInvariantOver_realBase_interpretType
    {A : ∀ s, Set (U.Carrier s)} {q : OverModel U.toPrestructure Γ}
    (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    IsInvariantOver (liftedSubsetParameter V Areal(A)) (interpretType F δU hU hδU q) := by
  intro τ hτ
  let σ := restrictAutomorphism F δU hU τ
  have hfix : σ.Fixes A :=
    restrictAutomorphism_fixes F δU hU τ (fun s p hp => hτ s (ULift.up ⟨p, hp⟩))
  have hσq : pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q = q := by
    apply CompleteTypeSpace.ext
    intro φ
    rw [pullbackAlong_val]
    exact hq σ (fun r p => hfix r p.down.1 p.down.2) φ
  have hτq := interpretType_fixed_of_fixed F δU hU hδU σ q hσq
  change pullbackAlong (ElementaryEmbedding.ofIsomorphism
    (mapAutomorphism F δU hU hδU (restrictAutomorphism F δU hU τ)))
      (interpretType F δU hU hδU q) = interpretType F δU hU hδU q at hτq
  rw [mapAutomorphism_restrictAutomorphism] at hτq
  intro φ
  have hval := congrFun (congrArg Subtype.val hτq) φ
  rw [pullbackAlong_val] at hval
  exact hval

/-- Invariance over a real base can be checked on either side of real restriction and interpretation. -/
theorem isInvariantOver_realBase_interpretType_iff
    {A : ∀ s, Set (U.Carrier s)} {q : OverModel U.toPrestructure Γ} :
    IsInvariantOver (liftedSubsetParameter V Areal(A)) (interpretType F δU hU hδU q) ↔
      IsInvariantOver (liftedSubsetParameter U A) q := by
  refine ⟨?_, isInvariantOver_realBase_interpretType F δU hU hδU⟩
  intro hq σ hσ
  let τ := mapAutomorphism F δU hU hδU σ
  have hτ : ∀ s p, τ s (liftedSubsetParameter V Areal(A) s p) = liftedSubsetParameter V Areal(A) s p := by
    intro s p
    cases s with
    | inl r =>
      exact ((mapAutomorphism_isCodeLift F δU hU hδU σ).1 r p.down.1).trans
        (hσ r (ULift.up ⟨p.down.1, p.down.2⟩))
    | inr i => exact False.elim p.down.2
  have hfixed := (interpretType_fixed_iff F δU hU hδU σ q).mp (by
    apply CompleteTypeSpace.ext
    intro φ
    rw [pullbackAlong_val]
    exact hq τ hτ φ)
  intro φ
  have hval := congrFun (congrArg Subtype.val hfixed) φ
  rw [pullbackAlong_val] at hval
  exact hval

/-- In a saturated strongly homogeneous quotient expansion, the interpreted restriction to the real
base has exactly one extension to its algebraic closure, including the imaginary sorts. -/
theorem eq_restrictInterpreted_algebraicClosure_of_invariant
    [∀ r, CompleteSpace (U.Carrier r)]
    {κ : Cardinal.{max u v w a x}} (hsat : IsSaturated E κ) (hhom : IsStronglyHomogeneous V κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames V Areal(A) s) < κ)
    (hacl : Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V Areal(A)) s) < κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {p : TypesOver(algebraicClosure V Areal(A))}
    (hp : subsetRestriction (subset_algebraicClosure V Areal(A)) p =
      restrictTo(Areal(A)) (interpretType F δU hU hδU q)) :
    p = restrictTo(algebraicClosure V Areal(A)) (interpretType F δU hU hδU q) := by
  letI : ∀ s, CompleteSpace ((V).Carrier s) := fun s =>
    match s with
    | .inl r => inferInstanceAs (CompleteSpace (U.Carrier r))
    | .inr i => inferInstanceAs (CompleteSpace (ProfileSpace U.toPrestructure (δU i)))
  exact eq_restrictGlobal_algebraicClosure_of_invariant hsat hhom hinfinite Areal(A) hA hacl
    (isInvariantOver_realBase_interpretType F δU hU hδU hq) hp

/-- Saturation and strong homogeneity of the real model give uniqueness of the interpreted
extension to the small algebraic closure in its quotient expansion. -/
theorem eq_restrictInterpreted_algebraicClosure_of_real_saturation
    [∀ r, CompleteSpace (U.Carrier r)]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hacl : Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V Areal(A)) s) < Cardinal.lift.{a} κ)
    {q : OverModel U.toPrestructure Γ} (hq : IsInvariantOver (liftedSubsetParameter U A) q)
    {p : TypesOver(algebraicClosure V Areal(A))}
    (hp : subsetRestriction (subset_algebraicClosure V Areal(A)) p =
      restrictTo(Areal(A)) (interpretType F δU hU hδU q)) :
    p = restrictTo(algebraicClosure V Areal(A)) (interpretType F δU hU hδU q) := by
  letI : ∀ s, CompleteSpace ((V).Carrier s) := fun s =>
    match s with
    | .inl r => inferInstanceAs (CompleteSpace (U.Carrier r))
    | .inr i => inferInstanceAs (CompleteSpace (ProfileSpace U.toPrestructure (δU i)))
  have hrealize : Function.Surjective
      (realizedType (domain := Sum.inl ∘ Γ) E (liftedSubsetParameter V (algebraicClosure V Areal(A)))) := by
    exact realizedType_surjective_real_of_isSaturated F δU hU hδU hsat hκ
      (liftedSubsetParameter V (algebraicClosure V Areal(A))) (by
        have hlift : Cardinal.lift.{max u v w x}
            (Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V Areal(A)) s)) <
            Cardinal.lift.{max u v w x} (Cardinal.lift.{a} κ) := Cardinal.lift_lt.2 hacl
        simpa only [Cardinal.lift_lift] using hlift)
  refine eq_restrictGlobal_algebraicClosure_of_invariant_of_realized (U := V) (Γ := Sum.inl ∘ Γ)
    Areal(A) hrealize ?_ (isInvariantOver_realBase_interpretType F δU hU hδU hq) hp
  intro b c hbc
  let embedName (s : L.SortType) (p : LiftedSubsetNames U A s) : LiftedSubsetNames V Areal(A) (.inl s) :=
    ULift.up ⟨p.down.1, p.down.2⟩
  have hbcReal : TuplesHaveSameTypeOver U A Γ (fun j => b j) (fun j => c j) := by
    apply CompleteTypeSpace.ext
    intro φ
    have hv := congrFun (congrArg Subtype.val hbc) ((realLanguage F).liftParameterizedFormula embedName φ)
    exact ((realLanguage F).value_liftParameterizedFormula E embedName φ (liftedSubsetParameter V Areal(A)) b).symm.trans
      (hv.trans ((realLanguage F).value_liftParameterizedFormula E embedName φ (liftedSubsetParameter V Areal(A)) c))
  obtain ⟨σ, hfix, hσ⟩ :=
    (tuplesHaveSameTypeOver_iff_exists_automorphism hhom hκ.le A Γ (fun j => b j) (fun j => c j) hA).mp hbcReal
  let τ := mapAutomorphism F δU hU hδU σ
  have hlift := (mapAutomorphism_isCodeLift F δU hU hδU σ).1
  refine ⟨τ, ?_, ?_⟩
  · intro s p hp
    cases s with
    | inl r => exact (hlift r p).trans (hfix r p hp)
    | inr i => exact False.elim hp
  · funext j
    exact (hlift (Γ j) (b j)).trans (congrFun hσ j)

end AlgebraicClosure

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily

namespace ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L} {n : ℕ} {Γ : Context L n}
  {q : OverModel U.toPrestructure Γ} (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates
local notation "Areal(" A ")" => realBase R.schema R.distances R.approximates A

/-- The canonical parameters of a real-base-invariant type lie in that base's definable closure
in the saturated strongly homogeneous expansion containing them. -/
theorem canonicalParameter_mem_definableClosure_realBase
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated R.expansion κ) (hhom : IsStronglyHomogeneous V κ) (hinfinite : Cardinal.aleph0 ≤ κ)
    (A : ∀ s, Set (U.Carrier s)) (hA : Cardinal.mk (Σ s, LiftedSubsetNames V Areal(A) s) < κ)
    (hq : IsInvariantOver (liftedSubsetParameter U A) q) (θ : FormulaSchema Γ) :
    R.canonicalParameter θ ∈ definableClosure V Areal(A) (.inr θ) := by
  apply automorphismFixedPoints_subset_definableClosure hsat hhom hinfinite _ _ hA
  intro τ hτ
  let σ := restrictAutomorphism R.schema R.distances R.approximates τ
  have hfix := restrictAutomorphism_fixes R.schema R.distances R.approximates τ hτ
  have hθ := (R.isInvariantOver_iff_fixes_canonicalBase (liftedSubsetParameter U A)).mp hq σ
    (fun r p => hfix r p.down.1 p.down.2) θ
  change (mapAutomorphism R.schema R.distances R.approximates R.distances_isPseudometric
    (restrictAutomorphism R.schema R.distances R.approximates τ)) (.inr θ) (R.canonicalParameter θ) = _ at hθ
  rwa [mapAutomorphism_restrictAutomorphism] at hθ

end ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation
