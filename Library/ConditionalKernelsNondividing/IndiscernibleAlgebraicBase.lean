import ConditionalKernelsNondividing.IndiscernibleCompactEvaluations
import ContinuousLogic.Types.DefinableMaps
import ConditionalKernelsNondividing.IndiscernibleDefinableBase
import ContinuousLogic.Types.AlgebraicElementaryExtension
import ContinuousLogic.Types.AlgebraicTransitivity

/-! Adjoining algebraic parameters to an indiscernibility base.

Only the finitely many occurrences of the added parameters are turned into
object variables. Their actual values are an algebraic tuple, so the compact
evaluation theorem applies without any size bound on the added family.
-/

namespace ContinuousLogic

open Set ParameterizedFormulaCondition

noncomputable section

universe u v w x z

private theorem algebraicBase_lookup_dependent_map
    {L : Signature.{u, v, w}} {arity : ℕ} {domain : Context L arity}
    {First Second : L.SortType → Type*}
    (map : ∀ sort, First sort → Second sort) (names : Assignment First domain)
    {sort : L.SortType} (vbl : Context.Variable domain sort) :
    vbl.lookup (fun i => map _ (names i)) = map sort (vbl.lookup names) := by
  cases vbl
  rfl

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {Base Names : L.SortType → Type (max u v w x)} {Extra : L.SortType → Type z}

/-- A finite comparison over algebraic parameters needs homogeneity only
for the original base together with the corresponding pair of blocks. -/
theorem IsIndiscernibleOver.sameTypeOver_algebraicParameters_of_stronglyHomogeneous
    {κ : Cardinal.{max u v w x}} (hhom : IsStronglyHomogeneous U κ)
    (base : ∀ sort, Base sort → U.Carrier sort)
    (extra : ∀ sort, Extra sort → U.Carrier sort)
    (halg : ∀ sort name, extra sort name ∈ algebraicClosure U (fun r => range (base r)) sort)
    {copies : ℕ → ∀ sort, Names sort → U.Carrier sort}
    (hind : IsIndiscernibleOver base copies)
    {k : ℕ}
    (hsmall : Cardinal.mk (Σ sort, Base sort ⊕ (Fin (k + k) × Names sort)) < κ)
    (first second : Fin k → ℕ) (hfirst : StrictMono first) (hsecond : StrictMono second) :
    ParameterInterpretationsHaveSameType (Parameters := fun sort => Extra sort ⊕ (Fin k × Names sort))
      U.toPrestructure U.toPrestructure
      (fun sort => Sum.elim (extra sort) (fun name => copies (first name.1) sort name.2))
      (fun sort => Sum.elim (extra sort) (fun name => copies (second name.1) sort name.2)) := by
  intro m Δ φ names
  let helper : ParameterizedFormula L Extra Δ := {
    formulaArity := m
    formulaDomain := Δ
    source := fun j => match names j with
      | .inl name => .parameter name
      | .inr _ => .variable (.ofIndex j)
    formula := φ }
  let conditions := helper.singletonExactFamily
  let tuple := helper.parameterVariableAssignment U.toPrestructure extra
  let converted : ParameterizedFormula L (fun sort => Base sort ⊕ (Fin k × Names sort))
      helper.parameterVariableDomain := {
    formulaArity := m
    formulaDomain := Δ
    source := fun j => match hname : names j with
      | .inl name => .variable (parameterOccurrenceVariable conditions 0 j name (by
          change helper.source j = .parameter name
          simp only [helper, hname]))
      | .inr name => .parameter (.inr name)
    formula := φ }
  let parameter (block : Fin k → ℕ) (sort : L.SortType) :=
    Sum.elim (base sort) (fun name : Fin k × Names sort => copies (block name.1) sort name.2)
  have hvalue (block : Fin k → ℕ) :
      converted.value U.toPrestructure (parameter block) tuple =
        φ.realize U.toPrestructure
          (fun j => Sum.elim (extra (Δ j))
            (fun name => copies (block name.1) (Δ j) name.2) (names j)) := by
    unfold ParameterizedFormula.value
    congr 1
    funext j
    change (converted.source j).value U.toPrestructure (parameter block) tuple = _
    dsimp only [converted]
    split
    next name hname =>
      simp only [TupleVariableSource.value]
      change Context.Variable.lookup
          (fun i => extra _ (parameterOccurrenceNames conditions i)) _ = _
      rw [algebraicBase_lookup_dependent_map extra]
      have hsource : (conditions 0).source j = .parameter name := by
        change helper.source j = .parameter name
        simp only [helper, hname]
      exact (congrArg (extra (Δ j))
        (lookup_parameterOccurrenceVariable_names conditions 0 j name hsource)).trans
          (by simp only [hname, Sum.elim_inl])
    next name hname =>
      simp only [TupleVariableSource.value, parameter, Sum.elim_inr, hname]
  have htuple : ∀ i, tuple i ∈
      algebraicClosure U (fun sort => range (base sort)) (helper.parameterVariableDomain i) := by
    intro i
    exact halg _ (parameterOccurrenceNames conditions i)
  exact (hvalue first).symm.trans
    ((hind.formula_value_eq_of_algebraicTuple hhom base hsmall converted
      first second hfirst hsecond tuple htuple).trans (hvalue second))

/-- In a strongly homogeneous structure, indiscernibility over a base
persists over any family algebraic over that base. No smallness of the added
family, stability, or saturation is needed. -/
theorem IsIndiscernibleOver.of_algebraicParameters_of_stronglyHomogeneous
    {κ : Cardinal.{max u v w x}} (hhom : IsStronglyHomogeneous U κ)
    (base : ∀ sort, Base sort → U.Carrier sort)
    (hsmall : ∀ k : ℕ,
      Cardinal.mk (Σ sort, Base sort ⊕ (Fin (k + k) × Names sort)) < κ)
    (extra : ∀ sort, Extra sort → U.Carrier sort)
    (halg : ∀ sort name, extra sort name ∈ algebraicClosure U (fun r => range (base r)) sort)
    {copies : ℕ → ∀ sort, Names sort → U.Carrier sort}
    (hind : IsIndiscernibleOver base copies) : IsIndiscernibleOver extra copies := by
  intro k first second hfirst hsecond
  exact hind.sameTypeOver_algebraicParameters_of_stronglyHomogeneous hhom base extra halg
    (hsmall k) first second hfirst hsecond

/-- In an elementary extension, indiscernibility over a complete source
base persists over all source parameters algebraic over it. No cardinality,
saturation, homogeneity, or stability hypothesis is imposed on either model. -/
theorem IsIndiscernibleOver.of_source_algebraicParameters
    {V : Structure.{u, v, w, x} L} [∀ sort, CompleteSpace (U.Carrier sort)]
    (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (base : ∀ sort, Base sort → U.Carrier sort) (extra : ∀ sort, Extra sort → U.Carrier sort)
    (halg : ∀ sort name, extra sort name ∈ algebraicClosure U (fun r => range (base r)) sort)
    {copies : ℕ → ∀ sort, Names sort → V.Carrier sort}
    (hind : IsIndiscernibleOver (fun sort name => e sort (base sort name)) copies) :
    IsIndiscernibleOver (fun sort name => e sort (extra sort name)) copies := by
  intro k first second hfirst hsecond
  let C (sort : L.SortType) := Base sort ⊕ (Fin (k + k) × Names sort)
  let bound := max Cardinal.aleph0 (Cardinal.mk (Σ sort, C sort))
  let κ := Order.succ bound
  have huncountable : Cardinal.aleph0 < κ :=
    (le_max_left _ _).trans_lt (Order.lt_succ bound)
  have hsmall : Cardinal.mk (Σ sort, C sort) < κ :=
    (le_max_right _ _).trans_lt (Order.lt_succ bound)
  have hmodels : Theory.Models (∅ : Theory L) V.toPrestructure := by
    intro _ hmem
    exact False.elim hmem
  let P := HomogeneousChainConstruction.universalDomain V ∅ hmodels κ huncountable.le
  let g := HomogeneousChainConstruction.universalDomainEmbedding V ∅ hmodels κ huncountable.le
  let through := g.comp e
  letI (sort : L.SortType) : CompleteSpace (P.model.Carrier sort) :=
    P.saturated.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp huncountable) sort
  have himage : through.parameterImage (fun sort => range (base sort)) =
      (fun sort => range (fun name => through sort (base sort name))) := by
    funext sort
    ext point
    constructor
    · rintro ⟨value, ⟨name, rfl⟩, rfl⟩
      exact ⟨name, rfl⟩
    · rintro ⟨name, rfl⟩
      exact ⟨base sort name, ⟨name, rfl⟩, rfl⟩
  have htransferred : ∀ sort name, through sort (extra sort name) ∈
      algebraicClosure P.model (fun r => range (fun name => through r (base r name))) sort := by
    intro sort name
    have h := through.map_mem_algebraicClosure (fun r => range (base r)) sort
      (extra sort name) (halg sort name)
    rwa [himage] at h
  have hindP : IsIndiscernibleOver (fun sort name => through sort (base sort name))
      (fun i sort name => g sort (copies i sort name)) := by
    intro n left right hleft hright m Δ φ names
    let source (j : Fin m) := Sum.elim (fun name => e (Δ j) (base (Δ j) name))
      (fun name => copies (left name.1) (Δ j) name.2) (names j)
    let target (j : Fin m) := Sum.elim (fun name => e (Δ j) (base (Δ j) name))
      (fun name => copies (right name.1) (Δ j) name.2) (names j)
    have h := (g.map_formula φ source).symm.trans
      ((hind n left right hleft hright φ names).trans (g.map_formula φ target))
    convert h using 1 <;> congr 1 <;> funext j <;>
      dsimp only [source, target, Embedding.mapAssignment] <;> cases names j <;> rfl
  intro m Δ φ names
  let source (j : Fin m) := Sum.elim (fun name => e (Δ j) (extra (Δ j) name))
    (fun name => copies (first name.1) (Δ j) name.2) (names j)
  let target (j : Fin m) := Sum.elim (fun name => e (Δ j) (extra (Δ j) name))
    (fun name => copies (second name.1) (Δ j) name.2) (names j)
  have h := hindP.sameTypeOver_algebraicParameters_of_stronglyHomogeneous
    P.stronglyHomogeneous (fun sort name => through sort (base sort name))
    (fun sort name => through sort (extra sort name)) htransferred hsmall first second hfirst hsecond
      φ names
  have hP : φ.realize P.model.toPrestructure (fun j => g (Δ j) (source j)) =
      φ.realize P.model.toPrestructure (fun j => g (Δ j) (target j)) := by
    convert h using 1 <;> congr 1 <;> funext j <;>
      dsimp only [source, target, Embedding.mapAssignment] <;> cases names j <;> rfl
  exact (g.map_formula φ source).trans (hP.trans (g.map_formula φ target).symm)

/-- The internal algebraic-base theorem has no size or homogeneity bound
when the source sorts are complete. -/
theorem IsIndiscernibleOver.of_algebraicParameters
    [∀ sort, CompleteSpace (U.Carrier sort)]
    (base : ∀ sort, Base sort → U.Carrier sort) (extra : ∀ sort, Extra sort → U.Carrier sort)
    (halg : ∀ sort name, extra sort name ∈ algebraicClosure U (fun r => range (base r)) sort)
    {copies : ℕ → ∀ sort, Names sort → U.Carrier sort}
    (hind : IsIndiscernibleOver base copies) : IsIndiscernibleOver extra copies :=
  hind.of_source_algebraicParameters (ElementaryEmbedding.id U.toPrestructure) base extra halg

end

end ContinuousLogic
