import ConditionalKernelsNondividing.IndiscernibleLift
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Finite character for a many-sorted family of arbitrary cardinality. -/

namespace ContinuousLogic

open Filter Set

universe u v w x y z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {Base Right Left : L.SortType → Type (max u v w x)}

/-- A named family is nondividing if each indiscernible sequence of
parameter copies has one simultaneous realization of the entire family
type in an elementary extension. -/
def FamilyDoesNotDivideOverInExtensions
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Right r → U.Carrier r)
    (objects : ∀ r, Left r → U.Carrier r) : Prop :=
  ∀ (V : Structure.{u, v, w, x} L) (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
    (copies : ℕ → ∀ r, Right r → V.Carrier r),
    copies 0 = (fun r a => e r (parameter r a)) →
    IsIndiscernibleOver (fun r a => e r (base r a)) copies →
    ∃ (W : Prestructure.{u, v, w, max u v w x} L)
      (f : ElementaryEmbedding V.toPrestructure W) (image : ∀ r, Left r → W.Carrier r),
      ∀ i, ParameterInterpretationsHaveSameType (Parameters := fun r => Right r ⊕ Left r)
        U.toPrestructure W
        (fun r => Sum.elim (parameter r) (objects r))
        (fun r => Sum.elim (fun a => f r (copies i r a)) (image r))

private def formulaSourceName {n : ℕ} {Γ : Context L n}
    (selected : Assignment Left Γ) {r : L.SortType} :
    TupleVariableSource Γ Right r → Right r ⊕ Left r
  | .variable v => .inr (v.lookup selected)
  | .parameter a => .inl a

private theorem eval_formulaSourceName {N : Prestructure.{u, v, w, y} L}
    {n : ℕ} {Γ : Context L n} (selected : Assignment Left Γ)
    (param : ∀ r, Right r → N.Carrier r) (family : ∀ r, Left r → N.Carrier r)
    {r : L.SortType} (s : TupleVariableSource Γ Right r) :
    Sum.elim (param r) (family r) (formulaSourceName selected s) =
      s.value N param (fun j => family (Γ j) (selected j)) := by
  cases s with
  | «variable» v => cases v; rfl
  | parameter a => rfl

/-- Nondividing of a family implies nondividing of each finite selection
from that family. -/
theorem FamilyDoesNotDivideOverInExtensions.finiteSelection
    {base : ∀ r, Base r → U.Carrier r} {parameter : ∀ r, Right r → U.Carrier r}
    {objects : ∀ r, Left r → U.Carrier r} (h : FamilyDoesNotDivideOverInExtensions base parameter objects)
    {n : ℕ} {Γ : Context L n} (selected : Assignment Left Γ) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (U := U) base
      (CompleteTypeSpace.realizedType U.toPrestructure parameter (fun i => objects (Γ i) (selected i))) := by
  intro V e copies hfirst hind
  obtain ⟨W, f, image, htype⟩ := h V e copies hfirst hind
  refine ⟨W, f, fun i => image (Γ i) (selected i), fun i => ?_⟩
  funext φ
  have hφ := htype i φ.formula (fun j => formulaSourceName selected (φ.source j))
  change φ.value W (fun r a => f r (copies i r a)) (fun j => image (Γ j) (selected j)) =
    φ.value U.toPrestructure parameter (fun j => objects (Γ j) (selected j))
  have hleft : φ.assignment W (fun r a => f r (copies i r a)) (fun j => image (Γ j) (selected j)) =
      fun j => Sum.elim (fun a => f (φ.formulaDomain j) (copies i (φ.formulaDomain j) a))
        (image (φ.formulaDomain j)) (formulaSourceName selected (φ.source j)) :=
    funext fun j => (eval_formulaSourceName selected (fun r a => f r (copies i r a)) image (φ.source j)).symm
  have hright : φ.assignment U.toPrestructure parameter (fun j => objects (Γ j) (selected j)) =
      fun j => Sum.elim (parameter (φ.formulaDomain j)) (objects (φ.formulaDomain j))
        (formulaSourceName selected (φ.source j)) :=
    funext fun j => (eval_formulaSourceName selected parameter objects (φ.source j)).symm
  rw [ParameterizedFormula.value, ParameterizedFormula.value, hleft, hright]
  exact hφ.symm

namespace ReducedProduct

/-- A family of elementary embeddings from a common source induces an
elementary embedding of that source in the completed reduced product. -/
noncomputable def elementaryEmbeddingOfFactors
    {I : Type z} (D : Ultrafilter I) (N : I → Prestructure.{u, v, w, y} L)
    {M : Prestructure.{u, v, w, x} L} (e : ∀ i, ElementaryEmbedding M (N i)) :
    ElementaryEmbedding M (completedReducedProduct D N).toPrestructure := by
  let g : Embedding M (rawPrestructure D N) :=
    { toFun := fun r a i => e i r a
      isometry := by
        intro r
        rw [isometry_iff_nndist_eq]
        intro a b
        change representativeNNDist D N r (fun i => e i r a) (fun i => e i r b) = nndist a b
        rw [representativeNNDist]
        exact (BoundedNNRealUltralimit.congr (hb := fun _ => M.diameter_le r a b)
          (Eventually.of_forall fun i => ((e i).toEmbedding.isometry r).nndist_eq a b)).trans
            (BoundedNNRealUltralimit.const D (L.metricBound r) (nndist a b) (M.diameter_le r a b))
      map_function := by
        intro k Δ r symbol args
        funext i
        exact (e i).toEmbedding.map_function symbol args
      map_predicate := by
        intro k Δ symbol args
        change _ = TruthValue.ultralimit D (fun i =>
          (N i).predicateInterpretation symbol ((e i).toEmbedding.mapAssignment args))
        exact (Ultralimit.const D _).symm.trans (Ultralimit.congr
          (Eventually.of_forall fun i => (e i).toEmbedding.map_predicate symbol args)) }
  let ge : ElementaryEmbedding M (rawPrestructure D N) :=
    ⟨g, by
      intro k Δ φ a
      rw [formula_realize_raw]
      change _ = TruthValue.ultralimit D (fun i => φ.realize (N i) ((e i).toEmbedding.mapAssignment a))
      exact (Ultralimit.const D _).symm.trans
        (Ultralimit.congr (Eventually.of_forall fun i => (e i).map_formula φ a))⟩
  exact ((rawPrestructure D N).completionElementaryEmbedding).comp ge

@[simp]
theorem elementaryEmbeddingOfFactors_apply
    {I : Type z} (D : Ultrafilter I) (N : I → Prestructure.{u, v, w, y} L)
    {M : Prestructure.{u, v, w, x} L} (e : ∀ i, ElementaryEmbedding M (N i))
    (r : L.SortType) (a : M.Carrier r) :
    elementaryEmbeddingOfFactors D N e r a =
      (rawPrestructure D N).completionEmbedding r (fun i => e i r a) :=
  rfl

end ReducedProduct

private theorem cast_family_value {Carrier : L.SortType → Type*}
    (family : ∀ r, Left r → Carrier r) {first second : Σ r, Left r} (h : first = second) :
    (congrArg Sigma.fst h ▸ family first.1 first.2) = family second.1 second.2 := by
  cases h
  rfl

/-- Nondividing for an arbitrary named family has finite character in the
object coordinates. An ultrafilter on its finite fragments combines the
finite-tuple witnesses for a fixed sequence of parameter copies. -/
theorem familyDoesNotDivideOverInExtensions_iff_finiteSelection
    (base : ∀ r, Base r → U.Carrier r) (parameter : ∀ r, Right r → U.Carrier r)
    (objects : ∀ r, Left r → U.Carrier r) :
    FamilyDoesNotDivideOverInExtensions base parameter objects ↔
      ∀ {n : ℕ} {Γ : Context L n} (selected : Assignment Left Γ),
        CompleteTypeSpace.DoesNotDivideOverInExtensions (U := U) base
          (CompleteTypeSpace.realizedType U.toPrestructure parameter (fun i => objects (Γ i) (selected i))) := by
  constructor
  · intro h _ _ selected
    exact h.finiteSelection selected
  · intro hfinite V e copies hfirst hind
    classical
    let Fragments := Finset (Σ r, Left r)
    let enumerate (F : Fragments) := Fintype.equivFin (↥F)
    let tag (F : Fragments) (i : Fin (Fintype.card (↥F))) : Σ r, Left r := ((enumerate F).symm i).1
    let Γ (F : Fragments) : Context L (Fintype.card (↥F)) := fun i => (tag F i).1
    let selected (F : Fragments) : Assignment Left (Γ F) := fun i => (tag F i).2
    have hwitness (F : Fragments) :
        ∃ (W : Prestructure.{u, v, w, max u v w x} L)
          (f : ElementaryEmbedding V.toPrestructure W) (a : W.Assignment (Γ F)),
          ∀ i, realizedCompleteTypeProfile W (fun r b => f r (copies i r b)) a =
            realizedCompleteTypeProfile U.toPrestructure parameter
              (fun j => objects (Γ F j) (selected F j)) :=
      hfinite (selected F) V e copies hfirst hind
    choose models embeddings tuples htuples using hwitness
    let coordinate (F : Fragments) (r : L.SortType) (b : Left r) (hb : Sigma.mk r b ∈ F) :=
      enumerate F ⟨⟨r, b⟩, hb⟩
    have htag (F : Fragments) (r : L.SortType) (b : Left r) (hb : Sigma.mk r b ∈ F) :
        tag F (coordinate F r b hb) = ⟨r, b⟩ :=
      congrArg Subtype.val ((enumerate F).symm_apply_apply ⟨⟨r, b⟩, hb⟩)
    let variableOf (F : Fragments) (r : L.SortType) (b : Left r) (hb : Sigma.mk r b ∈ F) :
        Context.Variable (Γ F) r := by
      have hsort : Γ F (coordinate F r b hb) = r := congrArg Sigma.fst (htag F r b hb)
      exact hsort ▸ Context.Variable.ofIndex (coordinate F r b hb)
    have hlookup (F : Fragments) (r : L.SortType) (b : Left r) (hb : Sigma.mk r b ∈ F) :
        (variableOf F r b hb).lookup (fun j => objects (Γ F j) (selected F j)) = objects r b := by
      unfold variableOf
      rw [Context.Variable.lookup_castSort]
      exact cast_family_value objects (htag F r b hb)
    let representative (F : Fragments) (r : L.SortType) (b : Left r) : (models F).Carrier r :=
      if hb : Sigma.mk r b ∈ F then (variableOf F r b hb).lookup (tuples F)
      else Classical.choice ((models F).carrierNonempty r)
    let fine := Ultrafilter.of (atTop : Filter Fragments)
    let W := ReducedProduct.completedReducedProduct fine models
    let raw := ReducedProduct.rawPrestructure fine models
    let f := ReducedProduct.elementaryEmbeddingOfFactors fine models embeddings
    let image (r : L.SortType) (b : Left r) :=
      raw.completionEmbedding r (fun F => representative F r b)
    refine ⟨W.toPrestructure, f, image, ?_⟩
    intro i k Δ φ names
    let values (F : Fragments) (r : L.SortType) (a : Right r ⊕ Left r) :=
      Sum.elim (fun b => embeddings F r (copies i r b)) (representative F r) a
    have hval (r : L.SortType) (a : Right r ⊕ Left r) :
        Sum.elim (fun b => f r (copies i r b)) (image r) a =
          raw.completionEmbedding r (fun F => values F r a) := by
      cases a <;> rfl
    simp only [hval]
    have hlos := ReducedProduct.formula_realize_completed fine models φ (fun j F => values F (Δ j) (names j))
    change φ.realize W.toPrestructure (fun j => raw.completionEmbedding (Δ j) (fun F => values F (Δ j) (names j))) =
      TruthValue.ultralimit fine (fun F => φ.realize (models F) (fun j => values F (Δ j) (names j))) at hlos
    rw [hlos]
    symm
    let present (F : Fragments) (r : L.SortType) (a : Right r ⊕ Left r) : Prop :=
      Sum.elim (fun _ => True) (fun b => Sigma.mk r b ∈ F) a
    have hlarge : ∀ᶠ F in (fine : Filter Fragments), ∀ j, present F (Δ j) (names j) := by
      apply eventually_all.mpr
      intro j
      cases names j with
      | inl a => exact Eventually.of_forall (fun _ => trivial)
      | inr b =>
        exact ((eventually_ge_atTop ({⟨Δ j, b⟩} : Fragments)).filter_mono (Ultrafilter.of_le atTop)).mono
          (fun _ hF => Finset.singleton_subset_iff.mp hF)
    calc
      _ = TruthValue.ultralimit fine (fun _ => φ.realize U.toPrestructure (fun j =>
          Sum.elim (parameter (Δ j)) (objects (Δ j)) (names j))) := by
        apply Ultralimit.congr
        filter_upwards [hlarge] with F hF
        let select (r : L.SortType) (a : Right r ⊕ Left r) (ha : present F r a) :
            ExtendedParameters Right (Γ F) r :=
          match a, ha with
          | .inl b, _ => .inl b
          | .inr b, hb => .inr (variableOf F r b hb)
        have hfiniteType : ParameterInterpretationsHaveSameType
            (Parameters := ExtendedParameters Right (Γ F)) U.toPrestructure (models F)
            (extendParameterInterpretation parameter (fun j => objects (Γ F j) (selected F j)))
            (extendParameterInterpretation (fun r b => embeddings F r (copies i r b)) (tuples F)) :=
          (realizedCompleteTypeProfile_eq_iff.mp (htuples F i).symm).extendParameters
        have hvalue := hfiniteType φ (fun j => select (Δ j) (names j) (hF j))
        have hsource (r : L.SortType) (a : Right r ⊕ Left r) (ha : present F r a) :
            extendParameterInterpretation parameter (fun j => objects (Γ F j) (selected F j))
              r (select r a ha) = Sum.elim (parameter r) (objects r) a := by
          cases a with
          | inl b => rfl
          | inr b => exact hlookup F r b ha
        have htarget (r : L.SortType) (a : Right r ⊕ Left r) (ha : present F r a) :
            extendParameterInterpretation (fun r b => embeddings F r (copies i r b)) (tuples F)
              r (select r a ha) = values F r a := by
          cases a with
          | inl b => rfl
          | inr b =>
            have hb : Sigma.mk r b ∈ F := ha
            change (variableOf F r b ha).lookup (tuples F) = representative F r b
            simp only [representative, dif_pos hb]
        simpa only [hsource, htarget] using hvalue.symm
      _ = _ := Ultralimit.const _ _

/-- Restricting the named object family preserves nondividing. -/
theorem FamilyDoesNotDivideOverInExtensions.restrictObjects
    {Small : L.SortType → Type (max u v w x)}
    {base : ∀ r, Base r → U.Carrier r} {parameter : ∀ r, Right r → U.Carrier r}
    {objects : ∀ r, Left r → U.Carrier r} (h : FamilyDoesNotDivideOverInExtensions base parameter objects)
    (inc : ∀ r, Small r → Left r) :
    FamilyDoesNotDivideOverInExtensions base parameter (fun r b => objects r (inc r b)) := by
  apply (familyDoesNotDivideOverInExtensions_iff_finiteSelection _ _ _).mpr
  intro n Γ selected
  exact h.finiteSelection (fun i => inc (Γ i) (selected i))

/-- Restricting small right-hand parameter families preserves nondividing
for an arbitrary named object family. -/
theorem FamilyDoesNotDivideOverInExtensions.restrictParameters
    {Small : L.SortType → Type (max u v w x)} {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hsmall : Cardinal.mk (Σ r, Small r) < κ)
    (hright : Cardinal.mk (Σ r, Right r) < κ)
    {base : ∀ r, Base r → U.Carrier r} {parameter : ∀ r, Right r → U.Carrier r}
    {objects : ∀ r, Left r → U.Carrier r} (h : FamilyDoesNotDivideOverInExtensions base parameter objects)
    (inc : ∀ r, Small r → Right r) :
    FamilyDoesNotDivideOverInExtensions base (fun r b => parameter r (inc r b)) objects := by
  apply (familyDoesNotDivideOverInExtensions_iff_finiteSelection _ _ _).mpr
  intro n Γ selected
  exact (CompleteTypeSpace.parameterRestriction_realizedType inc U.toPrestructure parameter
    (fun i => objects (Γ i) (selected i))) ▸
      CompleteTypeSpace.DoesNotDivideOverInExtensions.parameterRestriction
        hsat hhom hcountable hbase hsmall hright inc (h.finiteSelection selected)

end ContinuousLogic
