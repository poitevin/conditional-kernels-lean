import ConditionalKernelsNondividing.FreshTupleHull

/-! Actual return embeddings, with literal agreement on the original
model. The full-carrier smallness used by the saturation API is explicit.
The hull-enlargement corollary also exposes its countable-power bound. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic

noncomputable section

universe v

variable {L : Signature.{0, 0, 0}}
  {Base Small Monster Extension : Structure.{0, 0, 0, v} L}

/-- A small elementary extension returns to a saturated monster, extending
the inverse of its inclusion of the original model on every element. -/
theorem exists_returnEmbedding_of_small_elementaryExtension
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Small.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      Small.toPrestructure r) < κ) :
    ∃ returnMap : ElementaryEmbedding Small.toPrestructure Monster.toPrestructure,
      ∀ r x, returnMap r (J r x) = inclusion r x := by
  have hsame : ParameterInterpretationsHaveSameType Small.toPrestructure Monster.toPrestructure
      (fun r (x : Base.Carrier r) => J r x) (fun r x => inclusion r x) := by
    intro n Γ φ x
    exact (J.map_formula φ x).symm.trans (inclusion.map_formula φ x)
  exact CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType hsat hsmall
    (fun r (x : Base.Carrier r) => J r x) (fun r x => inclusion r x) hsame

/-- A chosen small elementary submodel of an extension containing the
original image admits a return embedding. The factorization specifies
literal representatives of that image inside the submodel. -/
theorem exists_returnEmbedding_of_contained_small_model
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    (submodel : ElementaryEmbedding Small.toPrestructure Extension.toPrestructure)
    (factor : ∀ r, Base.Carrier r → Small.Carrier r)
    (hfactor : ∀ r x, submodel r (factor r x) = J r x)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      Small.toPrestructure r) < κ) :
    ∃ returnMap : ElementaryEmbedding Small.toPrestructure Monster.toPrestructure,
      ∀ r x, returnMap r (factor r x) = inclusion r x := by
  have hsame : ParameterInterpretationsHaveSameType Small.toPrestructure Monster.toPrestructure
      factor (fun r x => inclusion r x) := by
    intro n Γ φ x
    have hmap := submodel.map_formula φ (fun i => factor (Γ i) (x i))
    have hvalues : submodel.toEmbedding.mapAssignment (fun i => factor (Γ i) (x i)) =
        J.toEmbedding.mapAssignment x := by
      funext i
      exact hfactor (Γ i) (x i)
    rw [hvalues] at hmap
    exact hmap.trans ((J.map_formula φ x).symm.trans (inclusion.map_formula φ x))
  exact CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType hsat hsmall
    factor (fun r x => inclusion r x) hsame

/-- Enlarge to include a prescribed named family before returning. The
complete elementary hull is constructed, rather than assumed. Its
countable-power cardinal bound remains visible in the statement. -/
theorem exists_returnEmbedding_of_parameterHull_enlargement
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    [∀ r, CompleteSpace (Extension.Carrier r)]
    {More : L.SortType → Type v} (prescribed : ∀ r, More r → Extension.Carrier r)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hsmall : (WitnessIndexing.parameterHullCardinal
      (fun r (x : Base.Carrier r ⊕ More r) => Sum.elim (J r) (prescribed r) x)) ^
        Cardinal.aleph0 < κ) :
    let parameter := fun r (x : Base.Carrier r ⊕ More r) => Sum.elim (J r) (prescribed r) x
    let H := WitnessIndexing.parameterHull parameter
    ∃ returnMap : ElementaryEmbedding H.toPrestructure Monster.toPrestructure,
      (∀ r x, returnMap r (WitnessIndexing.parameterHullPoint parameter r (.inl x)) = inclusion r x) ∧
      (∀ r x, WitnessIndexing.parameterHullElementaryEmbedding parameter r
        (WitnessIndexing.parameterHullPoint parameter r (.inr x)) = prescribed r x) := by
  let parameter := fun r (x : Base.Carrier r ⊕ More r) => Sum.elim (J r) (prescribed r) x
  obtain ⟨returnMap, hagree⟩ := exists_returnEmbedding_of_contained_small_model inclusion J
    (WitnessIndexing.parameterHullElementaryEmbedding parameter)
    (fun r x => WitnessIndexing.parameterHullPoint parameter r (.inl x))
    (fun _ _ => rfl) hsat ((parameterHull_liftedSourceNames_card_le parameter).trans_lt hsmall)
  exact ⟨returnMap, hagree, fun _ _ => rfl⟩

end
end ConditionalKernelsNondividing
