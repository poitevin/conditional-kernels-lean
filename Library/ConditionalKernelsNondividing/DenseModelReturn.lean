import ConditionalKernelsNondividing.DenseElementaryReturn
import ConditionalKernelsNondividing.SmallModelReturn
import ContinuousLogic.Types.DefinableElementaryExtension

/-! Return embeddings using small dense presentations, including a
constructed complete elementary enlargement. No countable-power bound
on a completed carrier is needed. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Set

noncomputable section

universe v

variable {L : Signature.{0, 0, 0}}
  {Base Small Monster Extension : Structure.{0, 0, 0, v} L}

/-- A dense-small elementary extension returns to a complete saturated
monster. Agreement on a small dense base recovers literal agreement on
every original model element by continuity. -/
theorem exists_returnEmbedding_of_small_dense_elementaryExtension
    [∀ r, CompleteSpace (Monster.Carrier r)]
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Small.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    {BaseNames SmallNames : L.SortType → Type v}
    (base : ∀ r, BaseNames r → Base.Carrier r) (hbase : ∀ r, DenseRange (base r))
    (hbaseSmall : Cardinal.mk (Σ r, BaseNames r) < κ)
    (dense : ∀ r, SmallNames r → Small.Carrier r) (hdense : ∀ r, DenseRange (dense r))
    (hsmall : Cardinal.mk (Σ r, SmallNames r) < κ) :
    ∃ returnMap : ElementaryEmbedding Small.toPrestructure Monster.toPrestructure,
      ∀ r x, returnMap r (J r x) = inclusion r x := by
  letI (r : L.SortType) : T0Space (Monster.Carrier r) :=
    ⟨fun {_ _} h => Monster.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  have hsame : ParameterInterpretationsHaveSameType Small.toPrestructure Monster.toPrestructure
      (fun r x => J r (base r x)) (fun r x => inclusion r (base r x)) := by
    intro n Γ φ x
    exact (J.map_formula φ (fun i => base (Γ i) (x i))).symm.trans
      (inclusion.map_formula φ (fun i => base (Γ i) (x i)))
  obtain ⟨returnMap, hagree⟩ :=
    CarrierSubsetPartialMap.exists_elementaryEmbedding_of_small_dense_presentation
      hsat hinfinite (fun r x => J r (base r x)) (fun r x => inclusion r (base r x))
      hsame hbaseSmall dense hdense hsmall
  refine ⟨returnMap, ?_⟩
  intro r x
  have heq := (hbase r).equalizer
    ((returnMap.toEmbedding.isometry r).continuous.comp (J.toEmbedding.isometry r).continuous)
    (inclusion.toEmbedding.isometry r).continuous (by funext name; exact hagree r name)
  exact congrFun heq x

/-- The total dense witness family of a complete elementary parameter
hull has the original hull cardinal bound, without taking its countable
power. The sort index is already included in the witness-stage coding. -/
theorem parameterHull_denseNames_card_le
    {Names : L.SortType → Type v} (parameter : ∀ r, Names r → Extension.Carrier r) :
    Cardinal.mk (Σ r, (WitnessIndexing.ofParameters parameter).LimitIndex r) ≤
      WitnessIndexing.parameterHullCardinal parameter := by
  let I := WitnessIndexing.ofParameters parameter
  let e : (Σ r, I.LimitIndex r) ≃ I.AllStageIndex :=
    { toFun := fun ⟨r, n, x⟩ => ⟨n, r, x⟩
      invFun := fun ⟨n, r, x⟩ => ⟨r, n, x⟩
      left_inv := by rintro ⟨r, n, x⟩; rfl
      right_inv := by rintro ⟨n, r, x⟩; rfl }
  exact (Cardinal.mk_congr e).trans_le (I.allStageIndex_card_le_hullCardinal.trans
    (WitnessIndexing.ofParameters_hullCardinal_le_parameterHullCardinal parameter))

/-- In a countable primitive language, an original small family has a
small elementary hull density at every uncountable saturation cardinal. -/
theorem parameterHullCardinal_lt_of_countable_signature
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 < κ)
    {Names : L.SortType → Type v} (parameter : ∀ r, Names r → Extension.Carrier r)
    (hsmall : Cardinal.mk (Σ r, Names r) < κ) :
    WitnessIndexing.parameterHullCardinal parameter < κ := by
  let code : L.SortType ⊕ (L.FunctionSymbol ⊕ L.PredicateSymbol) →
      SignatureCardinal.Alphabet L
    | .inl r => .sort r
    | .inr (.inl f) => .function f
    | .inr (.inr p) => .predicate p
  have hcode : Function.Surjective code := by
    intro a
    cases a with
    | sort r => exact ⟨.inl r, rfl⟩
    | function f => exact ⟨.inr (.inl f), rfl⟩
    | predicate p => exact ⟨.inr (.inr p), rfl⟩
  letI : Countable (SignatureCardinal.Alphabet L) := Cardinal.mk_le_aleph0_iff.mp
    ((Cardinal.mk_le_of_surjective hcode).trans (Cardinal.mk_le_aleph0_iff.mpr inferInstance))
  have hsig : Cardinal.mk (WitnessIndexing.LiftedSignatureAlphabet Extension) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (by
      change Countable (ULift.{v} (SignatureCardinal.Alphabet L))
      infer_instance)).trans_lt hκ
  change max Cardinal.aleph0
    (Cardinal.mk (WitnessIndexing.LiftedSignatureAlphabet Extension ⊕ (Σ r, Names r))) < κ
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact max_lt hκ (Cardinal.add_lt_of_lt hκ.le hsig hsmall)

/-- A factor of an elementary embedding through an elementary submodel
is elementary on its own. -/
def elementaryFactor
    (J : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    (submodel : ElementaryEmbedding Small.toPrestructure Extension.toPrestructure)
    (factor : ∀ r, Base.Carrier r → Small.Carrier r)
    (hfactor : ∀ r x, submodel r (factor r x) = J r x) :
    ElementaryEmbedding Base.toPrestructure Small.toPrestructure := by
  apply elementaryEmbeddingOfParameterSameType Base Small factor
  intro n Γ φ x
  have hvalues : submodel.toEmbedding.mapAssignment (fun i => factor (Γ i) (x i)) =
      J.toEmbedding.mapAssignment x := by
    funext i
    exact hfactor (Γ i) (x i)
  have hmap := submodel.map_formula φ (fun i => factor (Γ i) (x i))
  rw [hvalues] at hmap
  exact (J.map_formula φ x).trans hmap.symm

/-- The chosen containing model may have a large completed carrier;
only its dense presentation and that of the original base are small. -/
theorem exists_returnEmbedding_of_contained_dense_small_model
    [∀ r, CompleteSpace (Monster.Carrier r)]
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    (submodel : ElementaryEmbedding Small.toPrestructure Extension.toPrestructure)
    (factor : ∀ r, Base.Carrier r → Small.Carrier r)
    (hfactor : ∀ r x, submodel r (factor r x) = J r x)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    {BaseNames SmallNames : L.SortType → Type v}
    (base : ∀ r, BaseNames r → Base.Carrier r) (hbase : ∀ r, DenseRange (base r))
    (hbaseSmall : Cardinal.mk (Σ r, BaseNames r) < κ)
    (dense : ∀ r, SmallNames r → Small.Carrier r) (hdense : ∀ r, DenseRange (dense r))
    (hsmall : Cardinal.mk (Σ r, SmallNames r) < κ) :
    ∃ returnMap : ElementaryEmbedding Small.toPrestructure Monster.toPrestructure,
      ∀ r x, returnMap r (factor r x) = inclusion r x :=
  exists_returnEmbedding_of_small_dense_elementaryExtension inclusion
    (elementaryFactor J submodel factor hfactor) hsat hinfinite
    base hbase hbaseSmall dense hdense hsmall

/-- Construct a complete elementary enlargement containing the whole
original image and every prescribed point, then return it. Its smallness
is the usual language-and-parameter DENSITY bound, with no power bound. -/
theorem exists_returnEmbedding_of_dense_parameterHull_enlargement
    [∀ r, CompleteSpace (Monster.Carrier r)] [∀ r, CompleteSpace (Extension.Carrier r)]
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hinfinite : Cardinal.aleph0 ≤ κ)
    {BaseNames More : L.SortType → Type v}
    (base : ∀ r, BaseNames r → Base.Carrier r) (hbase : ∀ r, DenseRange (base r))
    (hbaseSmall : Cardinal.mk (Σ r, BaseNames r) < κ)
    (prescribed : ∀ r, More r → Extension.Carrier r)
    (hsmall : WitnessIndexing.parameterHullCardinal
      (fun r (x : BaseNames r ⊕ More r) => Sum.elim (fun a => J r (base r a)) (prescribed r) x) < κ) :
    ∃ (H : Structure.{0, 0, 0, v} L)
      (submodel : ElementaryEmbedding H.toPrestructure Extension.toPrestructure)
      (factor : ElementaryEmbedding Base.toPrestructure H.toPrestructure)
      (returnMap : ElementaryEmbedding H.toPrestructure Monster.toPrestructure),
      (∀ r, CompleteSpace (H.Carrier r)) ∧
      (∃ (Names : L.SortType → Type v) (point : ∀ r, Names r → H.Carrier r),
        Cardinal.mk (Σ r, Names r) < κ ∧ ∀ r, DenseRange (point r)) ∧
      (∀ r x, submodel r (factor r x) = J r x) ∧
      (∀ r x, returnMap r (factor r x) = inclusion r x) ∧
      (∀ r x, ∃ y, submodel r y = prescribed r x) := by
  let parameter := fun r (x : BaseNames r ⊕ More r) =>
    Sum.elim (fun a => J r (base r a)) (prescribed r) x
  let H := WitnessIndexing.parameterHull parameter
  let submodel := WitnessIndexing.parameterHullElementaryEmbedding parameter
  letI (r : L.SortType) : CompleteSpace (H.Carrier r) :=
    WitnessIndexing.parameterHullCompleteSpace parameter r
  have hcontained (r : L.SortType) (x : Base.Carrier r) :
      ∃ y : H.Carrier r, submodel r y = J r x := by
    change J r x ∈ Set.range (submodel r)
    exact (hbase r).induction_on x
      ((submodel.isClosed_range_of_complete r).preimage (J.toEmbedding.isometry r).continuous)
      (fun name => ⟨WitnessIndexing.parameterHullPoint parameter r (.inl name), rfl⟩)
  let factor := fun r x => Classical.choose (hcontained r x)
  have hfactor := fun r x => Classical.choose_spec (hcontained r x)
  let I := WitnessIndexing.ofParameters parameter
  obtain ⟨returnMap, hagree⟩ := exists_returnEmbedding_of_contained_dense_small_model
    inclusion J submodel factor hfactor hsat hinfinite base hbase hbaseSmall
    (fun r => I.closedLimitPoint r) (fun r => I.denseRange_closedLimitPoint r)
    ((parameterHull_denseNames_card_le parameter).trans_lt hsmall)
  exact ⟨H, submodel, elementaryFactor J submodel factor hfactor, returnMap,
    inferInstance,
    ⟨I.LimitIndex, I.closedLimitPoint, (parameterHull_denseNames_card_le parameter).trans_lt hsmall,
      I.denseRange_closedLimitPoint⟩, hfactor, hagree,
    fun r x => ⟨WitnessIndexing.parameterHullPoint parameter r (.inr x), rfl⟩⟩

/-- In a countable language every prescribed small named family may be
included first. The complete enlargement has a small total dense family,
and its return map agrees with the inverse on the WHOLE original image. -/
theorem exists_returnEmbedding_of_small_dense_enlargement
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    [∀ r, CompleteSpace (Monster.Carrier r)] [∀ r, CompleteSpace (Extension.Carrier r)]
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Extension.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    {BaseNames More : L.SortType → Type v}
    (base : ∀ r, BaseNames r → Base.Carrier r) (hbase : ∀ r, DenseRange (base r))
    (hbaseSmall : Cardinal.mk (Σ r, BaseNames r) < κ)
    (prescribed : ∀ r, More r → Extension.Carrier r)
    (hprescribed : Cardinal.mk (Σ r, More r) < κ) :
    ∃ (H : Structure.{0, 0, 0, v} L)
      (submodel : ElementaryEmbedding H.toPrestructure Extension.toPrestructure)
      (factor : ElementaryEmbedding Base.toPrestructure H.toPrestructure)
      (returnMap : ElementaryEmbedding H.toPrestructure Monster.toPrestructure),
      (∀ r, CompleteSpace (H.Carrier r)) ∧
      (∃ (Names : L.SortType → Type v) (point : ∀ r, Names r → H.Carrier r),
        Cardinal.mk (Σ r, Names r) < κ ∧ ∀ r, DenseRange (point r)) ∧
      (∀ r x, submodel r (factor r x) = J r x) ∧
      (∀ r x, returnMap r (factor r x) = inclusion r x) ∧
      (∀ r x, ∃ y, submodel r y = prescribed r x) := by
  let parameter := fun r (x : BaseNames r ⊕ More r) =>
    Sum.elim (fun a => J r (base r a)) (prescribed r) x
  have htotal : Cardinal.mk (Σ r, BaseNames r ⊕ More r) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib BaseNames More)]
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ.le hbaseSmall hprescribed
  exact exists_returnEmbedding_of_dense_parameterHull_enlargement inclusion J hsat hκ.le
    base hbase hbaseSmall prescribed
    (parameterHullCardinal_lt_of_countable_signature hκ parameter htotal)

end
end ConditionalKernelsNondividing
