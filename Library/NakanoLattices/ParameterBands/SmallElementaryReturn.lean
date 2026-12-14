import ConditionalKernelsNondividing.DenseModelReturn

/-! Small elementary hulls and extension into the monster (Lemma 7.10). -/

namespace ContinuousLogic

open ConditionalKernelsNondividing Set

noncomputable section

set_option autoImplicit false

universe v

variable {L : Signature.{0, 0, 0}}
  {Ambient Monster : Structure.{0, 0, 0, v} L}
  [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
  [∀ r, CompleteSpace (Ambient.Carrier r)] [∀ r, CompleteSpace (Monster.Carrier r)]

/-- Take the elementary hull of two small named families, then extend the
given elementary correspondence using a dense presentation of that hull. -/
theorem exists_small_elementaryHull_extending_names
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    {SourceNames MoreNames : L.SortType → Type v}
    (source : ∀ r, SourceNames r → Ambient.Carrier r)
    (target : ∀ r, SourceNames r → Monster.Carrier r)
    (more : ∀ r, MoreNames r → Ambient.Carrier r)
    (hsame : ParameterInterpretationsHaveSameType Ambient.toPrestructure Monster.toPrestructure
      source target)
    (hsource : Cardinal.mk (Σ r, SourceNames r) < κ)
    (hmore : Cardinal.mk (Σ r, MoreNames r) < κ) :
    ∃ (Hull : Structure.{0, 0, 0, v} L)
      (submodel : ElementaryEmbedding Hull.toPrestructure Ambient.toPrestructure)
      (extension : ElementaryEmbedding Hull.toPrestructure Monster.toPrestructure),
      (∀ r, CompleteSpace (Hull.Carrier r)) ∧
      (∃ (Names : L.SortType → Type v) (point : ∀ r, Names r → Hull.Carrier r),
        Cardinal.mk (Σ r, Names r) < κ ∧ ∀ r, DenseRange (point r)) ∧
      (∀ r x, ∃ y, submodel r y = source r x ∧ extension r y = target r x) ∧
      (∀ r x, ∃ y, submodel r y = more r x) := by
  let parameter : ∀ r, SourceNames r ⊕ MoreNames r → Ambient.Carrier r :=
    fun r x => x.elim (source r) (more r)
  have hnames : Cardinal.mk (Σ r, SourceNames r ⊕ MoreNames r) < κ := by
    rw [Cardinal.mk_congr (Equiv.sigmaSumDistrib SourceNames MoreNames)]
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hκ.le hsource hmore
  let Hull := WitnessIndexing.parameterHull parameter
  let submodel := WitnessIndexing.parameterHullElementaryEmbedding parameter
  let I := WitnessIndexing.ofParameters parameter
  let namedSource : ∀ r, SourceNames r → Hull.Carrier r :=
    fun r x => WitnessIndexing.parameterHullPoint parameter r (.inl x)
  have hsameHull : ParameterInterpretationsHaveSameType Hull.toPrestructure Monster.toPrestructure
      namedSource target := by
    intro n Γ φ x
    have h := submodel.map_formula φ (fun i => namedSource (Γ i) (x i))
    exact h.trans (hsame φ x)
  have hsmall : Cardinal.mk (Σ r, I.LimitIndex r) < κ :=
    (parameterHull_denseNames_card_le parameter).trans_lt
      (parameterHullCardinal_lt_of_countable_signature hκ parameter hnames)
  obtain ⟨extension, hext⟩ :=
    CarrierSubsetPartialMap.exists_elementaryEmbedding_of_small_dense_presentation hsat hκ.le
      namedSource target hsameHull hsource I.closedLimitPoint I.denseRange_closedLimitPoint hsmall
  exact ⟨Hull, submodel, extension, WitnessIndexing.parameterHullCompleteSpace parameter,
    ⟨I.LimitIndex, I.closedLimitPoint, hsmall, I.denseRange_closedLimitPoint⟩,
    fun r x => ⟨namedSource r x, rfl, hext r x⟩,
    fun r x => ⟨WitnessIndexing.parameterHullPoint parameter r (.inr x), rfl⟩⟩

omit [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
  [∀ r, CompleteSpace (Ambient.Carrier r)] [∀ r, CompleteSpace (Monster.Carrier r)] in
private theorem isometry_of_formula_value_map
    {S : ∀ r, Set (Ambient.Carrier r)} (i : ∀ r, S r → Monster.Carrier r)
    (hi : ParameterInterpretationsHaveSameType Ambient.toPrestructure Monster.toPrestructure
      (fun r (x : S r) => x.1) i) (r : L.SortType) : Isometry (i r) := by
  apply Isometry.of_nndist_eq
  intro x y
  let Γ : Context L 2 := fun _ => r
  let names : Assignment (fun r => S r) Γ := fun j => Fin.cases x (fun _ => y) j
  let φ : Formula L Γ := .distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))
  have h := hi φ names
  have hn : normalizedDistance Ambient.toPrestructure r x.1 y.1 =
      normalizedDistance Monster.toPrestructure r (i r x) (i r y) := by
    simpa only [φ, names, Formula.realize, Term.realize, Context.Variable.lookup,
      Fin.cases_zero, Fin.cases_succ, Γ] using h
  exact ((normalizedDistance_eq_iff_nndist_eq Ambient.toPrestructure Monster.toPrestructure r
    x.1 y.1 (i r x) (i r y)).mp hn).symm

/-- Extend a partial elementary map on a sortwise set into the monster,
while including a second prescribed set in the elementary hull. Small
dense presentations suffice for both sets. -/
theorem exists_small_elementaryHull_extending_partialMap
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    (S C : ∀ r, Set (Ambient.Carrier r)) (i : ∀ r, S r → Monster.Carrier r)
    (hi : ParameterInterpretationsHaveSameType Ambient.toPrestructure Monster.toPrestructure
      (fun r (x : S r) => x.1) i)
    {SourceNames MoreNames : L.SortType → Type v}
    (source : ∀ r, SourceNames r → S r) (hsourceDense : ∀ r, DenseRange (source r))
    (hsource : Cardinal.mk (Σ r, SourceNames r) < κ)
    (more : ∀ r, MoreNames r → C r) (hmoreDense : ∀ r, DenseRange (more r))
    (hmore : Cardinal.mk (Σ r, MoreNames r) < κ) :
    ∃ (Hull : Structure.{0, 0, 0, v} L)
      (submodel : ElementaryEmbedding Hull.toPrestructure Ambient.toPrestructure)
      (extension : ElementaryEmbedding Hull.toPrestructure Monster.toPrestructure),
      (∀ r, CompleteSpace (Hull.Carrier r)) ∧
      (∃ (Names : L.SortType → Type v) (point : ∀ r, Names r → Hull.Carrier r),
        Cardinal.mk (Σ r, Names r) < κ ∧ ∀ r, DenseRange (point r)) ∧
      (∀ r (x : S r), ∃ y, submodel r y = x.1 ∧ extension r y = i r x) ∧
      (∀ r (x : C r), ∃ y, submodel r y = x.1) := by
  have hi' : ParameterInterpretationsHaveSameType Ambient.toPrestructure Monster.toPrestructure
      (fun r x => (source r x).1) (fun r x => i r (source r x)) := by
    intro n Γ φ x
    exact hi φ (fun j => source (Γ j) (x j))
  obtain ⟨Hull, submodel, extension, hcomplete, hsmall, hagree, hcontains⟩ :=
    exists_small_elementaryHull_extending_names hsat hκ
      (fun r x => (source r x).1) (fun r x => i r (source r x)) (fun r x => (more r x).1)
      hi' hsource hmore
  letI : ∀ r, CompleteSpace (Hull.Carrier r) := hcomplete
  have hxIn (r : L.SortType) (x : S r) : x.1 ∈ range (submodel r) :=
    (hsourceDense r).induction_on x
      ((submodel.isClosed_range_of_complete r).preimage continuous_subtype_val)
      (fun name => by obtain ⟨y, hy, _⟩ := hagree r name; exact ⟨y, hy⟩)
  let lift (r : L.SortType) (x : S r) := Classical.choose (hxIn r x)
  have hlift (r : L.SortType) (x : S r) : submodel r (lift r x) = x.1 :=
    Classical.choose_spec (hxIn r x)
  have hliftIsometry (r : L.SortType) : Isometry (lift r) := by
    apply Isometry.of_nndist_eq
    intro x y
    rw [← (submodel.toEmbedding.isometry r).nndist_eq, hlift, hlift]
    rfl
  letI (r : L.SortType) : T0Space (Monster.Carrier r) :=
    ⟨fun {_ _} h => Monster.eq_of_nndist_eq_zero <| NNReal.coe_eq_zero.mp <| by
      rw [← dist_nndist]
      exact Metric.inseparable_iff.mp h⟩
  refine ⟨Hull, submodel, extension, hcomplete, hsmall, ?_, ?_⟩
  · intro r x
    have heq := (hsourceDense r).equalizer
      ((extension.toEmbedding.isometry r).continuous.comp (hliftIsometry r).continuous)
      (isometry_of_formula_value_map i hi r).continuous (by
        funext name
        obtain ⟨y, hy, hy'⟩ := hagree r name
        have hsame : lift r (source r name) = y :=
          (submodel.toEmbedding.injective r) ((hlift r (source r name)).trans hy.symm)
        exact (congrArg (extension r) hsame).trans hy')
    exact ⟨lift r x, hlift r x, congrFun heq x⟩
  · intro r x
    change x.1 ∈ range (submodel r)
    exact (hmoreDense r).induction_on x
      ((submodel.isClosed_range_of_complete r).preimage continuous_subtype_val)
      (fun name => hcontains r name)

/-- Return a small elementary hull over a given embedding of the base,
agreeing with its inverse on the entire base image. -/
theorem exists_small_elementaryHull_return_over_embedding
    {Base : Structure.{0, 0, 0, v} L}
    (inclusion : ElementaryEmbedding Base.toPrestructure Monster.toPrestructure)
    (J : ElementaryEmbedding Base.toPrestructure Ambient.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated Monster.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    {BaseNames MoreNames : L.SortType → Type v}
    (base : ∀ r, BaseNames r → Base.Carrier r) (hbaseDense : ∀ r, DenseRange (base r))
    (hbase : Cardinal.mk (Σ r, BaseNames r) < κ)
    (prescribed : ∀ r, MoreNames r → Ambient.Carrier r)
    (hprescribed : Cardinal.mk (Σ r, MoreNames r) < κ) :
    ∃ (Hull : Structure.{0, 0, 0, v} L)
      (submodel : ElementaryEmbedding Hull.toPrestructure Ambient.toPrestructure)
      (factor : ElementaryEmbedding Base.toPrestructure Hull.toPrestructure)
      (extension : ElementaryEmbedding Hull.toPrestructure Monster.toPrestructure),
      (∀ r, CompleteSpace (Hull.Carrier r)) ∧
      (∃ (Names : L.SortType → Type v) (point : ∀ r, Names r → Hull.Carrier r),
        Cardinal.mk (Σ r, Names r) < κ ∧ ∀ r, DenseRange (point r)) ∧
      (∀ r x, submodel r (factor r x) = J r x) ∧
      (∀ r x, extension r (factor r x) = inclusion r x) ∧
      (∀ r x, ∃ y, submodel r y = prescribed r x) :=
  exists_returnEmbedding_of_small_dense_enlargement inclusion J hsat hκ
    base hbaseDense hbase prescribed hprescribed

end
end ContinuousLogic
