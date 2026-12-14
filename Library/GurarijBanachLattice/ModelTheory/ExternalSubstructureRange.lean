import GurarijBanachLattice.ModelTheory.ExternalModelSubstructure

/-!
# Ranges of external embeddings as raw substructures

An arbitrary external substructure embedded in a concrete Banach-lattice
unit ball is represented by its closed range.  Midpoint-term closure and
density of dyadic coefficients make the ambient range convex; symmetry then
makes it absolutely convex.  The range therefore carries the existing
`RawUnitBallSubstructure` interface, and its inherited external structure is
isomorphic to the original source.
-/

namespace GurarijBanachLattice

open Set

noncomputable section

universe u v

namespace BoundedUnitBall.ExternalStructure.Embedding

attribute [local instance] ExternalStructure.metricSpace
  ExternalStructure.completeSpace
attribute [local instance] Structure.normedAddCommGroup
  Structure.normedSpace Structure.lattice Structure.realBanachLattice

variable {source : ExternalStructure.{u}}
  {E : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

variable (embedding : Embedding source
  (ExternalStructure.ofBundled
    (Structure.ofRealBanachLattice E)))

/-- An external embedding is an isometry of its bounded metric sorts. -/
theorem isometry : Isometry embedding :=
  Isometry.of_dist_eq embedding.dist_eq

/-- The ambient-value map of an external embedding into a concrete unit
ball scales source distances by exactly two. -/
theorem dist_rangeValue (left right : source.Carrier) :
    dist (embedding left).1 (embedding right).1 = 2 * dist left right := by
  rw [dist_eq_norm, ← embedding.dist_eq]
  change ‖(embedding left).1 - (embedding right).1‖ =
    2 * dist (show ClosedUnitBall E from embedding left) (embedding right)
  rw [ClosedUnitBall.dist_eq_half_norm, norm_smul, Real.norm_eq_abs]
  ring_nf
  rfl

/-- The range of an external embedding into a concrete unit ball is closed
when regarded as a set of ambient Banach-space values. -/
theorem isClosed_rangeValue :
    IsClosed (Set.range (fun point : source.Carrier => (embedding point).1)) := by
  have anti : AntilipschitzWith 1
      (fun point : source.Carrier => (embedding point).1) :=
    AntilipschitzWith.of_le_mul_dist fun left right => by
      rw [embedding.dist_rangeValue]
      norm_num
      nlinarith [show 0 ≤ dist left right from dist_nonneg]
  have lipschitz : LipschitzWith 2
      (fun point : source.Carrier => (embedding point).1) :=
    LipschitzWith.of_dist_le_mul fun left right => by
      rw [embedding.dist_rangeValue]
      rfl
  exact anti.isClosed_range lipschitz.uniformContinuous

/-- The ambient values in the image of an external embedding into a
concrete unit ball. -/
def rangeValueSet : Set E :=
  Set.range (fun point : source.Carrier => (embedding point).1)

theorem isClosed_rangeValueSet : IsClosed embedding.rangeValueSet :=
  embedding.isClosed_rangeValue

/-- Every real segment between two embedded points remains in the ambient
value range.  Dyadic coefficients are represented by terms in the source;
closedness supplies the arbitrary real coefficient. -/
theorem segment_mem_rangeValueSet (left right : source.Carrier)
    (coefficient : Set.Icc (0 : ℝ) 1) :
    coefficient.1 • (embedding left).1 +
        (1 - coefficient.1) • (embedding right).1 ∈
      embedding.rangeValueSet := by
  let segmentMap : Set.Icc (0 : ℝ) 1 → E := fun value =>
    value.1 • (embedding left).1 +
      (1 - value.1) • (embedding right).1
  refine DenseRange.induction_on
    UnitDyadic.dense_unitIntervalValues.denseRange_val coefficient ?_ ?_
  · exact embedding.isClosed_rangeValueSet.preimage (by
      change Continuous (fun value : Set.Icc (0 : ℝ) 1 =>
        value.1 • (show E from (embedding left).1) +
          (1 - value.1) • (show E from (embedding right).1))
      exact (continuous_subtype_val.smul continuous_const).add
        ((continuous_const.sub continuous_subtype_val).smul continuous_const))
  · intro dyadic
    rcases dyadic.2 with ⟨exponent, numerator, bound, valueEq⟩
    let term : UnitBallTerm 2 :=
      UnitDyadic.natDivPowSegmentTerm exponent numerator bound
      (.variable 0) (.variable 1)
    let sourceAssignment : Fin 2 → source.Carrier := ![left, right]
    let sourcePoint := source.evalTerm term sourceAssignment
    refine ⟨sourcePoint, ?_⟩
    have mapEq := embedding.evalTerm_map term sourceAssignment
    have mapValueEq := congrArg Subtype.val mapEq
    rw [ExternalStructure.evalTerm_ofBundled] at mapValueEq
    have targetValueEq :
        ((Structure.ofRealBanachLattice E).evalTerm term
          (fun coordinate => embedding (sourceAssignment coordinate))).1 =
            segmentMap dyadic := by
      change (term.eval
        (fun coordinate => embedding (sourceAssignment coordinate))).1 =
          segmentMap dyadic
      have assignmentEq :
          (fun coordinate => embedding (sourceAssignment coordinate)) =
            (![embedding left, embedding right] :
              Fin 2 → ClosedUnitBall E) := by
        funext coordinate
        fin_cases coordinate <;> rfl
      rw [assignmentEq]
      dsimp only [segmentMap, term, sourceAssignment]
      simpa only [valueEq] using
        UnitDyadic.natDivPowSegmentTerm_eval_val exponent numerator bound
          (.variable 0) (.variable 1) ![embedding left, embedding right]
    exact (by
      change (embedding sourcePoint).1 = segmentMap dyadic
      exact mapValueEq.trans targetValueEq)

/-- The ambient range of an external embedding into a concrete unit ball is
absolutely convex. -/
theorem absConvex_rangeValueSet : AbsConvex ℝ embedding.rangeValueSet := by
  have convex : Convex ℝ embedding.rangeValueSet := by
    intro x xMem y yMem a b aNonnegative bNonnegative sumEq
    obtain ⟨left, rfl⟩ := xMem
    obtain ⟨right, rfl⟩ := yMem
    have aLeOne : a ≤ 1 := by linarith
    let coefficient : Set.Icc (0 : ℝ) 1 := ⟨a, aNonnegative, aLeOne⟩
    have segmentMem := embedding.segment_mem_rangeValueSet left right coefficient
    change a • (embedding left).1 + b • (embedding right).1 ∈
      embedding.rangeValueSet
    rw [show b = 1 - a by linarith]
    exact segmentMem
  refine ⟨(balanced_iff_neg_mem convex).2 ?_, convex⟩
  intro x xMem
  obtain ⟨point, rfl⟩ := xMem
  refine ⟨source.neg point, ?_⟩
  change (embedding (source.neg point)).1 = -(embedding point).1
  rw [embedding.map_neg]
  rfl

/-- The closed image of an external embedding into a concrete unit ball,
packaged as a raw bounded-language substructure. -/
def rangeRawSubstructure : RawUnitBallSubstructure E where
  carrier := Set.range embedding
  isClosed' := embedding.isometry.antilipschitz.isClosed_range
    embedding.isometry.uniformContinuous
  zero_mem' := ⟨source.zero, embedding.map_zero⟩
  neg_mem' := by
    rintro _ ⟨point, rfl⟩
    refine ⟨source.neg point, ?_⟩
    exact embedding.map_neg point
  midpoint_mem' := by
    rintro _ _ ⟨left, rfl⟩ ⟨right, rfl⟩
    refine ⟨source.midpoint left right, ?_⟩
    exact embedding.map_midpoint left right
  latticeAbs_mem' := by
    rintro _ ⟨point, rfl⟩
    refine ⟨source.latticeAbs point, ?_⟩
    exact embedding.map_latticeAbs point
  absConvex_values' := by
    change AbsConvex ℝ (Subtype.val '' Set.range embedding)
    rw [show Subtype.val '' Set.range embedding =
        embedding.rangeValueSet by
      ext value
      constructor
      · rintro ⟨_, ⟨point, rfl⟩, rfl⟩
        exact ⟨point, rfl⟩
      · rintro ⟨point, rfl⟩
        exact ⟨embedding point, ⟨point, rfl⟩, rfl⟩]
    exact embedding.absConvex_rangeValueSet

/-- The source carrier mapped into its range raw substructure. -/
def toRangeRawSubstructure (point : source.Carrier) :
    embedding.rangeRawSubstructure.Space :=
  ⟨embedding point, ⟨point, rfl⟩⟩

/-- An external embedding is a bijection from its source onto the raw
substructure defined by its range. -/
def rangeEquiv :
    source.Carrier ≃ embedding.rangeRawSubstructure.Space :=
  Equiv.ofBijective embedding.toRangeRawSubstructure ⟨by
    intro left right equality
    apply embedding.injective
    exact congrArg (fun point => point.1) equality, by
    rintro ⟨_, point, rfl⟩
    exact ⟨point, rfl⟩⟩

/-- The source external structure is isomorphic to the inherited external
structure on the range raw substructure. -/
def rangeIsomorphism :
    ExternalStructure.Isomorphism source
      embedding.rangeRawSubstructure.toExternalStructure where
  toEquiv := embedding.rangeEquiv
  dist_eq := embedding.dist_eq
  map_zero := by
    apply Subtype.ext
    exact embedding.map_zero
  map_neg := by
    intro point
    apply Subtype.ext
    exact embedding.map_neg point
  map_midpoint := by
    intro left right
    apply Subtype.ext
    exact embedding.map_midpoint left right
  map_latticeAbs := by
    intro point
    apply Subtype.ext
    exact embedding.map_latticeAbs point
  map_normPredicate := embedding.map_normPredicate

/-- An embedding between concrete unit balls extends to a lattice-linear
isometry of the original ambient Banach lattices. -/
theorem exists_latticeLinearIsometry_ofBundled
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [RealBanachLattice F]
    (map : Embedding (ExternalStructure.ofBundled (Structure.ofRealBanachLattice F))
      (ExternalStructure.ofBundled (Structure.ofRealBanachLattice E))) :
    ∃ extension : LatticeLinearIsometry F E,
      ∀ point : ClosedUnitBall F, extension.unitBallMap point = map point := by
  let identity := Embedding.id (ExternalStructure.ofBundled (Structure.ofRealBanachLattice F))
  let A := identity.rangeRawSubstructure
  let raw : RawUnitBallEmbedding A E :=
    { toFun := fun point => map point.1
      map_zero' := map.map_zero
      map_neg' := fun point => map.map_neg point.1
      map_midpoint' := fun left right => map.map_midpoint left.1 right.1
      map_latticeAbs' := fun point => map.map_latticeAbs point.1
      map_normPredicate' := fun point =>
        congrArg Subtype.val (map.map_normPredicate point.1) }
  have ballMem (point : ClosedUnitBall F) : point.1 ∈ A.generatedSublattice :=
    A.valueSet_subset_generatedSublattice ⟨point, ⟨point, rfl⟩, rfl⟩
  have allMem (point : F) : point ∈ A.generatedSublattice := by
    let scale : ℝ := max 1 ‖point‖
    have positive : 0 < scale := zero_lt_one.trans_le (le_max_left _ _)
    let scaled : ClosedUnitBall F := ⟨scale⁻¹ • point, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
        ← div_eq_inv_mul, div_le_one positive]
      exact le_max_right _ _⟩
    have member := A.generatedSublattice.toClosedSubmodule.smul_mem scale (ballMem scaled)
    change scale • scale⁻¹ • point ∈ A.generatedSublattice at member
    rwa [smul_inv_smul₀ positive.ne'] at member
  letI : RealBanachLattice A.generatedSublattice.Space :=
    A.generatedSublattice.spaceRealBanachLattice
  let intoGenerated : LatticeLinearIsometry F A.generatedSublattice.Space :=
    { toLinearIsometry :=
        { toFun := fun point => ⟨point, allMem point⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          norm_map' := fun _ => rfl }
      map_latticeAbs' := fun _ => rfl }
  refine ⟨raw.generatedLatticeLinearIsometry.comp intoGenerated, ?_⟩
  intro point
  apply Subtype.ext
  exact raw.generatedLatticeLinearIsometry_apply_rawPoint
    (identity.toRangeRawSubstructure point)

/-- An onto embedding between concrete unit balls extends to an onto
lattice-linear isometry, even when the ambient lattices are in different universes. -/
theorem exists_surjective_latticeLinearIsometry_ofBundled_agreeing
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
    (map : Embedding (ofBundled (Structure.ofRealBanachLattice E))
      (ofBundled (Structure.ofRealBanachLattice F)))
    (onto : Function.Surjective map) :
    ∃ isometry : LatticeLinearIsometry E F, Function.Surjective isometry ∧
      ∀ x : ClosedUnitBall E, isometry.unitBallMap x = map x := by
  obtain ⟨isometry, agrees⟩ := map.exists_latticeLinearIsometry_ofBundled
  refine ⟨isometry, ?_, agrees⟩
  intro point
  let scale : ℝ := max 1 ‖point‖
  have positive : 0 < scale := zero_lt_one.trans_le (le_max_left _ _)
  let unit : ClosedUnitBall F := ⟨scale⁻¹ • point, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
      ← div_eq_inv_mul, div_le_one positive]
    exact le_max_right _ _⟩
  obtain ⟨preimage, mapped⟩ := onto unit
  change ClosedUnitBall E at preimage
  refine ⟨scale • preimage.1, ?_⟩
  have onBall : isometry preimage.1 = scale⁻¹ • point :=
    congrArg Subtype.val ((agrees preimage).trans mapped)
  rw [isometry.map_smul, onBall, smul_inv_smul₀ positive.ne']

/-- An onto embedding between concrete unit balls extends to an onto
lattice-linear isometry, even when the ambient lattices are in different universes. -/
theorem exists_surjective_latticeLinearIsometry_ofBundled
    {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]
    (map : Embedding (ofBundled (Structure.ofRealBanachLattice E))
      (ofBundled (Structure.ofRealBanachLattice F)))
    (onto : Function.Surjective map) :
    ∃ isometry : LatticeLinearIsometry E F, Function.Surjective isometry := by
  obtain ⟨f, surj, _⟩ := exists_surjective_latticeLinearIsometry_ofBundled_agreeing map onto
  exact ⟨f, surj⟩

end BoundedUnitBall.ExternalStructure.Embedding

end

end GurarijBanachLattice
