import GurarijBanachLattice.ModelTheory.ExternalHullEmbedding
import GurarijBanachLattice.ContinuousLogic.RawSubstructure

/-!
# Model substructures of the external unit-ball theory

This file equips a raw bounded-language substructure with its inherited
external structure.  If that structure satisfies the concrete rational
Banach-lattice theory, fullness recovers every point of the unit ball of its
generated closed Banach sublattice.  The canonical inclusion is therefore an
external isomorphism onto that unit ball.
-/

namespace GurarijBanachLattice

open Set

noncomputable section

universe u v

namespace LinearIsometry

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restrict a real linear isometry to the scaled closed unit balls. -/
def closedUnitBallMap (embedding : X →ₗᵢ[ℝ] Y) :
    ClosedUnitBall X → ClosedUnitBall Y := fun point =>
  ⟨embedding point.1, by simpa only [embedding.norm_map] using point.2⟩

@[simp]
theorem closedUnitBallMap_val (embedding : X →ₗᵢ[ℝ] Y)
    (point : ClosedUnitBall X) :
    (closedUnitBallMap embedding point).1 = embedding point.1 :=
  rfl

/-- A dense real linear isometry remains dense after restriction to the
scaled closed unit balls. -/
theorem closedUnitBallMap_denseRange (embedding : X →ₗᵢ[ℝ] Y)
    (dense : DenseRange embedding) :
    DenseRange (closedUnitBallMap embedding) := by
  rw [Metric.denseRange_iff]
  intro target radius radiusPositive
  obtain ⟨point, pointClose⟩ :=
    Metric.denseRange_iff.mp dense target.1 radius radiusPositive
  have pointNormClose : ‖embedding point - target.1‖ < radius := by
    simpa only [dist_eq_norm, norm_sub_rev] using pointClose
  by_cases pointUnit : ‖point‖ ≤ 1
  · refine ⟨⟨point, pointUnit⟩, ?_⟩
    rw [ClosedUnitBall.dist_eq_half_norm, norm_smul]
    simp only [closedUnitBallMap_val, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [norm_sub_rev]
    linarith
  · have pointLarge : 1 < ‖point‖ := lt_of_not_ge pointUnit
    have pointPositive : 0 < ‖point‖ := zero_lt_one.trans pointLarge
    have scaledUnit : ‖‖point‖⁻¹ • point‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg point)),
        inv_mul_cancel₀ pointPositive.ne']
    refine ⟨⟨‖point‖⁻¹ • point, scaledUnit⟩, ?_⟩
    have inverseLeOne : ‖point‖⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ pointLarge.le
    have radialDistance :
        ‖embedding (‖point‖⁻¹ • point) - embedding point‖ =
          ‖point‖ - 1 := by
      rw [embedding.map_smul,
        show ‖point‖⁻¹ • embedding point - embedding point =
            (‖point‖⁻¹ - 1) • embedding point by module,
        norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr inverseLeOne), embedding.norm_map]
      field_simp [pointPositive.ne']
      ring
    have boundaryDistance :
        ‖point‖ - 1 ≤ ‖embedding point - target.1‖ := by
      calc
        ‖point‖ - 1 = ‖embedding point‖ - 1 := by rw [embedding.norm_map]
        _ ≤ ‖embedding point‖ - ‖target.1‖ :=
          sub_le_sub_left target.2 _
        _ ≤ ‖embedding point - target.1‖ := norm_sub_norm_le _ _
    have finalDistance :
        ‖embedding (‖point‖⁻¹ • point) - target.1‖ < 2 * radius := by
      calc
        _ ≤ ‖embedding (‖point‖⁻¹ • point) - embedding point‖ +
            ‖embedding point - target.1‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le
              (embedding (‖point‖⁻¹ • point) - embedding point)
              (embedding point - target.1)
        _ ≤ 2 * ‖embedding point - target.1‖ := by
          rw [radialDistance]
          linarith
        _ < 2 * radius := by linarith
    rw [ClosedUnitBall.dist_eq_half_norm, norm_smul]
    simp only [closedUnitBallMap_val, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [norm_sub_rev]
    linarith

end LinearIsometry

namespace RawUnitBallSubstructure

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

attribute [local instance] ClosedBanachSublattice.spaceRealBanachLattice

/-- A raw unit-ball substructure with its inherited complete metric and
primitive bounded-language operations. -/
def toExternalStructure (A : RawUnitBallSubstructure E) :
    BoundedUnitBall.ExternalStructure.{u} where
  Carrier := A.Space
  metricSpace := inferInstance
  completeSpace := inferInstance
  dist_le_one := by
    intro left right
    change dist left.1 right.1 ≤ 1
    exact ClosedUnitBall.dist_le_one left.1 right.1
  zero := A.zero
  neg := A.neg
  midpoint := A.midpoint
  latticeAbs := A.latticeAbs
  normPredicate := fun point => normTruthValue point.1
  neg_isometry := Isometry.of_dist_eq fun left right => by
    change dist (A.neg left).1 (A.neg right).1 = dist left.1 right.1
    exact ClosedUnitBall.neg_isometry.dist_eq left.1 right.1
  midpoint_dist_le := by
    intro left₁ right₁ left₂ right₂
    change dist (A.midpoint left₁ right₁).1
        (A.midpoint left₂ right₂).1 ≤
      (dist left₁.1 left₂.1 + dist right₁.1 right₂.1) / 2
    exact ClosedUnitBall.midpoint_dist_le left₁.1 right₁.1 left₂.1 right₂.1
  latticeAbs_lipschitz := LipschitzWith.of_dist_le_mul fun left right => by
    change dist (A.latticeAbs left).1 (A.latticeAbs right).1 ≤
      (1 : ℝ) * dist left.1 right.1
    exact ClosedUnitBall.latticeAbs_lipschitz.dist_le_mul left.1 right.1
  normPredicate_dist_le := by
    intro left right
    change |‖left.1.1‖ - ‖right.1.1‖| ≤ 2 * dist left.1 right.1
    exact ClosedUnitBall.normPredicate_dist_le left.1 right.1
  dist_eq_normPredicate_midpoint_neg := by
    intro left right
    change dist left.1 right.1 =
      (normTruthValue (A.midpoint left (A.neg right)).1 : ℝ)
    rw [ClosedUnitBall.dist_eq_half_norm]
    simp only [normTruthValue_val, midpoint_val, neg_val,
      ClosedUnitBall.midpoint_val, ClosedUnitBall.neg_val, sub_eq_add_neg]

/-- Fullness in the inherited external model doubles every raw point whose
ambient norm is at most one half. -/
theorem exists_double_of_isModel
    (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory)
    (point : A.Space) (pointSmall : ‖point.1.1‖ ≤ (1 / 2 : ℝ)) :
    ∃ doubled : A.Space, doubled.1.1 = (2 : ℝ) • point.1.1 := by
  have externalSmall :
      ((A.toExternalStructure.normPredicate point :
        TruthValue) : ℝ) ≤ (1 / 2 : ℝ) := by
    exact pointSmall
  let doubled :=
    BoundedUnitBall.ExternalStructure.radialDouble modelTheory point
      externalSmall
  refine ⟨doubled, ?_⟩
  have midpointEq :=
    BoundedUnitBall.ExternalStructure.midpoint_radialDouble_zero
      modelTheory point externalSmall
  have ambientEq := congrArg (fun rawPoint : A.Space => rawPoint.1.1) midpointEq
  change (1 / 2 : ℝ) • (doubled.1.1 + 0) = point.1.1 at ambientEq
  rw [add_zero] at ambientEq
  calc
    doubled.1.1 = (2 : ℝ) • ((1 / 2 : ℝ) • doubled.1.1) := by
      module
    _ = (2 : ℝ) • point.1.1 := by rw [ambientEq]

/-- Iterating fullness realizes every admissible power-of-two expansion
inside the raw carrier. -/
theorem exists_pow_two_smul_of_isModel
    (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : A.Space)
    (expandedBound : ‖((2 : ℝ) ^ exponent) • point.1.1‖ ≤ 1) :
    ∃ expanded : A.Space,
      expanded.1.1 = ((2 : ℝ) ^ exponent) • point.1.1 := by
  induction exponent generalizing point with
  | zero =>
      refine ⟨point, ?_⟩
      simp
  | succ exponent induction =>
      have previousSmall :
          ‖((2 : ℝ) ^ exponent) • point.1.1‖ ≤ (1 / 2 : ℝ) := by
        simp only [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)] at expandedBound ⊢
        rw [pow_succ] at expandedBound
        nlinarith [norm_nonneg point.1.1,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) exponent]
      obtain ⟨previous, previousEq⟩ := induction point (by linarith)
      obtain ⟨expanded, expandedEq⟩ :=
        A.exists_double_of_isModel modelTheory previous (by
          rw [previousEq]
          exact previousSmall)
      refine ⟨expanded, ?_⟩
      rw [expandedEq, previousEq, pow_succ]
      module

/-- Every algebraic-span point of norm at most one already belongs to the raw
carrier once that carrier satisfies fullness. -/
theorem exists_rawPoint_eq_span_of_norm_le
    (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory)
    (point : A.linearSpan) (pointBound : ‖point.1‖ ≤ 1) :
    ∃ rawPoint : A.Space, rawPoint.1.1 = point.1 := by
  by_cases pointZero : point = 0
  · refine ⟨A.zero, ?_⟩
    rw [pointZero]
    rfl
  · obtain ⟨scale, scalePositive, rawPoint, rawPointEq⟩ :=
      RawUnitBallEmbedding.exists_positive_smul_eq_rawPoint A point pointZero
    obtain ⟨exponent, powerLarge⟩ :=
      pow_unbounded_of_one_lt scale⁻¹ (by norm_num : (1 : ℝ) < 2)
    have oneLtScaledPower :
        1 < (2 : ℝ) ^ exponent * scale := by
      have multiplied := mul_lt_mul_of_pos_right powerLarge scalePositive
      rw [inv_mul_cancel₀ (ne_of_gt scalePositive)] at multiplied
      exact multiplied
    let coefficient : Set.Icc (0 : ℝ) 1 :=
      ⟨((2 : ℝ) ^ exponent * scale)⁻¹,
        inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) exponent)
          scalePositive.le),
        inv_le_one_of_one_le₀ oneLtScaledPower.le⟩
    let contracted := A.segment rawPoint A.zero coefficient
    have contractedEq :
        contracted.1.1 = ((2 : ℝ) ^ exponent)⁻¹ • point.1 := by
      dsimp only [contracted]
      rw [A.segment_val, rawPointEq, A.zero_val,
        ClosedUnitBall.zero_val, smul_zero, add_zero, smul_smul]
      congr 1
      dsimp only [coefficient]
      field_simp [ne_of_gt scalePositive]
    have expandedBound :
        ‖((2 : ℝ) ^ exponent) • contracted.1.1‖ ≤ 1 := by
      rw [contractedEq, smul_smul]
      have powerNonzero : (2 : ℝ) ^ exponent ≠ 0 := by positivity
      rw [mul_inv_cancel₀ powerNonzero, one_smul]
      exact pointBound
    obtain ⟨expanded, expandedEq⟩ :=
      A.exists_pow_two_smul_of_isModel modelTheory exponent contracted
        expandedBound
    refine ⟨expanded, ?_⟩
    rw [expandedEq, contractedEq, smul_smul]
    have powerNonzero : (2 : ℝ) ^ exponent ≠ 0 := by positivity
    rw [mul_inv_cancel₀ powerNonzero, one_smul]

/-- When the inherited raw carrier models the concrete theory, its canonical
map into the generated closed sublattice has dense range on unit balls. -/
theorem denseRange_generatedUnitBallMap_of_isModel
    (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory) :
    DenseRange A.generatedUnitBallMap := by
  have spanDense : DenseRange
      (LinearIsometry.closedUnitBallMap
        (RawUnitBallEmbedding.spanInclusion A)) :=
    LinearIsometry.closedUnitBallMap_denseRange
      (RawUnitBallEmbedding.spanInclusion A)
      (RawUnitBallEmbedding.denseRange_spanInclusion A)
  rw [Metric.denseRange_iff] at spanDense ⊢
  intro target radius radiusPositive
  obtain ⟨spanPoint, spanPointClose⟩ :=
    spanDense target radius radiusPositive
  obtain ⟨rawPoint, rawPointEq⟩ :=
    A.exists_rawPoint_eq_span_of_norm_le modelTheory spanPoint.1 spanPoint.2
  refine ⟨rawPoint, ?_⟩
  have mappedEq :
      A.generatedUnitBallMap rawPoint =
        LinearIsometry.closedUnitBallMap
          (RawUnitBallEmbedding.spanInclusion A) spanPoint := by
    apply Subtype.ext
    apply Subtype.ext
    exact rawPointEq
  rw [mappedEq]
  exact spanPointClose

/-- A raw carrier satisfying the concrete theory is the whole closed unit
ball of the closed Banach sublattice that it generates. -/
theorem generatedUnitBallMap_surjective_of_isModel
    (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory) :
    Function.Surjective A.generatedUnitBallMap := by
  have rangeClosed : IsClosed (Set.range A.generatedUnitBallMap) :=
    (RawUnitBallEmbedding.generatedInclusion A).isometry.antilipschitz.isClosed_range
      (RawUnitBallEmbedding.generatedInclusion A).isometry.uniformContinuous
  have rangeDense := A.denseRange_generatedUnitBallMap_of_isModel modelTheory
  apply Set.range_eq_univ.mp
  exact rangeClosed.closure_eq.symm.trans
    (dense_iff_closure_eq.mp rangeDense)

end RawUnitBallSubstructure

namespace RawUnitBallEmbedding

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]
  {A : RawUnitBallSubstructure E}
  {F : Type v}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [RealBanachLattice F]

/-- A primitive raw embedding is an external bounded-language embedding from
the raw carrier with its inherited structure. -/
def toExternalEmbedding (embedding : RawUnitBallEmbedding A F) :
    BoundedUnitBall.ExternalStructure.Embedding A.toExternalStructure
      (BoundedUnitBall.ExternalStructure.ofBundled
        (BoundedUnitBall.Structure.ofRealBanachLattice F)) where
  toFun := embedding
  dist_eq := embedding.dist_eq
  map_zero := embedding.map_zero
  map_neg := embedding.map_neg
  map_midpoint := embedding.map_midpoint
  map_latticeAbs := embedding.map_latticeAbs
  map_normPredicate := by
    intro point
    apply Subtype.ext
    exact embedding.map_normPredicate point

end RawUnitBallEmbedding

namespace RawUnitBallSubstructure

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

attribute [local instance] ClosedBanachSublattice.spaceRealBanachLattice

/-- A raw carrier satisfying the concrete theory is equivalent to the full
unit ball of its generated closed Banach sublattice. -/
def generatedUnitBallEquiv (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory) :
    A.Space ≃ ClosedUnitBall A.generatedSublattice.Space :=
  Equiv.ofBijective A.generatedUnitBallMap
    ⟨(RawUnitBallEmbedding.generatedInclusion A).injective,
      A.generatedUnitBallMap_surjective_of_isModel modelTheory⟩

/-- The preceding equivalence preserves the inherited metric and every
primitive bounded-language symbol. -/
def generatedExternalIsomorphism (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory) :
    BoundedUnitBall.ExternalStructure.Isomorphism A.toExternalStructure
      (BoundedUnitBall.ExternalStructure.ofBundled
        (BoundedUnitBall.Structure.ofRealBanachLattice
          A.generatedSublattice.Space)) where
  toEquiv := A.generatedUnitBallEquiv modelTheory
  dist_eq := (RawUnitBallEmbedding.generatedInclusion A).dist_eq
  map_zero := (RawUnitBallEmbedding.generatedInclusion A).map_zero
  map_neg := (RawUnitBallEmbedding.generatedInclusion A).map_neg
  map_midpoint := (RawUnitBallEmbedding.generatedInclusion A).map_midpoint
  map_latticeAbs :=
    (RawUnitBallEmbedding.generatedInclusion A).map_latticeAbs
  map_normPredicate := by
    intro point
    apply Subtype.ext
    exact (RawUnitBallEmbedding.generatedInclusion A).map_normPredicate point

/-- In particular, an inherited raw substructure which models the concrete
theory is the intended unit ball of its generated closed Banach sublattice. -/
theorem isRealBanachLatticeUnitBall_toExternalStructure_of_isModel
    (A : RawUnitBallSubstructure E)
    (modelTheory : A.toExternalStructure.IsModel
      BoundedUnitBall.rationalRealBanachLatticeAxiomTheory) :
    BoundedUnitBall.ExternalStructure.IsRealBanachLatticeUnitBall
      A.toExternalStructure :=
  ⟨BoundedUnitBall.Structure.ofRealBanachLattice
      A.generatedSublattice.Space,
    ⟨A.generatedExternalIsomorphism modelTheory⟩⟩

end RawUnitBallSubstructure

end

end GurarijBanachLattice
