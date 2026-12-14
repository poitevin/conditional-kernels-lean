import GurarijBanachLattice.Foundations.ClosedBanachSublattice
import GurarijBanachLattice.Foundations.DyadicTerm
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Raw substructures of the bounded Banach-lattice language

A language substructure of a model need not itself be the full unit ball of
a Banach lattice.  This file keeps that distinction explicit.  It packages
the closed, absolutely convex unit-ball carrier preserved by the functional
language, its generated closed Banach sublattice, and the primitive notion of
a language embedding.  Norm preservation already makes such an embedding an
isometry because the midpoint of `x` and `-y` encodes `(x-y)/2`.

The later linear-extension theorem must still show that this raw map extends
from the carrier to the real span and then to the generated closed Banach
sublattice; no such extension is assumed here.
-/

namespace GurarijBanachLattice

open Set

noncomputable section

universe u v w

/-- A concrete raw substructure of the closed unit ball in the five-symbol
bounded Banach-lattice language.  Absolute convexity records the real-convex
closure obtained from midpoint closure, metric closedness, and symmetry. -/
structure RawUnitBallSubstructure (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] where
  carrier : Set (ClosedUnitBall E)
  isClosed' : IsClosed carrier
  zero_mem' : ClosedUnitBall.zero ∈ carrier
  neg_mem' : ∀ {point}, point ∈ carrier →
    ClosedUnitBall.neg point ∈ carrier
  midpoint_mem' : ∀ {left right}, left ∈ carrier → right ∈ carrier →
    ClosedUnitBall.midpoint left right ∈ carrier
  latticeAbs_mem' : ∀ {point}, point ∈ carrier →
    ClosedUnitBall.latticeAbs point ∈ carrier
  absConvex_values' : AbsConvex ℝ (Subtype.val '' carrier)

namespace RawUnitBallSubstructure

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

instance : SetLike (RawUnitBallSubstructure E) (ClosedUnitBall E) where
  coe A := A.carrier
  coe_injective' := by
    intro A B h
    cases A
    cases B
    congr

instance : PartialOrder (RawUnitBallSubstructure E) :=
  PartialOrder.ofSetLike (RawUnitBallSubstructure E) (ClosedUnitBall E)

/-- The metric subtype carried by a raw language substructure. -/
abbrev Space (A : RawUnitBallSubstructure E) : Type u := A.carrier

instance (A : RawUnitBallSubstructure E) : CompleteSpace A.Space := by
  apply IsComplete.completeSpace_coe
  exact A.isClosed'.isComplete

def zero (A : RawUnitBallSubstructure E) : A.Space :=
  ⟨ClosedUnitBall.zero, A.zero_mem'⟩

def neg (A : RawUnitBallSubstructure E) (point : A.Space) : A.Space :=
  ⟨ClosedUnitBall.neg point.1, A.neg_mem' point.2⟩

def midpoint (A : RawUnitBallSubstructure E) (left right : A.Space) : A.Space :=
  ⟨ClosedUnitBall.midpoint left.1 right.1,
    A.midpoint_mem' left.2 right.2⟩

def latticeAbs (A : RawUnitBallSubstructure E) (point : A.Space) : A.Space :=
  ⟨ClosedUnitBall.latticeAbs point.1, A.latticeAbs_mem' point.2⟩

@[simp] theorem zero_val (A : RawUnitBallSubstructure E) :
    A.zero.1 = ClosedUnitBall.zero := rfl

@[simp] theorem neg_val (A : RawUnitBallSubstructure E) (point : A.Space) :
    (A.neg point).1 = ClosedUnitBall.neg point.1 := rfl

@[simp] theorem midpoint_val (A : RawUnitBallSubstructure E)
    (left right : A.Space) :
    (A.midpoint left right).1 = ClosedUnitBall.midpoint left.1 right.1 := rfl

@[simp] theorem latticeAbs_val (A : RawUnitBallSubstructure E)
    (point : A.Space) :
    (A.latticeAbs point).1 = ClosedUnitBall.latticeAbs point.1 := rfl

/-- A raw point signed according to the sign of a real coefficient. -/
def signedPoint (A : RawUnitBallSubstructure E) (coefficient : ℝ)
    (point : A.Space) : A.Space :=
  if 0 ≤ coefficient then point else A.neg point

theorem abs_smul_signedPoint_val (A : RawUnitBallSubstructure E)
    (coefficient : ℝ) (point : A.Space) :
    |coefficient| • (A.signedPoint coefficient point).1.1 =
      coefficient • point.1.1 := by
  by_cases h : 0 ≤ coefficient
  · simp [signedPoint, h, abs_of_nonneg h]
  · have hlt : coefficient < 0 := lt_of_not_ge h
    simp [signedPoint, h, abs_of_neg hlt]

/-- Evaluation of a bounded-language term inside a raw carrier. -/
def eval {n : ℕ} (A : RawUnitBallSubstructure E)
    (assignment : Fin n → A.Space) : UnitBallTerm n → A.Space
  | .variable i => assignment i
  | .zero => A.zero
  | .neg term => A.neg (A.eval assignment term)
  | .midpoint left right =>
      A.midpoint (A.eval assignment left) (A.eval assignment right)
  | .latticeAbs term => A.latticeAbs (A.eval assignment term)

@[simp]
theorem eval_val {n : ℕ} (A : RawUnitBallSubstructure E)
    (assignment : Fin n → A.Space) (term : UnitBallTerm n) :
    (A.eval assignment term).1 =
      term.eval (fun i ↦ (assignment i).1) := by
  induction term with
  | «variable» i => rfl
  | zero => rfl
  | neg term induction => simp [eval, induction]
  | midpoint left right leftInduction rightInduction =>
      simp [eval, leftInduction, rightInduction]
  | latticeAbs term induction => simp [eval, induction]

/-- The point at dyadic coefficient `numerator / 2 ^ exponent` on the
segment from `right` to `left`, constructed using only language terms. -/
def dyadicSegment (A : RawUnitBallSubstructure E)
    (exponent numerator : ℕ) (bound : numerator ≤ 2 ^ exponent)
    (left right : A.Space) : A.Space :=
  A.eval ![left, right]
    (UnitDyadic.natDivPowSegmentTerm exponent numerator bound
      (.variable 0) (.variable 1))

@[simp]
theorem dyadicSegment_val (A : RawUnitBallSubstructure E)
    (exponent numerator : ℕ) (bound : numerator ≤ 2 ^ exponent)
    (left right : A.Space) :
    (A.dyadicSegment exponent numerator bound left right).1.1 =
      ((numerator : ℝ) / (2 : ℝ) ^ exponent) • left.1.1 +
        (1 - (numerator : ℝ) / (2 : ℝ) ^ exponent) •
          right.1.1 := by
  rw [dyadicSegment, A.eval_val]
  simpa using UnitDyadic.natDivPowSegmentTerm_eval_val exponent numerator
    bound (.variable 0) (.variable 1)
      (fun i ↦ (![left, right] i).1)

/-- Ambient values of the raw unit-ball carrier. -/
def valueSet (A : RawUnitBallSubstructure E) : Set E :=
  Subtype.val '' A.carrier

theorem valueSet_eq_range (A : RawUnitBallSubstructure E) :
    A.valueSet = Set.range (fun point : A.Space ↦ point.1.1) := by
  ext value
  constructor
  · rintro ⟨point, pointMem, rfl⟩
    exact ⟨⟨point, pointMem⟩, rfl⟩
  · rintro ⟨point, rfl⟩
    exact ⟨point.1, point.2, rfl⟩

theorem absConvex_valueSet (A : RawUnitBallSubstructure E) :
    AbsConvex ℝ A.valueSet := A.absConvex_values'

theorem segmentValue_mem (A : RawUnitBallSubstructure E)
    (left right : A.Space) (coefficient : Set.Icc (0 : ℝ) 1) :
    coefficient.1 • left.1.1 + (1 - coefficient.1) • right.1.1 ∈
      A.valueSet := by
  apply A.absConvex_valueSet.2
  · exact ⟨left.1, left.2, rfl⟩
  · exact ⟨right.1, right.2, rfl⟩
  · exact coefficient.2.1
  · exact sub_nonneg.2 coefficient.2.2
  · ring

/-- The point at an arbitrary real coefficient on a segment in the raw
carrier.  Absolute convexity supplies membership; its ambient value is
canonical even though the membership witness is chosen. -/
noncomputable def segment (A : RawUnitBallSubstructure E)
    (left right : A.Space) (coefficient : Set.Icc (0 : ℝ) 1) : A.Space :=
  ⟨Classical.choose (A.segmentValue_mem left right coefficient),
    (Classical.choose_spec (A.segmentValue_mem left right coefficient)).1⟩

@[simp]
theorem segment_val (A : RawUnitBallSubstructure E)
    (left right : A.Space) (coefficient : Set.Icc (0 : ℝ) 1) :
    (A.segment left right coefficient).1.1 =
      coefficient.1 • left.1.1 +
        (1 - coefficient.1) • right.1.1 :=
  (Classical.choose_spec (A.segmentValue_mem left right coefficient)).2

theorem segment_continuous (A : RawUnitBallSubstructure E)
    (left right : A.Space) :
    Continuous (A.segment left right) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  have h : Continuous (fun coefficient : Set.Icc (0 : ℝ) 1 ↦
      (1 / 2 : ℝ) •
        (coefficient.1 • left.1.1 +
          (1 - coefficient.1) • right.1.1)) := by
    fun_prop
  convert h using 1
  funext coefficient
  simp only [Function.comp_apply, ClosedUnitBall.scaleMap, segment_val]

theorem centerMassValue_mem {I : Type w}
    (A : RawUnitBallSubstructure E) (indices : Finset I)
    (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (sumPositive : 0 < ∑ i ∈ indices, weights i) :
    indices.centerMass weights (fun i ↦ (points i).1.1) ∈ A.valueSet := by
  apply A.absConvex_valueSet.2.centerMass_mem weightsNonnegative sumPositive
  intro i hi
  exact ⟨(points i).1, (points i).2, rfl⟩

/-- The center of mass of finitely many raw points with nonnegative weights
of positive total. -/
noncomputable def centerMassPoint {I : Type w}
    (A : RawUnitBallSubstructure E) (indices : Finset I)
    (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (sumPositive : 0 < ∑ i ∈ indices, weights i) : A.Space :=
  ⟨Classical.choose
      (A.centerMassValue_mem indices weights points weightsNonnegative
        sumPositive),
    (Classical.choose_spec
      (A.centerMassValue_mem indices weights points weightsNonnegative
        sumPositive)).1⟩

@[simp]
theorem centerMassPoint_val {I : Type w}
    (A : RawUnitBallSubstructure E) (indices : Finset I)
    (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (sumPositive : 0 < ∑ i ∈ indices, weights i) :
    (A.centerMassPoint indices weights points weightsNonnegative
      sumPositive).1.1 =
      indices.centerMass weights (fun i ↦ (points i).1.1) :=
  (Classical.choose_spec
    (A.centerMassValue_mem indices weights points weightsNonnegative
      sumPositive)).2

/-- A finite convex combination, specialized to weights of total one. -/
noncomputable def convexCombinationPoint {I : Type w}
    (A : RawUnitBallSubstructure E) (indices : Finset I)
    (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (weightsSum : ∑ i ∈ indices, weights i = 1) : A.Space :=
  A.centerMassPoint indices weights points weightsNonnegative
    (weightsSum.symm ▸ zero_lt_one)

@[simp]
theorem convexCombinationPoint_val {I : Type w}
    (A : RawUnitBallSubstructure E) (indices : Finset I)
    (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (weightsSum : ∑ i ∈ indices, weights i = 1) :
    (A.convexCombinationPoint indices weights points weightsNonnegative
      weightsSum).1.1 = ∑ i ∈ indices, weights i • (points i).1.1 := by
  rw [convexCombinationPoint, A.centerMassPoint_val,
    Finset.centerMass_eq_of_sum_1 indices
      (fun i ↦ (points i).1.1) weightsSum]

/-- The algebraic real span on which the finite-linear-combination formula
for extending a raw embedding must first be shown well defined. -/
def linearSpan (A : RawUnitBallSubstructure E) : Submodule ℝ E :=
  Submodule.span ℝ A.valueSet

theorem valueSet_subset_linearSpan (A : RawUnitBallSubstructure E) :
    A.valueSet ⊆ A.linearSpan :=
  Submodule.subset_span

/-- The closed Banach sublattice generated by the raw carrier. -/
def generatedSublattice (A : RawUnitBallSubstructure E) :
    ClosedBanachSublattice E :=
  ClosedBanachSublattice.generated A.valueSet

theorem valueSet_subset_generatedSublattice (A : RawUnitBallSubstructure E) :
    A.valueSet ⊆ A.generatedSublattice :=
  ClosedBanachSublattice.subset_generated A.valueSet

theorem linearSpan_le_generatedSublattice
    (A : RawUnitBallSubstructure E) :
    A.linearSpan ≤ A.generatedSublattice.toClosedSubmodule.toSubmodule :=
  Submodule.span_le.mpr A.valueSet_subset_generatedSublattice

/-- A raw point regarded as a point of its generated closed Banach
sublattice. -/
def generatedPoint (A : RawUnitBallSubstructure E) (point : A.Space) :
    A.generatedSublattice.Space :=
  ⟨point.1.1, A.valueSet_subset_generatedSublattice ⟨point.1, point.2, rfl⟩⟩

/-- A raw point regarded as a unit-ball point of the closed Banach
sublattice it generates. -/
def generatedUnitBallMap (A : RawUnitBallSubstructure E) (point : A.Space) :
    ClosedUnitBall A.generatedSublattice.Space :=
  ⟨A.generatedPoint point, point.1.2⟩

end RawUnitBallSubstructure

/-- An embedding of a raw language substructure into the unit ball of a
Banach lattice.  The norm predicate is recorded separately from the four
functional symbols. -/
structure RawUnitBallEmbedding
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Lattice E] [RealBanachLattice E]
    (A : RawUnitBallSubstructure E)
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [Lattice F] [RealBanachLattice F] where
  toFun : A.Space → ClosedUnitBall F
  map_zero' : toFun A.zero = ClosedUnitBall.zero
  map_neg' : ∀ point, toFun (A.neg point) = ClosedUnitBall.neg (toFun point)
  map_midpoint' : ∀ left right,
    toFun (A.midpoint left right) =
      ClosedUnitBall.midpoint (toFun left) (toFun right)
  map_latticeAbs' : ∀ point,
    toFun (A.latticeAbs point) = ClosedUnitBall.latticeAbs (toFun point)
  map_normPredicate' : ∀ point,
    ClosedUnitBall.normPredicate (toFun point) =
      ClosedUnitBall.normPredicate point.1

namespace RawUnitBallEmbedding

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [RealBanachLattice E]
  {A : RawUnitBallSubstructure E}
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [RealBanachLattice F]

attribute [local instance]
  ClosedBanachSublattice.spaceRealBanachLattice

instance : CoeFun (RawUnitBallEmbedding A F)
    (fun _ ↦ A.Space → ClosedUnitBall F) := ⟨toFun⟩

@[simp] theorem map_zero (f : RawUnitBallEmbedding A F) :
    f A.zero = ClosedUnitBall.zero := f.map_zero'

@[simp] theorem map_neg (f : RawUnitBallEmbedding A F) (point : A.Space) :
    f (A.neg point) = ClosedUnitBall.neg (f point) := f.map_neg' point

@[simp] theorem map_midpoint (f : RawUnitBallEmbedding A F)
    (left right : A.Space) :
    f (A.midpoint left right) = ClosedUnitBall.midpoint (f left) (f right) :=
  f.map_midpoint' left right

@[simp] theorem map_latticeAbs (f : RawUnitBallEmbedding A F)
    (point : A.Space) :
    f (A.latticeAbs point) = ClosedUnitBall.latticeAbs (f point) :=
  f.map_latticeAbs' point

@[simp] theorem map_normPredicate (f : RawUnitBallEmbedding A F)
    (point : A.Space) :
    ClosedUnitBall.normPredicate (f point) =
      ClosedUnitBall.normPredicate point.1 := f.map_normPredicate' point

/-- Norm preservation plus midpoint and negation preservation recovers the
scaled metric, so a raw language embedding is automatically an isometry. -/
theorem dist_eq (f : RawUnitBallEmbedding A F) (left right : A.Space) :
    dist (f left) (f right) = dist left right := by
  have hnorm := f.map_normPredicate (A.midpoint left (A.neg right))
  rw [f.map_midpoint, f.map_neg] at hnorm
  change dist (f left) (f right) = dist left.1 right.1
  rw [ClosedUnitBall.dist_eq_half_norm, ClosedUnitBall.dist_eq_half_norm]
  simpa only [ClosedUnitBall.normPredicate, ClosedUnitBall.midpoint_val,
    ClosedUnitBall.neg_val, sub_eq_add_neg] using hnorm

theorem isometry (f : RawUnitBallEmbedding A F) : Isometry f :=
  Isometry.of_dist_eq fun left right ↦ f.dist_eq left right

theorem injective (f : RawUnitBallEmbedding A F) : Function.Injective f :=
  f.isometry.injective

theorem continuous (f : RawUnitBallEmbedding A F) : Continuous f :=
  f.isometry.continuous

/-- Raw embeddings commute with every bounded-language term. -/
theorem eval_map {n : ℕ} (f : RawUnitBallEmbedding A F)
    (assignment : Fin n → A.Space) (term : UnitBallTerm n) :
    f (A.eval assignment term) =
      term.eval (fun i ↦ f (assignment i)) := by
  induction term with
  | «variable» i => rfl
  | zero => simp [RawUnitBallSubstructure.eval]
  | neg term induction => simp [RawUnitBallSubstructure.eval, induction]
  | midpoint left right leftInduction rightInduction =>
      simp [RawUnitBallSubstructure.eval, leftInduction, rightInduction]
  | latticeAbs term induction =>
      simp [RawUnitBallSubstructure.eval, induction]

/-- Raw embeddings preserve every dyadic segment coefficient because its
point is represented by a genuine bounded-language term. -/
theorem map_dyadicSegment (f : RawUnitBallEmbedding A F)
    (exponent numerator : ℕ) (bound : numerator ≤ 2 ^ exponent)
    (left right : A.Space) :
    f (A.dyadicSegment exponent numerator bound left right) =
      (UnitDyadic.natDivPowSegmentTerm exponent numerator bound
        (.variable 0) (.variable 1)).eval ![f left, f right] := by
  rw [RawUnitBallSubstructure.dyadicSegment]
  rw [f.eval_map]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem map_dyadicSegment_val (f : RawUnitBallEmbedding A F)
    (exponent numerator : ℕ) (bound : numerator ≤ 2 ^ exponent)
    (left right : A.Space) :
    (f (A.dyadicSegment exponent numerator bound left right)).1 =
      ((numerator : ℝ) / (2 : ℝ) ^ exponent) • (f left).1 +
        (1 - (numerator : ℝ) / (2 : ℝ) ^ exponent) •
          (f right).1 := by
  rw [f.map_dyadicSegment]
  simpa using UnitDyadic.natDivPowSegmentTerm_eval_val exponent numerator
    bound (.variable 0) (.variable 1) ![f left, f right]

/-- The ambient affine segment between the two target points. -/
def targetSegment (f : RawUnitBallEmbedding A F) (left right : A.Space)
    (coefficient : Set.Icc (0 : ℝ) 1) : ClosedUnitBall F :=
  ⟨coefficient.1 • (f left).1 +
      (1 - coefficient.1) • (f right).1, by
    calc
      ‖coefficient.1 • (f left).1 +
          (1 - coefficient.1) • (f right).1‖ ≤
          ‖coefficient.1 • (f left).1‖ +
            ‖(1 - coefficient.1) • (f right).1‖ := norm_add_le _ _
      _ = coefficient.1 * ‖(f left).1‖ +
          (1 - coefficient.1) * ‖(f right).1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg coefficient.2.1,
          abs_of_nonneg (sub_nonneg.2 coefficient.2.2)]
      _ ≤ coefficient.1 * 1 + (1 - coefficient.1) * 1 := by
        gcongr
        · exact coefficient.2.1
        · exact (f left).2
        · exact sub_nonneg.2 coefficient.2.2
        · exact (f right).2
      _ = 1 := by ring⟩

@[simp]
theorem targetSegment_val (f : RawUnitBallEmbedding A F)
    (left right : A.Space) (coefficient : Set.Icc (0 : ℝ) 1) :
    (f.targetSegment left right coefficient).1 =
      coefficient.1 • (f left).1 +
        (1 - coefficient.1) • (f right).1 := rfl

theorem targetSegment_continuous (f : RawUnitBallEmbedding A F)
    (left right : A.Space) :
    Continuous (f.targetSegment left right) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun coefficient : Set.Icc (0 : ℝ) 1 ↦
      (1 / 2 : ℝ) •
        (coefficient.1 • (f left).1 +
          (1 - coefficient.1) • (f right).1)) := by
    fun_prop
  convert h using 1

/-- A primitive raw embedding preserves every real convex combination.
This is first proved for dyadic coefficients by term naturality and then
extended across the unit interval by density and continuity. -/
theorem map_segment (f : RawUnitBallEmbedding A F)
    (left right : A.Space) (coefficient : Set.Icc (0 : ℝ) 1) :
    f (A.segment left right coefficient) =
      f.targetSegment left right coefficient := by
  let sourceMap : Set.Icc (0 : ℝ) 1 → ClosedUnitBall F :=
    fun c ↦ f (A.segment left right c)
  let targetMap : Set.Icc (0 : ℝ) 1 → ClosedUnitBall F :=
    f.targetSegment left right
  have sourceContinuous : Continuous sourceMap :=
    f.continuous.comp (A.segment_continuous left right)
  have targetContinuous : Continuous targetMap :=
    f.targetSegment_continuous left right
  have mapsEqual : sourceMap = targetMap :=
    (UnitDyadic.dense_unitIntervalValues).denseRange_val.equalizer
      sourceContinuous targetContinuous (by
        funext dyadic
        rcases dyadic.2 with ⟨exponent, numerator, bound, coefficientEq⟩
        have sourceEq :
            A.segment left right dyadic.1 =
              A.dyadicSegment exponent numerator bound left right := by
          apply Subtype.ext
          apply Subtype.ext
          rw [A.segment_val, A.dyadicSegment_val, coefficientEq]
        apply Subtype.ext
        change (f (A.segment left right dyadic.1)).1 =
          (f.targetSegment left right dyadic.1).1
        rw [sourceEq, f.map_dyadicSegment_val, targetSegment_val,
          coefficientEq])
  exact congrFun mapsEqual coefficient

/-- Raw embeddings preserve finite centers of mass with nonnegative weights.
The induction reduces an inserted point and the previous center of mass to
the binary real-segment theorem. -/
theorem map_centerMass {I : Type w} (f : RawUnitBallEmbedding A F)
    (indices : Finset I) (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (sumPositive : 0 < ∑ i ∈ indices, weights i) :
    (f (A.centerMassPoint indices weights points weightsNonnegative
      sumPositive)).1 =
      indices.centerMass weights (fun i ↦ (f (points i)).1) := by
  classical
  induction indices using Finset.induction with
  | empty => simp at sumPositive
  | @insert i indices hi induction =>
      have restNonnegative : ∀ j ∈ indices, 0 ≤ weights j :=
        fun j hj ↦ weightsNonnegative j (Finset.mem_insert_of_mem hj)
      have iNonnegative : 0 ≤ weights i :=
        weightsNonnegative i (Finset.mem_insert_self i indices)
      have totalPositive :
          0 < weights i + ∑ j ∈ indices, weights j := by
        simpa only [Finset.sum_insert hi] using sumPositive
      by_cases restSumZero : ∑ j ∈ indices, weights j = 0
      · have iPositive : 0 < weights i := by linarith
        have restWeightsZero : ∀ j ∈ indices, weights j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg restNonnegative).mp restSumZero
        have sourceRestZero :
            ∑ j ∈ indices, weights j • (points j).1.1 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [restWeightsZero j hj]
        have targetRestZero :
            ∑ j ∈ indices, weights j • (f (points j)).1 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [restWeightsZero j hj]
        have sourceEq :
            A.centerMassPoint (insert i indices) weights points
                weightsNonnegative sumPositive = points i := by
          apply Subtype.ext
          apply Subtype.ext
          rw [A.centerMassPoint_val]
          simp [Finset.centerMass, Finset.sum_insert hi, restSumZero,
            sourceRestZero, ne_of_gt iPositive]
        rw [sourceEq]
        simp [Finset.centerMass, Finset.sum_insert hi, restSumZero,
          targetRestZero, ne_of_gt iPositive]
      · have restSumPositive : 0 < ∑ j ∈ indices, weights j :=
          lt_of_le_of_ne (Finset.sum_nonneg restNonnegative)
            (Ne.symm restSumZero)
        let coefficient : Set.Icc (0 : ℝ) 1 :=
          ⟨weights i / (weights i + ∑ j ∈ indices, weights j),
            div_nonneg iNonnegative totalPositive.le,
            (div_le_one totalPositive).2
              (le_add_of_nonneg_right restSumPositive.le)⟩
        let restPoint : A.Space :=
          A.centerMassPoint indices weights points restNonnegative
            restSumPositive
        have oneSubCoefficient :
            1 - coefficient.1 =
              (∑ j ∈ indices, weights j) /
                (weights i + ∑ j ∈ indices, weights j) := by
          dsimp [coefficient]
          field_simp
          ring
        have sourceEq :
            A.centerMassPoint (insert i indices) weights points
                weightsNonnegative sumPositive =
              A.segment (points i) restPoint coefficient := by
          apply Subtype.ext
          apply Subtype.ext
          rw [A.centerMassPoint_val, A.segment_val,
            Finset.centerMass_insert _ _ _ hi restSumZero,
            A.centerMassPoint_val, oneSubCoefficient]
        rw [sourceEq]
        have segmentMap := f.map_segment (points i) restPoint coefficient
        have segmentMapVal := congrArg Subtype.val segmentMap
        rw [f.targetSegment_val] at segmentMapVal
        rw [segmentMapVal, induction restNonnegative restSumPositive,
          oneSubCoefficient]
        rw [Finset.centerMass_insert _ _ _ hi restSumZero]

/-- In particular, raw embeddings preserve every finite convex
combination. -/
theorem map_convexCombination {I : Type w}
    (f : RawUnitBallEmbedding A F) (indices : Finset I)
    (weights : I → ℝ) (points : I → A.Space)
    (weightsNonnegative : ∀ i ∈ indices, 0 ≤ weights i)
    (weightsSum : ∑ i ∈ indices, weights i = 1) :
    (f (A.convexCombinationPoint indices weights points weightsNonnegative
      weightsSum)).1 =
      ∑ i ∈ indices, weights i • (f (points i)).1 := by
  rw [RawUnitBallSubstructure.convexCombinationPoint,
    f.map_centerMass, Finset.centerMass_eq_of_sum_1 indices
      (fun i ↦ (f (points i)).1) weightsSum]

/-- The ambient value represented by a finitely supported formal linear
combination of raw points. -/
def ambientLinearCombination (A : RawUnitBallSubstructure E) :
    (A.Space →₀ ℝ) →ₗ[ℝ] E :=
  Finsupp.linearCombination ℝ (fun point ↦ point.1.1)

/-- The corresponding finite linear combination of target values.  Its
factorization through the ambient span is the algebraic extension problem. -/
def targetLinearCombination (f : RawUnitBallEmbedding A F) :
    (A.Space →₀ ℝ) →ₗ[ℝ] F :=
  Finsupp.linearCombination ℝ (fun point ↦ (f point).1)

theorem range_ambientLinearCombination
    (A : RawUnitBallSubstructure E) :
    LinearMap.range (ambientLinearCombination A) = A.linearSpan := by
  rw [ambientLinearCombination, Finsupp.range_linearCombination,
    ← A.valueSet_eq_range]
  rfl

theorem abs_smul_map_signedPoint_val (f : RawUnitBallEmbedding A F)
    (coefficient : ℝ) (point : A.Space) :
    |coefficient| • (f (A.signedPoint coefficient point)).1 =
      coefficient • (f point).1 := by
  by_cases h : 0 ≤ coefficient
  · simp [RawUnitBallSubstructure.signedPoint, h, abs_of_nonneg h]
  · have hlt : coefficient < 0 := lt_of_not_ge h
    simp [RawUnitBallSubstructure.signedPoint, h, abs_of_neg hlt]

/-- Total absolute mass of a finitely supported coefficient family. -/
def coefficientMass (coefficients : A.Space →₀ ℝ) : ℝ :=
  ∑ point ∈ coefficients.support, |coefficients point|

theorem coefficientMass_nonneg (coefficients : A.Space →₀ ℝ) :
    0 ≤ coefficientMass coefficients :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem coefficientMass_eq_zero_iff (coefficients : A.Space →₀ ℝ) :
    coefficientMass coefficients = 0 ↔ coefficients = 0 := by
  classical
  constructor
  · intro massZero
    have weightsZero :
        ∀ point ∈ coefficients.support, |coefficients point| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun point _ ↦ abs_nonneg (coefficients point))).mp massZero
    ext point
    by_cases pointMem : point ∈ coefficients.support
    · exact abs_eq_zero.mp (weightsZero point pointMem)
    · exact Finsupp.notMem_support_iff.mp pointMem
  · rintro rfl
    simp [coefficientMass]

/-- The raw point represented by the normalized center of mass of a
nonzero signed coefficient family. -/
noncomputable def normalizedLinearCombinationPoint
    (A : RawUnitBallSubstructure E) (coefficients : A.Space →₀ ℝ)
    (massPositive : 0 < coefficientMass coefficients) : A.Space :=
  A.centerMassPoint coefficients.support
    (fun point ↦ |coefficients point|)
    (fun point ↦ A.signedPoint (coefficients point) point)
    (fun point _ ↦ abs_nonneg (coefficients point)) massPositive

@[simp] theorem normalizedLinearCombinationPoint_val
    (A : RawUnitBallSubstructure E) (coefficients : A.Space →₀ ℝ)
    (massPositive : 0 < coefficientMass coefficients) :
    (normalizedLinearCombinationPoint A coefficients massPositive).1.1 =
      (coefficientMass coefficients)⁻¹ •
        ambientLinearCombination A coefficients := by
  rw [normalizedLinearCombinationPoint, A.centerMassPoint_val]
  simp only [Finset.centerMass]
  rw [Finset.sum_congr rfl (fun point _ ↦
    A.abs_smul_signedPoint_val (coefficients point) point)]
  rfl

@[simp] theorem map_normalizedLinearCombinationPoint_val
    (f : RawUnitBallEmbedding A F) (coefficients : A.Space →₀ ℝ)
    (massPositive : 0 < coefficientMass coefficients) :
    (f (normalizedLinearCombinationPoint A coefficients massPositive)).1 =
      (coefficientMass coefficients)⁻¹ •
        f.targetLinearCombination coefficients := by
  rw [normalizedLinearCombinationPoint, f.map_centerMass]
  simp only [Finset.centerMass]
  rw [Finset.sum_congr rfl (fun point _ ↦
    f.abs_smul_map_signedPoint_val (coefficients point) point)]
  rfl

/-- Every finite real linear relation among raw ambient values is also a
relation among their images.  Absolute values turn the coefficients into
nonnegative weights, while `signedPoint` carries their signs; preservation
of centers of mass then proves the claim. -/
theorem map_linearCombination_eq_zero
    (f : RawUnitBallEmbedding A F) (coefficients : A.Space →₀ ℝ)
    (sourceZero : ambientLinearCombination A coefficients = 0) :
    f.targetLinearCombination coefficients = 0 := by
  by_cases coefficientsZero : coefficients = 0
  · simp [coefficientsZero]
  · have massPositive : 0 < coefficientMass coefficients :=
      lt_of_le_of_ne (coefficientMass_nonneg coefficients)
        (Ne.symm ((coefficientMass_eq_zero_iff coefficients).not.mpr
          coefficientsZero))
    let normalizedPoint :=
      normalizedLinearCombinationPoint A coefficients massPositive
    have normalizedPointZero : normalizedPoint = A.zero := by
      apply Subtype.ext
      apply Subtype.ext
      change
        (normalizedLinearCombinationPoint A coefficients massPositive).1.1 = 0
      rw [normalizedLinearCombinationPoint_val, sourceZero, smul_zero]
    have mapped :=
      f.map_normalizedLinearCombinationPoint_val coefficients massPositive
    change (f normalizedPoint).1 =
      (coefficientMass coefficients)⁻¹ •
        f.targetLinearCombination coefficients at mapped
    rw [normalizedPointZero, f.map_zero] at mapped
    exact (smul_eq_zero.mp mapped.symm).resolve_left
      (inv_ne_zero (ne_of_gt massPositive))

theorem ker_ambientLinearCombination_le_ker_targetLinearCombination
    (f : RawUnitBallEmbedding A F) :
    LinearMap.ker (ambientLinearCombination A) ≤
      LinearMap.ker f.targetLinearCombination := by
  intro coefficients sourceMem
  exact f.map_linearCombination_eq_zero coefficients sourceMem

/-- The algebraic linear extension obtained by quotienting finite formal
linear combinations by the relations among their ambient values. -/
noncomputable def spanLinearMap (f : RawUnitBallEmbedding A F) :
    A.linearSpan →ₗ[ℝ] F :=
  let source := ambientLinearCombination A
  let target := f.targetLinearCombination
  let sourceRangeEquiv : A.linearSpan ≃ₗ[ℝ] LinearMap.range source :=
    LinearEquiv.ofEq A.linearSpan (LinearMap.range source)
      (range_ambientLinearCombination A).symm
  ((LinearMap.ker source).liftQ target
      f.ker_ambientLinearCombination_le_ker_targetLinearCombination).comp
    (source.quotKerEquivRange.symm.toLinearMap.comp
      sourceRangeEquiv.toLinearMap)

theorem spanLinearMap_apply_rawPoint (f : RawUnitBallEmbedding A F)
    (point : A.Space) :
    f.spanLinearMap
        ⟨point.1.1, A.valueSet_subset_linearSpan ⟨point.1, point.2, rfl⟩⟩ =
      (f point).1 := by
  let coefficient : A.Space →₀ ℝ := Finsupp.single point 1
  have sourceEq : ambientLinearCombination A coefficient = point.1.1 := by
    simp [coefficient, ambientLinearCombination]
  have targetEq : f.targetLinearCombination coefficient = (f point).1 := by
    simp [coefficient, targetLinearCombination]
  let rangePoint : LinearMap.range (ambientLinearCombination A) :=
    ⟨point.1.1, by
      rw [range_ambientLinearCombination A]
      exact A.valueSet_subset_linearSpan ⟨point.1, point.2, rfl⟩⟩
  change (LinearMap.ker (ambientLinearCombination A)).liftQ
      f.targetLinearCombination
        f.ker_ambientLinearCombination_le_ker_targetLinearCombination
      ((ambientLinearCombination A).quotKerEquivRange.symm rangePoint) =
        (f point).1
  have rangePointEq : rangePoint =
      ⟨ambientLinearCombination A coefficient, ⟨coefficient, rfl⟩⟩ := by
    apply Subtype.ext
    exact sourceEq.symm
  rw [rangePointEq,
    LinearMap.quotKerEquivRange_symm_apply_image]
  change f.targetLinearCombination coefficient = (f point).1
  exact targetEq

/-- Every nonzero point of the algebraic span has a positive scalar multiple
represented by an actual raw carrier point. -/
theorem exists_positive_smul_eq_rawPoint
    (A : RawUnitBallSubstructure E) (point : A.linearSpan)
    (pointNonzero : point ≠ 0) :
    ∃ scale : ℝ, 0 < scale ∧
      ∃ rawPoint : A.Space, rawPoint.1.1 = scale • point.1 := by
  have pointRange : point.1 ∈
      LinearMap.range (ambientLinearCombination A) := by
    rw [range_ambientLinearCombination A]
    exact point.2
  rcases pointRange with ⟨coefficients, coefficientsEq⟩
  have coefficientsNonzero : coefficients ≠ 0 := by
    intro coefficientsZero
    apply pointNonzero
    apply Subtype.ext
    simpa [coefficientsZero] using coefficientsEq.symm
  have massPositive : 0 < coefficientMass coefficients :=
    lt_of_le_of_ne (coefficientMass_nonneg coefficients)
      (Ne.symm ((coefficientMass_eq_zero_iff coefficients).not.mpr
        coefficientsNonzero))
  refine ⟨(coefficientMass coefficients)⁻¹,
    inv_pos.mpr massPositive, normalizedLinearCombinationPoint A coefficients
      massPositive, ?_⟩
  rw [normalizedLinearCombinationPoint_val, coefficientsEq]

/-- The real span of the raw carrier is closed under the ambient lattice
absolute value. -/
theorem latticeAbs_mem_linearSpan (A : RawUnitBallSubstructure E)
    (point : E) (pointMem : point ∈ A.linearSpan) :
    |point| ∈ A.linearSpan := by
  by_cases pointZero : point = 0
  · simp [pointZero]
  · let spanPoint : A.linearSpan := ⟨point, pointMem⟩
    have spanPointNonzero : spanPoint ≠ 0 := by
      intro h
      exact pointZero (congrArg Subtype.val h)
    rcases exists_positive_smul_eq_rawPoint A spanPoint spanPointNonzero with
      ⟨scale, scalePositive, rawPoint, rawPointEq⟩
    have rawAbsMem : |rawPoint.1.1| ∈ A.linearSpan := by
      exact A.valueSet_subset_linearSpan
        ⟨(A.latticeAbs rawPoint).1, (A.latticeAbs rawPoint).2, rfl⟩
    have scaledAbsMem : scale • |point| ∈ A.linearSpan := by
      rw [← latticeAbs_smul_of_nonneg scale scalePositive.le, ← rawPointEq]
      exact rawAbsMem
    have rescaledAbsMem := A.linearSpan.smul_mem scale⁻¹ scaledAbsMem
    simpa [smul_smul, ne_of_gt scalePositive] using rescaledAbsMem

/-- Ambient lattice absolute value, restricted to the algebraic span. -/
def spanLatticeAbs (A : RawUnitBallSubstructure E)
    (point : A.linearSpan) : A.linearSpan :=
  ⟨|point.1|, latticeAbs_mem_linearSpan A point.1 point.2⟩

@[simp] theorem spanLatticeAbs_val (A : RawUnitBallSubstructure E)
    (point : A.linearSpan) :
    (spanLatticeAbs A point).1 = |point.1| := rfl

/-- The algebraic extension preserves the norm on the entire real span. -/
theorem spanLinearMap_norm (f : RawUnitBallEmbedding A F)
    (point : A.linearSpan) :
    ‖f.spanLinearMap point‖ = ‖point‖ := by
  by_cases pointZero : point = 0
  · simp [pointZero]
  · rcases exists_positive_smul_eq_rawPoint A point pointZero with
      ⟨scale, scalePositive, rawPoint, rawPointEq⟩
    let rawSpanPoint : A.linearSpan :=
      ⟨rawPoint.1.1,
        A.valueSet_subset_linearSpan ⟨rawPoint.1, rawPoint.2, rfl⟩⟩
    have rawSpanPointEq : rawSpanPoint = scale • point := by
      apply Subtype.ext
      exact rawPointEq
    have mapScaled :
        f.spanLinearMap (scale • point) = (f rawPoint).1 := by
      rw [← rawSpanPointEq]
      exact f.spanLinearMap_apply_rawPoint rawPoint
    have rawNorm : ‖(f rawPoint).1‖ = ‖rawPoint.1.1‖ := by
      simpa only [ClosedUnitBall.normPredicate] using
        f.map_normPredicate rawPoint
    have scaledNorm :
        ‖scale • f.spanLinearMap point‖ = ‖scale • point‖ := by
      calc
        _ = ‖(f rawPoint).1‖ := by
          rw [← f.spanLinearMap.map_smul, mapScaled]
        _ = ‖rawPoint.1.1‖ := rawNorm
        _ = ‖scale • point.1‖ := by rw [rawPointEq]
        _ = ‖scale • point‖ := rfl
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos scalePositive] at scaledNorm
    exact mul_left_cancel₀ (ne_of_gt scalePositive) scaledNorm

/-- The norm-preserving algebraic extension, before passage to the closure
of the real span. -/
noncomputable def spanLinearIsometry (f : RawUnitBallEmbedding A F) :
    A.linearSpan →ₗᵢ[ℝ] F where
  toLinearMap := f.spanLinearMap
  norm_map' := f.spanLinearMap_norm

@[simp] theorem spanLinearIsometry_apply (f : RawUnitBallEmbedding A F)
    (point : A.linearSpan) :
    f.spanLinearIsometry point = f.spanLinearMap point := rfl

/-- The algebraic extension commutes with the ambient lattice absolute
value on the real span. -/
theorem spanLinearMap_latticeAbs (f : RawUnitBallEmbedding A F)
    (point : A.linearSpan) :
    f.spanLinearMap (spanLatticeAbs A point) =
      |f.spanLinearMap point| := by
  by_cases pointZero : point = 0
  · subst point
    have absZero : spanLatticeAbs A (0 : A.linearSpan) = 0 := by
      apply Subtype.ext
      simp
    rw [absZero]
    simp
  · rcases exists_positive_smul_eq_rawPoint A point pointZero with
      ⟨scale, scalePositive, rawPoint, rawPointEq⟩
    let rawSpanPoint : A.linearSpan :=
      ⟨rawPoint.1.1,
        A.valueSet_subset_linearSpan ⟨rawPoint.1, rawPoint.2, rfl⟩⟩
    have rawSpanPointEq : rawSpanPoint = scale • point := by
      apply Subtype.ext
      exact rawPointEq
    let rawAbsSpanPoint : A.linearSpan :=
      ⟨(A.latticeAbs rawPoint).1.1,
        A.valueSet_subset_linearSpan
          ⟨(A.latticeAbs rawPoint).1, (A.latticeAbs rawPoint).2, rfl⟩⟩
    have rawAbsSpanPointEq :
        rawAbsSpanPoint = scale • spanLatticeAbs A point := by
      apply Subtype.ext
      change |rawPoint.1.1| = scale • |point.1|
      rw [rawPointEq,
        latticeAbs_smul_of_nonneg scale scalePositive.le]
    have mapRawPoint :
        f.spanLinearMap (scale • point) = (f rawPoint).1 := by
      rw [← rawSpanPointEq]
      exact f.spanLinearMap_apply_rawPoint rawPoint
    have mapRawAbsPoint :
        f.spanLinearMap (scale • spanLatticeAbs A point) =
          (f (A.latticeAbs rawPoint)).1 := by
      rw [← rawAbsSpanPointEq]
      exact f.spanLinearMap_apply_rawPoint (A.latticeAbs rawPoint)
    have rawMapAbs :
        (f (A.latticeAbs rawPoint)).1 = |(f rawPoint).1| := by
      exact congrArg Subtype.val (f.map_latticeAbs rawPoint)
    have scaledEq :
        scale • f.spanLinearMap (spanLatticeAbs A point) =
          scale • |f.spanLinearMap point| := by
      calc
        _ = f.spanLinearMap (scale • spanLatticeAbs A point) := by
          rw [f.spanLinearMap.map_smul]
        _ = (f (A.latticeAbs rawPoint)).1 := mapRawAbsPoint
        _ = |(f rawPoint).1| := rawMapAbs
        _ = |f.spanLinearMap (scale • point)| := by
          rw [mapRawPoint]
        _ = |scale • f.spanLinearMap point| := by
          rw [f.spanLinearMap.map_smul]
        _ = scale • |f.spanLinearMap point| := by
          rw [latticeAbs_smul_of_nonneg scale scalePositive.le]
    have rescaledEq := congrArg (fun value : F ↦ scale⁻¹ • value) scaledEq
    simpa [smul_smul, ne_of_gt scalePositive] using rescaledEq

theorem spanLinearIsometry_latticeAbs (f : RawUnitBallEmbedding A F)
    (point : A.linearSpan) :
    f.spanLinearIsometry (spanLatticeAbs A point) =
      |f.spanLinearIsometry point| :=
  f.spanLinearMap_latticeAbs point

/-- The closure of the algebraic span, packaged as a closed Banach
sublattice.  Continuity of lattice absolute value carries the span's
absolute-value closure to its norm closure. -/
def linearSpanClosure (A : RawUnitBallSubstructure E) :
    ClosedBanachSublattice E where
  toClosedSubmodule := A.linearSpan.closure
  latticeAbs_mem' := by
    intro point pointMem
    have imageMem : |point| ∈
        (fun value : E ↦ |value|) '' closure (A.linearSpan : Set E) :=
      ⟨point, pointMem, rfl⟩
    have closureImageMem :=
      image_closure_subset_closure_image
        lipschitzWith_latticeAbs.continuous imageMem
    exact closure_mono (by
      rintro _ ⟨value, valueMem, rfl⟩
      exact latticeAbs_mem_linearSpan A value valueMem) closureImageMem

/-- The generated closed Banach sublattice is exactly the norm closure of
the raw carrier's algebraic real span. -/
theorem linearSpanClosure_eq_generatedSublattice
    (A : RawUnitBallSubstructure E) :
    linearSpanClosure A = A.generatedSublattice := by
  apply le_antisymm
  · exact Submodule.closure_le.mpr A.linearSpan_le_generatedSublattice
  · exact ClosedBanachSublattice.generated_minimal (linearSpanClosure A)
      (fun _ pointMem ↦ subset_closure
        (A.valueSet_subset_linearSpan pointMem))

theorem closure_linearSpan_eq_generatedSublattice
    (A : RawUnitBallSubstructure E) :
    closure (A.linearSpan : Set E) =
      (A.generatedSublattice : Set E) := by
  have equality := congrArg
    (fun S : ClosedBanachSublattice E ↦ (S : Set E))
    (linearSpanClosure_eq_generatedSublattice A)
  exact equality

/-- Canonical isometric inclusion of the algebraic span into the generated
closed Banach sublattice. -/
def spanInclusion (A : RawUnitBallSubstructure E) :
    A.linearSpan →ₗᵢ[ℝ] A.generatedSublattice.Space where
  toLinearMap := Submodule.inclusion A.linearSpan_le_generatedSublattice
  norm_map' := fun _ ↦ rfl

@[simp] theorem spanInclusion_apply (A : RawUnitBallSubstructure E)
    (point : A.linearSpan) :
    (spanInclusion A point).1 = point.1 := rfl

theorem denseRange_spanInclusion (A : RawUnitBallSubstructure E) :
    DenseRange (spanInclusion A) := by
  change DenseRange (Set.inclusion A.linearSpan_le_generatedSublattice)
  apply (denseRange_inclusion_iff A.linearSpan_le_generatedSublattice).2
  intro point pointMem
  rw [closure_linearSpan_eq_generatedSublattice A]
  exact pointMem

/-- The continuous real-linear extension from the algebraic span to the
generated closed Banach sublattice. -/
noncomputable def generatedLinearExtension (f : RawUnitBallEmbedding A F) :
    A.generatedSublattice.Space →L[ℝ] F :=
  f.spanLinearMap.extendOfNorm (spanInclusion A).toLinearMap

@[simp] theorem generatedLinearExtension_apply_span
    (f : RawUnitBallEmbedding A F) (point : A.linearSpan) :
    f.generatedLinearExtension (spanInclusion A point) =
      f.spanLinearIsometry point := by
  apply LinearMap.extendOfNorm_eq (denseRange_spanInclusion A)
  exact ⟨1, fun spanPoint ↦ by
    rw [one_mul, f.spanLinearMap_norm]
    rfl⟩

theorem generatedLinearExtension_norm (f : RawUnitBallEmbedding A F)
    (point : A.generatedSublattice.Space) :
    ‖f.generatedLinearExtension point‖ = ‖point‖ := by
  refine (denseRange_spanInclusion A).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) point
  rintro _ ⟨spanPoint, rfl⟩
  rw [generatedLinearExtension_apply_span]
  exact f.spanLinearMap_norm spanPoint

/-- The norm-preserving continuous linear extension to the generated closed
Banach sublattice. -/
noncomputable def generatedLinearIsometry (f : RawUnitBallEmbedding A F) :
    A.generatedSublattice.Space →ₗᵢ[ℝ] F where
  toLinearMap := f.generatedLinearExtension.toLinearMap
  norm_map' := f.generatedLinearExtension_norm

@[simp] theorem generatedLinearIsometry_apply
    (f : RawUnitBallEmbedding A F)
    (point : A.generatedSublattice.Space) :
    f.generatedLinearIsometry point = f.generatedLinearExtension point := rfl

/-- Lattice absolute-value preservation passes from the dense algebraic span
to the generated closed Banach sublattice by continuity. -/
theorem generatedLinearExtension_latticeAbs
    (f : RawUnitBallEmbedding A F)
    (point : A.generatedSublattice.Space) :
    f.generatedLinearExtension |point| =
      |f.generatedLinearExtension point| := by
  refine (denseRange_spanInclusion A).induction ?_
    (isClosed_eq
      (f.generatedLinearExtension.continuous.comp
        lipschitzWith_latticeAbs.continuous)
      (lipschitzWith_latticeAbs.continuous.comp
        f.generatedLinearExtension.continuous)) point
  rintro _ ⟨spanPoint, rfl⟩
  have inclusionAbs :
      spanInclusion A (spanLatticeAbs A spanPoint) =
        |spanInclusion A spanPoint| := by
    apply Subtype.ext
    rfl
  rw [← inclusionAbs, generatedLinearExtension_apply_span,
    generatedLinearExtension_apply_span]
  exact f.spanLinearIsometry_latticeAbs spanPoint

/-- The unique lattice-isometric extension of a primitive raw embedding to
the closed Banach sublattice generated by its carrier. -/
noncomputable def generatedLatticeLinearIsometry
    (f : RawUnitBallEmbedding A F) :
    LatticeLinearIsometry A.generatedSublattice.Space F where
  toLinearIsometry := f.generatedLinearIsometry
  map_latticeAbs' := f.generatedLinearExtension_latticeAbs

@[simp] theorem generatedLatticeLinearIsometry_apply_rawPoint
    (f : RawUnitBallEmbedding A F) (point : A.Space) :
    f.generatedLatticeLinearIsometry (A.generatedPoint point) =
      (f point).1 := by
  let spanPoint : A.linearSpan :=
    ⟨point.1.1, A.valueSet_subset_linearSpan ⟨point.1, point.2, rfl⟩⟩
  have inclusionEq :
      spanInclusion A spanPoint = A.generatedPoint point := by
    apply Subtype.ext
    rfl
  rw [← inclusionEq]
  change f.generatedLinearExtension (spanInclusion A spanPoint) = (f point).1
  rw [generatedLinearExtension_apply_span]
  exact f.spanLinearMap_apply_rawPoint point

/-- A continuous linear map on the generated closed sublattice is determined
by its values on the raw carrier. -/
theorem generatedLinearExtension_unique (f : RawUnitBallEmbedding A F)
    (extension : A.generatedSublattice.Space →L[ℝ] F)
    (agreesOnRaw : ∀ point : A.Space,
      extension (A.generatedPoint point) = (f point).1) :
    extension = f.generatedLinearExtension := by
  let restricted : A.linearSpan →ₗ[ℝ] F :=
    extension.toLinearMap.comp (spanInclusion A).toLinearMap
  have restrictedEq : restricted = f.spanLinearMap :=
    (Submodule.linearMap_eq_iff_of_eq_span restricted f.spanLinearMap rfl).2
      (by
        rintro ⟨_, ⟨unitPoint, unitPointMem, rfl⟩⟩
        let rawPoint : A.Space := ⟨unitPoint, unitPointMem⟩
        let spanPoint : A.linearSpan :=
          ⟨rawPoint.1.1,
            A.valueSet_subset_linearSpan
              ⟨rawPoint.1, rawPoint.2, rfl⟩⟩
        change extension (spanInclusion A spanPoint) =
          f.spanLinearMap spanPoint
        have inclusionEq :
            spanInclusion A spanPoint = A.generatedPoint rawPoint := by
          apply Subtype.ext
          rfl
        rw [inclusionEq, agreesOnRaw]
        exact (f.spanLinearMap_apply_rawPoint rawPoint).symm)
  apply ContinuousLinearMap.ext
  intro point
  refine (denseRange_spanInclusion A).induction ?_
    (isClosed_eq extension.continuous
      f.generatedLinearExtension.continuous) point
  rintro _ ⟨spanPoint, rfl⟩
  have equality := LinearMap.congr_fun restrictedEq spanPoint
  change extension (spanInclusion A spanPoint) =
    f.generatedLinearExtension (spanInclusion A spanPoint)
  rw [generatedLinearExtension_apply_span]
  exact equality

/-- The canonical raw embedding into the unit ball of the generated closed
Banach sublattice. -/
def generatedInclusion (A : RawUnitBallSubstructure E) :
    RawUnitBallEmbedding A A.generatedSublattice.Space where
  toFun := A.generatedUnitBallMap
  map_zero' := by apply Subtype.ext; rfl
  map_neg' := by intro point; apply Subtype.ext; rfl
  map_midpoint' := by intro left right; apply Subtype.ext; rfl
  map_latticeAbs' := by intro point; apply Subtype.ext; rfl
  map_normPredicate' := by intro point; rfl

end RawUnitBallEmbedding

end

end GurarijBanachLattice
