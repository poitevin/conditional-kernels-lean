import GurarijBanachLattice.ModelTheory.ExternalQuantitativeTheory
import GurarijBanachLattice.Foundations.DyadicTerm

/-!
# A proper subball satisfying the finite-universal theory

The subball of the real unit ball of radius one half is a substructure.
Its boundary point will witness failure of fullness in ExternalFullness.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- A bounded-language embedding between external structures.  It preserves
the metric and every primitive symbol but need not be surjective. -/
structure LanguageEmbedding (source : ExternalStructure.{u})
    (target : ExternalStructure.{v}) where
  toFun : source.Carrier → target.Carrier
  dist_eq : ∀ left right,
    dist (toFun left) (toFun right) = dist left right
  map_zero : toFun source.zero = target.zero
  map_neg : ∀ point, toFun (source.neg point) = target.neg (toFun point)
  map_midpoint : ∀ left right,
    toFun (source.midpoint left right) =
      target.midpoint (toFun left) (toFun right)
  map_latticeAbs : ∀ point,
    toFun (source.latticeAbs point) = target.latticeAbs (toFun point)
  map_normPredicate : ∀ point,
    target.normPredicate (toFun point) = source.normPredicate point

namespace LanguageEmbedding

variable {source : ExternalStructure.{u}} {target : ExternalStructure.{v}}

/-- External term evaluation commutes with a bounded-language embedding. -/
theorem evalTerm_map (embedding : LanguageEmbedding source target) {n : ℕ}
    (term : UnitBallTerm n) (assignment : Fin n → source.Carrier) :
    embedding.toFun (source.evalTerm term assignment) =
      target.evalTerm term
        (fun coordinate ↦ embedding.toFun (assignment coordinate)) := by
  induction term with
  | «variable» coordinate => rfl
  | zero => exact embedding.map_zero
  | neg child induction =>
      simp only [evalTerm]
      rw [embedding.map_neg, induction]
  | midpoint left right leftInduction rightInduction =>
      simp only [evalTerm]
      rw [embedding.map_midpoint, leftInduction, rightInduction]
  | latticeAbs child induction =>
      simp only [evalTerm]
      rw [embedding.map_latticeAbs, induction]

/-- Rational quantifier-free values are preserved by a bounded-language
embedding. -/
theorem evalQF_map (embedding : LanguageEmbedding source target) {n : ℕ}
    (formula : RationalQFFormula n)
    (assignment : Fin n → source.Carrier) :
    target.evalQF formula
        (fun coordinate ↦ embedding.toFun (assignment coordinate)) =
      source.evalQF formula assignment := by
  induction formula with
  | norm term =>
      simp only [evalQF]
      rw [← embedding.evalTerm_map, embedding.map_normPredicate]
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [evalQF]
      rw [leftInduction, rightInduction]

/-- Models of the finite-universal theory are inherited by external
bounded-language substructures. -/
theorem source_isModel_finiteUniversal
    (embedding : LanguageEmbedding source target)
    (targetTheory :
      target.IsModel finiteUniversalRealBanachLatticeTheory.{u}) :
    source.IsModel finiteUniversalRealBanachLatticeTheory.{u} := by
  intro sentence sentenceMem
  obtain ⟨arity, body, sentenceEq, sentenceValid⟩ := sentenceMem
  subst sentence
  have targetZero := targetTheory
    (RationalFormula.universalQFSentence body)
    ⟨arity, body, rfl, sentenceValid⟩
  rw [sentenceValue_universalQF] at targetZero ⊢
  apply le_antisymm
  · apply iSup_le
    intro assignment
    rw [← embedding.evalQF_map body assignment]
    exact (le_iSup
      (fun targetAssignment : Fin arity → target.Carrier ↦
        target.evalQF body targetAssignment)
      (fun coordinate ↦ embedding.toFun (assignment coordinate))).trans_eq
        targetZero
  · have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
      apply Subtype.ext
      simp [clampTruthValue]
    rw [clampZero_eq_bot]
    exact bot_le

end LanguageEmbedding

namespace ProperRadiusCounterexample

/-- The ambient one-dimensional real Banach lattice. -/
def bundledReal : Structure := Structure.ofRealBanachLattice ℝ

/-- Its external bounded-language presentation. -/
def ambient : ExternalStructure := ofBundled bundledReal

/-- Radius one quarter in the scaled metric, equivalently ambient norm at
most one half. -/
def radius : ℝ := 1 / 4

/-- The proper closed radius-one-half subball, expressed using the scaled
metric of the bounded language. -/
abbrev Carrier := Metric.closedBall ambient.zero radius

instance : CompleteSpace Carrier :=
  Metric.isClosed_closedBall.completeSpace_coe

/-- The ambient real unit ball models the finite-universal theory. -/
theorem ambient_isModel :
    ambient.IsModel finiteUniversalRealBanachLatticeTheory.{0} := by
  exact (isModel_ofBundled_iff bundledReal
    finiteUniversalRealBanachLatticeTheory.{0}).2
      bundledReal.isModel_finiteUniversalRealBanachLatticeTheory

/-- The distinguished zero belongs to the proper-radius carrier. -/
def zero : Carrier := ⟨ambient.zero, by
  change dist ambient.zero ambient.zero ≤ radius
  simp [radius]⟩

/-- Negation preserves the proper-radius carrier. -/
def neg (point : Carrier) : Carrier := ⟨ambient.neg point.1, by
  change dist (ambient.neg point.1) ambient.zero ≤ radius
  calc
    dist (ambient.neg point.1) ambient.zero =
        dist (ambient.neg point.1) (ambient.neg ambient.zero) := by
      rw [neg_zero ambient_isModel]
    _ = dist point.1 ambient.zero := ambient.neg_isometry.dist_eq _ _
    _ ≤ radius := point.2⟩

/-- Midpoint preserves the proper-radius carrier. -/
def midpoint (left right : Carrier) : Carrier :=
  ⟨ambient.midpoint left.1 right.1, by
    change dist (ambient.midpoint left.1 right.1) ambient.zero ≤ radius
    calc
      dist (ambient.midpoint left.1 right.1) ambient.zero =
          dist (ambient.midpoint left.1 right.1)
            (ambient.midpoint ambient.zero ambient.zero) := by
        rw [midpoint_self ambient_isModel]
      _ ≤ (dist left.1 ambient.zero + dist right.1 ambient.zero) / 2 :=
        ambient.midpoint_dist_le _ _ _ _
      _ ≤ radius := by
        have leftBound : dist left.1 ambient.zero ≤ radius := left.2
        have rightBound : dist right.1 ambient.zero ≤ radius := right.2
        linarith⟩

/-- Lattice absolute value preserves the proper-radius carrier. -/
def latticeAbs (point : Carrier) : Carrier :=
  ⟨ambient.latticeAbs point.1, by
    change dist (ambient.latticeAbs point.1) ambient.zero ≤ radius
    calc
      dist (ambient.latticeAbs point.1) ambient.zero =
          dist (ambient.latticeAbs point.1)
            (ambient.latticeAbs ambient.zero) := by
        rw [latticeAbs_zero ambient_isModel]
      _ ≤ 1 * dist point.1 ambient.zero :=
        ambient.latticeAbs_lipschitz.dist_le_mul point.1 ambient.zero
      _ ≤ radius := by
        have pointBound : dist point.1 ambient.zero ≤ radius := point.2
        simpa using pointBound⟩

/-- The proper-radius subball as an external bounded-language structure. -/
def properModel : ExternalStructure where
  Carrier := Carrier
  metricSpace := inferInstance
  completeSpace := inferInstance
  dist_le_one := fun left right ↦ ambient.dist_le_one left.1 right.1
  zero := zero
  neg := neg
  midpoint := midpoint
  latticeAbs := latticeAbs
  normPredicate := fun point ↦ ambient.normPredicate point.1
  neg_isometry := Isometry.of_dist_eq fun left right ↦
    ambient.neg_isometry.dist_eq left.1 right.1
  midpoint_dist_le := fun left₁ right₁ left₂ right₂ ↦
    ambient.midpoint_dist_le left₁.1 right₁.1 left₂.1 right₂.1
  latticeAbs_lipschitz := LipschitzWith.of_dist_le_mul fun left right ↦
    ambient.latticeAbs_lipschitz.dist_le_mul left.1 right.1
  normPredicate_dist_le := fun left right ↦
    ambient.normPredicate_dist_le left.1 right.1
  dist_eq_normPredicate_midpoint_neg := fun left right ↦
    ambient.dist_eq_normPredicate_midpoint_neg left.1 right.1

/-- Inclusion of the proper-radius structure into the ambient real unit
ball. -/
def inclusion : LanguageEmbedding properModel ambient where
  toFun := Subtype.val
  dist_eq := fun _ _ ↦ rfl
  map_zero := rfl
  map_neg := fun _ ↦ rfl
  map_midpoint := fun _ _ ↦ rfl
  map_latticeAbs := fun _ ↦ rfl
  map_normPredicate := fun _ ↦ rfl

/-- The proper-radius external structure still models every axiom of the
finite-universal theory. -/
theorem properModel_isModel :
    properModel.IsModel finiteUniversalRealBanachLatticeTheory.{0} :=
  inclusion.source_isModel_finiteUniversal ambient_isModel

/-- The positive endpoint of the proper-radius interval. -/
def boundaryPoint : properModel.Carrier := by
  let halfPoint : ambient.Carrier :=
    ⟨(1 / 2 : ℝ), by
      change ‖(1 / 2 : ℝ)‖ ≤ 1
      norm_num [Real.norm_eq_abs]⟩
  refine ⟨halfPoint, ?_⟩
  rw [Metric.mem_closedBall]
  have normDistance :=
    normPredicate_eq_two_mul_dist_zero ambient_isModel halfPoint
  have normValue : (ambient.normPredicate halfPoint : ℝ) = 1 / 2 := by
    change ‖(1 / 2 : ℝ)‖ = 1 / 2
    norm_num [Real.norm_eq_abs]
  rw [normValue] at normDistance
  unfold radius
  linarith

/-- The boundary point has external norm predicate exactly one half. -/
theorem normPredicate_boundaryPoint :
    (properModel.normPredicate boundaryPoint : ℝ) = 1 / 2 := by
  change ‖(1 / 2 : ℝ)‖ = 1 / 2
  norm_num [Real.norm_eq_abs]

/-- Every point in the proper-radius structure has norm predicate at most
one half. -/
theorem normPredicate_le_half (point : properModel.Carrier) :
    (properModel.normPredicate point : ℝ) ≤ 1 / 2 := by
  rw [normPredicate_eq_two_mul_dist_zero properModel_isModel]
  have radiusBound : dist point properModel.zero ≤ 1 / 4 := by
    change dist point.1 ambient.zero ≤ 1 / 4
    have pointBound : dist point.1 ambient.zero ≤ radius := point.2
    simpa only [radius] using pointBound
  linarith

end ProperRadiusCounterexample

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
