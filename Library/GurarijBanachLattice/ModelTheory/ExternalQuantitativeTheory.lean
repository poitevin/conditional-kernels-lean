import GurarijBanachLattice.ModelTheory.ExternalEquationalTheory

/-!
# Quantitative consequences of the finite-universal theory

The equational extraction of `ExternalEquationalTheory` is extended here to
arbitrary rational quantifier-free bodies that vanish in every bundled real
Banach lattice.  A rational formula for absolute discrepancy then transfers
exact equalities of formula values to every external model.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall

/-- A quantifier-free formula vanishes under every finite assignment in every
bundled real Banach lattice in the chosen universe. -/
def IsBundledUniversalQFZero {arity : ℕ}
    (body : RationalQFFormula arity) : Prop :=
  ∀ (model : Structure.{u}) (assignment : Fin arity → model.Ball),
    model.evalFormula body assignment = clampTruthValue 0

/-- Exact agreement of two quantifier-free formula values in every bundled
real Banach lattice. -/
def IsBundledQFIdentity {arity : ℕ}
    (left right : RationalQFFormula arity) : Prop :=
  ∀ (model : Structure.{u}) (assignment : Fin arity → model.Ball),
    model.evalFormula left assignment = model.evalFormula right assignment

/-- A rational quantifier-free formula whose value is the absolute
difference between the values of two formulas. -/
def qfEqualityFormula {arity : ℕ}
    (left right : RationalQFFormula arity) : RationalQFFormula arity :=
  .max (.affine₂ 0 1 (-1) left right)
    (.affine₂ 0 (-1) 1 left right)

namespace ExternalStructure

attribute [local instance] metricSpace completeSpace
attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

/-- Clipping the two directional differences of truth values and taking
their maximum gives their absolute difference. -/
theorem max_clamp_sub_eq_abs_sub (left right : TruthValue) :
    (maxTruthValue
      (clampTruthValue ((left : ℝ) - (right : ℝ)))
      (clampTruthValue ((right : ℝ) - (left : ℝ))) : ℝ) =
        |(left : ℝ) - (right : ℝ)| := by
  rcases le_total (left : ℝ) (right : ℝ) with
    left_le_right | right_le_left
  · have right_sub_left_nonnegative :
        0 ≤ (right : ℝ) - (left : ℝ) := sub_nonneg.mpr left_le_right
    have right_sub_left_le_one :
        (right : ℝ) - (left : ℝ) ≤ 1 := by
      linarith [left.property.1, right.property.2]
    change max (max 0 (min 1 ((left : ℝ) - right)))
        (max 0 (min 1 ((right : ℝ) - left))) = _
    rw [min_eq_right (by linarith : (left : ℝ) - right ≤ 1),
      max_eq_left (sub_nonpos.mpr left_le_right),
      min_eq_right right_sub_left_le_one,
      max_eq_right right_sub_left_nonnegative,
      max_eq_right right_sub_left_nonnegative,
      abs_of_nonpos (sub_nonpos.mpr left_le_right)]
    ring
  · have left_sub_right_nonnegative :
        0 ≤ (left : ℝ) - (right : ℝ) := sub_nonneg.mpr right_le_left
    have left_sub_right_le_one :
        (left : ℝ) - (right : ℝ) ≤ 1 := by
      linarith [right.property.1, left.property.2]
    change max (max 0 (min 1 ((left : ℝ) - right)))
        (max 0 (min 1 ((right : ℝ) - left))) = _
    rw [min_eq_right left_sub_right_le_one,
      max_eq_right left_sub_right_nonnegative,
      min_eq_right (by linarith : (right : ℝ) - left ≤ 1),
      max_eq_left (sub_nonpos.mpr right_le_left),
      max_eq_left left_sub_right_nonnegative,
      abs_of_nonneg left_sub_right_nonnegative]

/-- The external real value of `qfEqualityFormula` is the absolute
difference of its two input formula values. -/
theorem evalQF_qfEqualityFormula_val {model : ExternalStructure.{u}}
    {arity : ℕ} (left right : RationalQFFormula arity)
    (assignment : Fin arity → model.Carrier) :
    (model.evalQF (qfEqualityFormula left right) assignment : ℝ) =
      |(model.evalQF left assignment : ℝ) -
        (model.evalQF right assignment : ℝ)| := by
  unfold qfEqualityFormula
  simp only [evalQF, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
  convert max_clamp_sub_eq_abs_sub
    (model.evalQF left assignment) (model.evalQF right assignment) using 1
  all_goals ring_nf

/-- The discrepancy formula vanishes exactly when its two input formulas
have equal truth values. -/
theorem evalQF_qfEqualityFormula_eq_zero_iff
    {model : ExternalStructure.{u}} {arity : ℕ}
    (left right : RationalQFFormula arity)
    (assignment : Fin arity → model.Carrier) :
    model.evalQF (qfEqualityFormula left right) assignment =
        clampTruthValue 0 ↔
      model.evalQF left assignment = model.evalQF right assignment := by
  constructor
  · intro discrepancyZero
    apply Subtype.ext
    have valuesEqual := congrArg Subtype.val discrepancyZero
    rw [evalQF_qfEqualityFormula_val] at valuesEqual
    have differenceZero :
        (model.evalQF left assignment : ℝ) -
          (model.evalQF right assignment : ℝ) = 0 := by
      apply abs_eq_zero.mp
      simpa [clampTruthValue] using valuesEqual
    exact sub_eq_zero.mp differenceZero
  · intro formulasEqual
    apply Subtype.ext
    rw [evalQF_qfEqualityFormula_val, formulasEqual, sub_self, abs_zero]
    simp [clampTruthValue]

/-- Every bundled-universally-zero quantifier-free formula contributes its
finite universal closure to the explicit theory. -/
theorem universalQFSentence_mem_finiteUniversalRealBanachLatticeTheory
    {arity : ℕ} {body : RationalQFFormula arity}
    (valid : IsBundledUniversalQFZero.{u} body) :
    RationalFormula.universalQFSentence body ∈
      finiteUniversalRealBanachLatticeTheory.{u} := by
  refine ⟨arity, body, rfl, ?_⟩
  intro bundled
  rw [RationalFormula.sentenceValue_universalQF]
  apply le_antisymm
  · exact iSup_le fun assignment => (valid bundled assignment).le
  · let zeroAssignment : Fin arity → bundled.Ball :=
      fun _ => ClosedUnitBall.zero
    rw [← valid bundled zeroAssignment]
    exact le_iSup _ zeroAssignment

/-- Every external model satisfies every pointwise quantifier-free zero law
valid in all bundled real Banach lattices. -/
theorem evalQF_eq_zero_of_isBundledUniversalQFZero
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteUniversalRealBanachLatticeTheory.{u})
    {arity : ℕ} {body : RationalQFFormula arity}
    (valid : IsBundledUniversalQFZero.{u} body)
    (assignment : Fin arity → model.Carrier) :
    model.evalQF body assignment = clampTruthValue 0 := by
  have sentenceZero := modelTheory
    (RationalFormula.universalQFSentence body)
    (universalQFSentence_mem_finiteUniversalRealBanachLatticeTheory valid)
  rw [sentenceValue_universalQF] at sentenceZero
  have formulaLeZero : model.evalQF body assignment ≤ clampTruthValue 0 := by
    rw [← sentenceZero]
    exact le_iSup _ assignment
  have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
    apply Subtype.ext
    simp [clampTruthValue]
  apply le_antisymm formulaLeZero
  rw [clampZero_eq_bot]
  exact bot_le

/-- Exact quantifier-free identities valid in all bundled real Banach
lattices hold in every external model of the finite-universal theory. -/
theorem evalQF_eq_of_isBundledQFIdentity
    {model : ExternalStructure.{u}}
    (modelTheory :
      model.IsModel finiteUniversalRealBanachLatticeTheory.{u})
    {arity : ℕ} {left right : RationalQFFormula arity}
    (valid : IsBundledQFIdentity.{u} left right)
    (assignment : Fin arity → model.Carrier) :
    model.evalQF left assignment = model.evalQF right assignment := by
  apply (evalQF_qfEqualityFormula_eq_zero_iff left right assignment).mp
  apply evalQF_eq_zero_of_isBundledUniversalQFZero modelTheory
  intro bundled bundledAssignment
  have externalEquality :
      (ofBundled bundled).evalQF left bundledAssignment =
        (ofBundled bundled).evalQF right bundledAssignment := by
    rw [evalQF_ofBundled, evalQF_ofBundled]
    exact valid bundled bundledAssignment
  have externalZero :=
    (evalQF_qfEqualityFormula_eq_zero_iff
      (model := ofBundled bundled) left right bundledAssignment).2
        externalEquality
  rwa [evalQF_ofBundled] at externalZero

section NormLaws

variable {model : ExternalStructure.{u}}
  (modelTheory :
    model.IsModel finiteUniversalRealBanachLatticeTheory.{u})

include modelTheory

/-- The external norm predicate vanishes at zero. -/
theorem normPredicate_zero :
    model.normPredicate model.zero = clampTruthValue 0 := by
  simpa only [evalQF, evalTerm, Rat.cast_zero] using
    (evalQF_eq_of_isBundledQFIdentity modelTheory
      (left := RationalQFFormula.norm UnitBallTerm.zero)
      (right := RationalQFFormula.constant 0) (arity := 0) (by
        intro bundled assignment
        apply Subtype.ext
        simp [Structure.evalFormula, RationalQFFormula.eval,
          clampTruthValue]) Fin.elim0)

/-- The external norm predicate is invariant under negation. -/
theorem normPredicate_neg (point : model.Carrier) :
    model.normPredicate (model.neg point) = model.normPredicate point := by
  simpa only [evalQF, evalTerm] using
    (evalQF_eq_of_isBundledQFIdentity modelTheory
      (left := RationalQFFormula.norm
        (UnitBallTerm.neg (.variable 0)))
      (right := RationalQFFormula.norm (.variable 0)) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp [Structure.evalFormula, RationalQFFormula.eval,
          normTruthValue, ClosedUnitBall.normPredicate,
          norm_neg]) (fun _ => point))

/-- The external norm predicate is unchanged by lattice absolute value. -/
theorem normPredicate_latticeAbs (point : model.Carrier) :
    model.normPredicate (model.latticeAbs point) =
      model.normPredicate point := by
  simpa only [evalQF, evalTerm] using
    (evalQF_eq_of_isBundledQFIdentity modelTheory
      (left := RationalQFFormula.norm
        (UnitBallTerm.latticeAbs (.variable 0)))
      (right := RationalQFFormula.norm (.variable 0)) (arity := 1) (by
        intro bundled assignment
        apply Subtype.ext
        simp [Structure.evalFormula, RationalQFFormula.eval,
          normTruthValue, ClosedUnitBall.normPredicate,
          norm_latticeAbs_eq]) (fun _ => point))

/-- Taking the midpoint with zero halves the external norm predicate. -/
theorem normPredicate_midpoint_zero (point : model.Carrier) :
    (model.normPredicate (model.midpoint point model.zero) : ℝ) =
      (1 / 2 : ℝ) * (model.normPredicate point : ℝ) := by
  let normFormula : RationalQFFormula 1 :=
    .norm (.variable 0)
  let halfNormFormula : RationalQFFormula 1 :=
    .affine₂ 0 (1 / 2) 0 normFormula (.constant 0)
  have formulaEquality := evalQF_eq_of_isBundledQFIdentity modelTheory
    (left := RationalQFFormula.norm
      (UnitBallTerm.midpoint (.variable 0) UnitBallTerm.zero))
    (right := halfNormFormula) (arity := 1) (by
      intro bundled assignment
      dsimp [halfNormFormula, normFormula]
      apply Subtype.ext
      simp only [Structure.evalFormula, RationalQFFormula.eval,
        UnitBallTerm.eval, normTruthValue_val,
        ClosedUnitBall.midpoint_val, ClosedUnitBall.zero_val,
        add_zero, norm_smul, Real.norm_eq_abs, Rat.cast_zero,
        one_div, zero_mul, clampTruthValue_val]
      have half_nonnegative :
          0 ≤ (1 / 2 : ℝ) * ‖(assignment 0).1‖ := by positivity
      have half_norm_le_one : (1 / 2 : ℝ) * ‖(assignment 0).1‖ ≤ 1 := by
        linarith [(assignment 0).2]
      rw [show ((2⁻¹ : ℚ) : ℝ) = (1 / 2 : ℝ) by norm_num,
        zero_add,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        min_eq_right half_norm_le_one, max_eq_right half_nonnegative]
      norm_num)
      (fun _ => point)
  dsimp [halfNormFormula, normFormula] at formulaEquality
  have valuesEqual := congrArg Subtype.val formulaEquality
  simp only [Rat.cast_zero, Rat.cast_div, Rat.cast_one,
    zero_add, zero_mul, add_zero, clampTruthValue_val] at valuesEqual
  norm_num at valuesEqual
  have half_nonnegative :
      0 ≤ (1 / 2 : ℝ) * (model.normPredicate point : ℝ) :=
    mul_nonneg (by norm_num) (model.normPredicate point).property.1
  have half_le_one :
      (1 / 2 : ℝ) * (model.normPredicate point : ℝ) ≤ 1 := by
    linarith [(model.normPredicate point).property.2]
  rw [min_eq_right half_le_one, max_eq_right half_nonnegative] at valuesEqual
  exact valuesEqual

/-- The norm predicate is recovered from the scaled metric as twice the
distance to zero. -/
theorem normPredicate_eq_two_mul_dist_zero (point : model.Carrier) :
    (model.normPredicate point : ℝ) = 2 * dist point model.zero := by
  rw [model.dist_eq_normPredicate_midpoint_neg,
    neg_zero modelTheory,
    normPredicate_midpoint_zero modelTheory]
  ring

end NormLaws

end ExternalStructure

end BoundedUnitBall

end

end GurarijBanachLattice
