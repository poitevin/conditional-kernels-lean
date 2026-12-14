import GurarijBanachLattice.ModelTheory.ExternalHullLatticeSup

/-!
# Real Banach-lattice structure on the reconstructed hull

The installed lattice's order-theoretic absolute value is identified with
the operation descended from the external signature.  The monotonicity half
of the explicit rational `(BL3)` axiom then transfers through common-scale
representatives and proves solidity of the reconstructed norm.  This
completes the `RealBanachLattice` structure on the hull.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- The monotonicity half of the concrete rational `(BL3)` axiom, extracted
at two external carrier points. -/
theorem half_normPredicate_le_normPredicate_midpoint_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (left right : model.Carrier) :
    (1 / 2 : ℝ) * (model.normPredicate left : ℝ) ≤
      (model.normPredicate
        (model.midpoint (model.latticeAbs left)
          (model.latticeAbs right)) : ℝ) := by
  have latticeAxiomMem :
      bl3MonotonicitySentence ∈ rationalLatticeAxiomTheory :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have axiomMem :
      bl3MonotonicitySentence ∈ rationalRealBanachLatticeAxiomTheory :=
    Or.inr latticeAxiomMem
  have formulaZero := evalQF_eq_zero_of_universalQFSentence_mem modelTheory
    axiomMem ![left, right]
  have realZero := congrArg Subtype.val formulaZero
  simp only [bl3MonotonicityFormula, evalQF,
    evalTerm, Matrix.cons_val_zero, Matrix.cons_val_one, bl2Term,
    Rat.cast_zero, Rat.cast_one, Rat.cast_neg, clampTruthValue_val] at realZero
  norm_num at realZero
  exact realZero

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- The order-theoretic absolute value supplied by the installed lattice is
exactly the operation descended from the external signature. -/
@[simp]
theorem abs_eq_latticeAbs (point : DyadicBalancedHull model modelTheory) :
    |point| = latticeAbs modelTheory point := by
  unfold abs
  rw [sup_eq_candidate]
  unfold sup
  have sumZero : point + -point = 0 := add_neg_cancel point
  have halfDifference :
      (1 / 2 : ℝ) • (point - -point) = point := by module
  rw [sumZero, smul_zero, zero_add, halfDifference]

/-- Transfer the monotonicity half of `(BL3)` from a common external scale
to arbitrary hull points. -/
theorem half_norm_le_norm_half_add_latticeAbs
    (first second : DyadicBalancedHull model modelTheory) :
    (1 / 2 : ℝ) * ‖first‖ ≤
      ‖(1 / 2 : ℝ) •
        (latticeAbs modelTheory first + latticeAbs modelTheory second)‖ := by
  refine Quotient.ind₂' ?_ first second
  intro firstRepresentative secondRepresentative
  let commonExponent :=
    firstRepresentative.exponent + secondRepresentative.exponent
  let firstPoint := radialContractionPow model
    secondRepresentative.exponent firstRepresentative.point
  let secondPoint := radialContractionPow model
    firstRepresentative.exponent secondRepresentative.point
  have firstEq :
      atScale modelTheory commonExponent firstPoint =
        Quotient.mk'' firstRepresentative :=
    atScale_radialContractionPow_eq_mk modelTheory firstRepresentative
      secondRepresentative.exponent
  have secondEq :
      atScale modelTheory commonExponent secondPoint =
        Quotient.mk'' secondRepresentative := by
    rw [show commonExponent = secondRepresentative.exponent +
      firstRepresentative.exponent by
        dsimp only [commonExponent]
        omega]
    exact atScale_radialContractionPow_eq_mk modelTheory secondRepresentative
      firstRepresentative.exponent
  rw [← firstEq, ← secondEq]
  change (1 / 2 : ℝ) * ‖atScale modelTheory commonExponent firstPoint‖ ≤
    ‖(1 / 2 : ℝ) •
      (atScale modelTheory commonExponent (model.latticeAbs firstPoint) +
        atScale modelTheory commonExponent (model.latticeAbs secondPoint))‖
  rw [← atScale_midpoint modelTheory, norm_atScale, norm_atScale]
  have externalBound :=
    half_normPredicate_le_normPredicate_midpoint_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory firstPoint secondPoint
  calc
    (1 / 2 : ℝ) *
          ((2 : ℝ) ^ commonExponent *
            (model.normPredicate firstPoint : ℝ)) =
        (2 : ℝ) ^ commonExponent *
          ((1 / 2 : ℝ) * (model.normPredicate firstPoint : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ commonExponent *
          (model.normPredicate
            (model.midpoint (model.latticeAbs firstPoint)
              (model.latticeAbs secondPoint)) : ℝ) :=
      mul_le_mul_of_nonneg_left externalBound (by positivity)

/-- The reconstructed norm is solid with respect to the reconstructed
lattice order. -/
theorem norm_le_norm_of_abs_le_abs_reconstructed
    {first second : DyadicBalancedHull model modelTheory}
    (absoluteValueLe : |first| ≤ |second|) :
    ‖first‖ ≤ ‖second‖ := by
  have descendedAbsLe :
      latticeAbs modelTheory first ≤ latticeAbs modelTheory second := by
    simpa only [abs_eq_latticeAbs modelTheory] using absoluteValueLe
  let difference :=
    latticeAbs modelTheory second - latticeAbs modelTheory first
  have differencePositive : IsPositive modelTheory difference :=
    (nonnegative_iff_isPositive modelTheory).1
      (sub_nonneg.mpr descendedAbsLe)
  have bound := half_norm_le_norm_half_add_latticeAbs modelTheory
    first difference
  have sumEq :
      latticeAbs modelTheory first + latticeAbs modelTheory difference =
        latticeAbs modelTheory second := by
    rw [show latticeAbs modelTheory difference = difference from
      differencePositive]
    dsimp only [difference]
    abel
  rw [sumEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    norm_latticeAbs modelTheory] at bound
  linarith

/-- The reconstructed norm satisfies Mathlib's solidity interface. -/
noncomputable instance instHasSolidNorm :
    HasSolidNorm (DyadicBalancedHull model modelTheory) where
  solid := fun {_ _} absoluteValueLe =>
    norm_le_norm_of_abs_le_abs_reconstructed
      (modelTheory := modelTheory) absoluteValueLe

/-- The external reconstruction is now an actual real Banach lattice. -/
noncomputable instance instRealBanachLattice :
    RealBanachLattice (DyadicBalancedHull model modelTheory) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
