import GurarijBanachLattice.ContinuousLogic.QuantifierFreeFormula

/-!
# Continuity and embedding naturality of quantifier-free formulas

The recursive formula bound combines the `2`-Lipschitz norm predicate, the
already established term bounds, and the absolute values of rational affine
coefficients.  This file proves the resulting explicit estimate and exact
naturality under lattice-isometric linear embeddings.
-/

namespace GurarijBanachLattice

noncomputable section

namespace RationalQFFormula

variable {n : ℕ}
variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]

/-- The recursive constant bounds the change in real formula value for the
product metric on assignments. -/
theorem abs_realEval_sub_le (formula : RationalQFFormula n)
    (leftAssignment rightAssignment : Fin n → ClosedUnitBall E) :
    |formula.realEval leftAssignment - formula.realEval rightAssignment| ≤
      formula.lipschitzBound * dist leftAssignment rightAssignment := by
  induction formula with
  | norm term =>
      simp only [realEval, eval, normTruthValue_val, lipschitzBound,
        NNReal.coe_mul, NNReal.coe_ofNat]
      calc
        |‖(term.eval leftAssignment).1‖ -
            ‖(term.eval rightAssignment).1‖| ≤
            2 * dist (term.eval leftAssignment)
              (term.eval rightAssignment) :=
          ClosedUnitBall.normPredicate_dist_le _ _
        _ ≤ 2 * (term.lipschitzBound *
              dist leftAssignment rightAssignment) := by
          gcongr
          exact term.eval_dist_le leftAssignment rightAssignment
        _ = 2 * term.lipschitzBound *
              dist leftAssignment rightAssignment := by ring
  | constant value => simp [realEval]
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [realEval, eval, clampTruthValue_val, lipschitzBound,
        NNReal.coe_add, NNReal.coe_mul, rationalCoefficientBound_coe]
      calc
        |(clampTruthValue
              ((bias : ℝ) + (first : ℝ) * left.realEval leftAssignment +
                (second : ℝ) * right.realEval leftAssignment) : ℝ) -
            (clampTruthValue
              ((bias : ℝ) + (first : ℝ) * left.realEval rightAssignment +
                (second : ℝ) * right.realEval rightAssignment) : ℝ)| ≤
            |((bias : ℝ) + (first : ℝ) * left.realEval leftAssignment +
                (second : ℝ) * right.realEval leftAssignment) -
              ((bias : ℝ) + (first : ℝ) * left.realEval rightAssignment +
                (second : ℝ) * right.realEval rightAssignment)| :=
          abs_clampTruthValue_sub_le _ _
        _ = |(first : ℝ) *
                (left.realEval leftAssignment - left.realEval rightAssignment) +
              (second : ℝ) *
                (right.realEval leftAssignment -
                  right.realEval rightAssignment)| := by
          congr 1
          ring
        _ ≤ |(first : ℝ)| *
                |left.realEval leftAssignment - left.realEval rightAssignment| +
              |(second : ℝ)| *
                |right.realEval leftAssignment -
                  right.realEval rightAssignment| := by
          simpa only [abs_mul] using abs_add_le
            ((first : ℝ) *
              (left.realEval leftAssignment - left.realEval rightAssignment))
            ((second : ℝ) *
              (right.realEval leftAssignment -
                right.realEval rightAssignment))
        _ ≤ |(first : ℝ)| *
                (left.lipschitzBound * dist leftAssignment rightAssignment) +
              |(second : ℝ)| *
                (right.lipschitzBound * dist leftAssignment rightAssignment) := by
          gcongr
        _ = (|(first : ℝ)| * left.lipschitzBound +
              |(second : ℝ)| * right.lipschitzBound) *
                dist leftAssignment rightAssignment := by ring
  | min left right leftInduction rightInduction =>
      simp only [realEval, eval, minTruthValue_val, lipschitzBound,
        NNReal.coe_add]
      calc
        |Min.min (left.realEval leftAssignment) (right.realEval leftAssignment) -
            Min.min (left.realEval rightAssignment)
              (right.realEval rightAssignment)| ≤
            Max.max
              |left.realEval leftAssignment - left.realEval rightAssignment|
              |right.realEval leftAssignment -
                right.realEval rightAssignment| :=
          abs_min_sub_min_le_max _ _ _ _
        _ ≤ |left.realEval leftAssignment - left.realEval rightAssignment| +
              |right.realEval leftAssignment -
                right.realEval rightAssignment| := by
          exact max_le
            (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _))
        _ ≤ left.lipschitzBound * dist leftAssignment rightAssignment +
              right.lipschitzBound * dist leftAssignment rightAssignment :=
          add_le_add leftInduction rightInduction
        _ = (left.lipschitzBound + right.lipschitzBound) *
              dist leftAssignment rightAssignment := by ring
  | max left right leftInduction rightInduction =>
      simp only [realEval, eval, maxTruthValue_val, lipschitzBound,
        NNReal.coe_add]
      calc
        |Max.max (left.realEval leftAssignment) (right.realEval leftAssignment) -
            Max.max (left.realEval rightAssignment)
              (right.realEval rightAssignment)| ≤
            Max.max
              |left.realEval leftAssignment - left.realEval rightAssignment|
              |right.realEval leftAssignment -
                right.realEval rightAssignment| :=
          abs_max_sub_max_le_max _ _ _ _
        _ ≤ |left.realEval leftAssignment - left.realEval rightAssignment| +
              |right.realEval leftAssignment -
                right.realEval rightAssignment| := by
          exact max_le
            (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _))
        _ ≤ left.lipschitzBound * dist leftAssignment rightAssignment +
              right.lipschitzBound * dist leftAssignment rightAssignment :=
          add_le_add leftInduction rightInduction
        _ = (left.lipschitzBound + right.lipschitzBound) *
              dist leftAssignment rightAssignment := by ring

/-- Real-valued formula evaluation is Lipschitz with the recursive bound. -/
theorem realEval_lipschitz (formula : RationalQFFormula n) :
    LipschitzWith formula.lipschitzBound
      (formula.realEval : (Fin n → ClosedUnitBall E) → ℝ) :=
  LipschitzWith.of_dist_le_mul fun left right => by
    simpa only [Real.dist_eq] using formula.abs_realEval_sub_le left right

/-- Formula evaluation is uniformly continuous in its finite assignment. -/
theorem realEval_uniformContinuous (formula : RationalQFFormula n) :
    UniformContinuous
      (formula.realEval : (Fin n → ClosedUnitBall E) → ℝ) :=
  formula.realEval_lipschitz.uniformContinuous

/-- An explicit tolerance for a finite formula family.  It depends only on
the syntax and requested error, not on the carrier in which assignments will
later be compared. -/
def familyRealEvalTolerance
    (formulas : Finset (RationalQFFormula n)) (error : ℝ) : ℝ :=
  error / ((∑ formula ∈ formulas, (formula.lipschitzBound : ℝ)) + 1)

theorem familyRealEvalTolerance_pos
    (formulas : Finset (RationalQFFormula n))
    {error : ℝ} (errorPositive : 0 < error) :
    0 < familyRealEvalTolerance formulas error := by
  classical
  have totalBoundNonnegative :
      0 ≤ ∑ formula ∈ formulas, (formula.lipschitzBound : ℝ) :=
    Finset.sum_nonneg fun formula _ => formula.lipschitzBound.2
  exact div_pos errorPositive (by linarith)

/-- The explicit family tolerance controls all listed formula values in every
real Banach lattice. -/
theorem abs_realEval_sub_lt_familyRealEvalTolerance
    (formulas : Finset (RationalQFFormula n))
    {error : ℝ} (errorPositive : 0 < error)
    (leftAssignment rightAssignment : Fin n → ClosedUnitBall E)
    (assignmentsClose :
      dist leftAssignment rightAssignment <
        familyRealEvalTolerance formulas error) :
    ∀ formula ∈ formulas,
      |formula.realEval leftAssignment -
        formula.realEval rightAssignment| < error := by
  classical
  let totalBound : ℝ :=
    ∑ formula ∈ formulas, (formula.lipschitzBound : ℝ)
  have totalBoundNonnegative : 0 ≤ totalBound := by
    dsimp only [totalBound]
    exact Finset.sum_nonneg fun formula _ => formula.lipschitzBound.2
  have toleranceEq :
      familyRealEvalTolerance formulas error = error / (totalBound + 1) := by
    rfl
  intro formula formulaMem
  have formulaBoundLe :
      (formula.lipschitzBound : ℝ) ≤ totalBound := by
    dsimp only [totalBound]
    exact Finset.single_le_sum
      (fun candidate _ => candidate.lipschitzBound.2) formulaMem
  have totalTimesDistLe :
      totalBound * dist leftAssignment rightAssignment ≤
        totalBound * familyRealEvalTolerance formulas error :=
    mul_le_mul_of_nonneg_left assignmentsClose.le totalBoundNonnegative
  have totalTimesToleranceLt :
      totalBound * familyRealEvalTolerance formulas error <
        (totalBound + 1) * familyRealEvalTolerance formulas error := by
    nlinarith [familyRealEvalTolerance_pos formulas errorPositive]
  have denominatorTimesTolerance :
      (totalBound + 1) * familyRealEvalTolerance formulas error = error := by
    rw [toleranceEq]
    field_simp
  calc
    |formula.realEval leftAssignment - formula.realEval rightAssignment| ≤
        formula.lipschitzBound * dist leftAssignment rightAssignment :=
      formula.abs_realEval_sub_le leftAssignment rightAssignment
    _ ≤ totalBound * dist leftAssignment rightAssignment := by
      exact mul_le_mul_of_nonneg_right formulaBoundLe dist_nonneg
    _ ≤ totalBound * familyRealEvalTolerance formulas error :=
      totalTimesDistLe
    _ < (totalBound + 1) * familyRealEvalTolerance formulas error :=
      totalTimesToleranceLt
    _ = error := denominatorTimesTolerance

/-- A finite formula family has one positive assignment-distance tolerance
that controls every real-valued formula coordinate by a prescribed positive
error. -/
theorem exists_familyRealEval_tolerance
    (formulas : Finset (RationalQFFormula n))
    {error : ℝ} (errorPositive : 0 < error) :
    ∃ tolerance : ℝ, 0 < tolerance ∧
      ∀ (leftAssignment rightAssignment : Fin n → ClosedUnitBall E),
        dist leftAssignment rightAssignment < tolerance →
          ∀ formula ∈ formulas,
            |formula.realEval leftAssignment -
              formula.realEval rightAssignment| < error := by
  refine ⟨familyRealEvalTolerance formulas error,
    familyRealEvalTolerance_pos formulas errorPositive, ?_⟩
  exact fun leftAssignment rightAssignment assignmentsClose =>
    abs_realEval_sub_lt_familyRealEvalTolerance formulas errorPositive
      leftAssignment rightAssignment assignmentsClose

/-- Carrier-uniform coordinatewise form for the explicit family tolerance. -/
theorem abs_realEval_sub_lt_familyRealEvalTolerance_of_coordinate
    (formulas : Finset (RationalQFFormula n))
    {error : ℝ} (errorPositive : 0 < error)
    (leftAssignment rightAssignment : Fin n → ClosedUnitBall E)
    (coordinateClose : ∀ i,
      dist (leftAssignment i) (rightAssignment i) <
        familyRealEvalTolerance formulas error) :
    ∀ formula ∈ formulas,
      |formula.realEval leftAssignment -
        formula.realEval rightAssignment| < error := by
  apply abs_realEval_sub_lt_familyRealEvalTolerance formulas errorPositive
  rw [dist_pi_lt_iff (familyRealEvalTolerance_pos formulas errorPositive)]
  exact coordinateClose

/-- Coordinatewise form of `exists_familyRealEval_tolerance`, matching the
tuple estimates produced by approximate amalgamation. -/
theorem exists_familyRealEval_coordinateTolerance
    (formulas : Finset (RationalQFFormula n))
    {error : ℝ} (errorPositive : 0 < error) :
    ∃ tolerance : ℝ, 0 < tolerance ∧
      ∀ (leftAssignment rightAssignment : Fin n → ClosedUnitBall E),
        (∀ i, dist (leftAssignment i) (rightAssignment i) < tolerance) →
          ∀ formula ∈ formulas,
            |formula.realEval leftAssignment -
              formula.realEval rightAssignment| < error := by
  refine ⟨familyRealEvalTolerance formulas error,
    familyRealEvalTolerance_pos formulas errorPositive, ?_⟩
  exact fun leftAssignment rightAssignment coordinateClose =>
    abs_realEval_sub_lt_familyRealEvalTolerance_of_coordinate formulas
      errorPositive leftAssignment rightAssignment coordinateClose

variable {F : Type*}
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [Lattice F]
  [RealBanachLattice F]

/-- Formula evaluation is exactly natural under every lattice-isometric
linear embedding. -/
theorem eval_map (formula : RationalQFFormula n)
    (embedding : LatticeLinearIsometry E F)
    (assignment : Fin n → ClosedUnitBall E) :
    formula.eval (fun i => embedding.unitBallMap (assignment i)) =
      formula.eval assignment := by
  induction formula with
  | norm term =>
      apply Subtype.ext
      simp only [eval, normTruthValue_val]
      rw [← term.eval_map embedding assignment]
      simp only [LatticeLinearIsometry.unitBallMap_val,
        LatticeLinearIsometry.norm_map]
  | constant value => rfl
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [eval, leftInduction, rightInduction]
  | min left right leftInduction rightInduction =>
      simp only [eval, leftInduction, rightInduction]
  | max left right leftInduction rightInduction =>
      simp only [eval, leftInduction, rightInduction]

end RationalQFFormula

end

end GurarijBanachLattice
