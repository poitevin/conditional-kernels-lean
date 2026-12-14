import GurarijBanachLattice.ContinuousLogic.Formula

/-!
# Uniform continuity of quantified rational formulas

Every quantified rational formula has a carrier-independent recursive
Lipschitz bound in its free unit-ball assignment.  Quantification does not
increase that bound: extending two assignments by the same quantified point
does not increase product distance, and a supremum or infimum of uniformly
close truth-value families remains uniformly close.

The two order-theoretic quantifier estimates and the `Fin.cons` distance
argument are specialized from
`norm_formula/lean/NormFormula/ContinuousLogic/QuantifierApproximation.lean`
and `BanachBallFormulaContinuity.lean`.  The dense-range extrema argument is
specialized from `BanachBallFormulaLos.lean` in the same sibling project.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall

/-- Coercions of a truth-value family to the reals are bounded above. -/
theorem bddAbove_truthValueCoeRange {ι : Type*}
    (values : ι → TruthValue) :
    BddAbove (Set.range fun i => (values i : ℝ)) := by
  rw [bddAbove_def]
  refine ⟨1, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (values i).2.2

/-- Coercions of a truth-value family to the reals are bounded below. -/
theorem bddBelow_truthValueCoeRange {ι : Type*}
    (values : ι → TruthValue) :
    BddBelow (Set.range fun i => (values i : ℝ)) := by
  rw [bddBelow_def]
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (values i).2.1

/-- A supremum of nonempty truth-value families does not enlarge a uniform
real error. -/
theorem abs_coe_iSup_sub_coe_iSup_le {ι : Type*} [Nonempty ι]
    (first second : ι → TruthValue) {error : ℝ}
    (close : ∀ i, |(first i : ℝ) - (second i : ℝ)| ≤ error) :
    |(↑(⨆ i, first i) : ℝ) - (↑(⨆ i, second i) : ℝ)| ≤ error := by
  rw [Set.Icc.coe_iSup zero_le_one, Set.Icc.coe_iSup zero_le_one,
    abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro i
    exact ((sub_le_iff_le_add.mp (abs_sub_le_iff.mp (close i)).1).trans
      (add_le_add_right
        (le_ciSup (bddAbove_truthValueCoeRange second) i) error))
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro i
    exact ((sub_le_iff_le_add.mp (abs_sub_le_iff.mp (close i)).2).trans
      (add_le_add_right
        (le_ciSup (bddAbove_truthValueCoeRange first) i) error))

/-- An infimum of nonempty truth-value families does not enlarge a uniform
real error. -/
theorem abs_coe_iInf_sub_coe_iInf_le {ι : Type*} [Nonempty ι]
    (first second : ι → TruthValue) {error : ℝ}
    (close : ∀ i, |(first i : ℝ) - (second i : ℝ)| ≤ error) :
    |(↑(⨅ i, first i) : ℝ) - (↑(⨅ i, second i) : ℝ)| ≤ error := by
  rw [Set.Icc.coe_iInf zero_le_one, Set.Icc.coe_iInf zero_le_one,
    abs_sub_le_iff]
  constructor
  · have lower : (⨅ i, (first i : ℝ)) - error ≤
        ⨅ i, (second i : ℝ) := by
      apply le_ciInf
      intro i
      have pointwise : (first i : ℝ) - error ≤ second i := by
        linarith [(abs_sub_le_iff.mp (close i)).1]
      exact (sub_le_sub_right
        (ciInf_le (bddBelow_truthValueCoeRange first) i) error).trans
          pointwise
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp lower)
  · have lower : (⨅ i, (second i : ℝ)) - error ≤
        ⨅ i, (first i : ℝ) := by
      apply le_ciInf
      intro i
      have pointwise : (second i : ℝ) - error ≤ first i := by
        linarith [(abs_sub_le_iff.mp (close i)).2]
      exact (sub_le_sub_right
        (ciInf_le (bddBelow_truthValueCoeRange second) i) error).trans
          pointwise
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp lower)

/-- A continuous truth-value function has the same supremum on a space as
on the dense range of any map into that space. -/
theorem iSup_eq_iSup_comp_of_denseRange {α β : Type*}
    [TopologicalSpace β] (denseMap : α → β)
    (dense : DenseRange denseMap) (values : β → TruthValue)
    (continuous : Continuous values) :
    (⨆ point : β, values point) =
      ⨆ point : α, values (denseMap point) := by
  apply le_antisymm
  · refine iSup_le fun point => ?_
    exact dense.induction_on point
      (isClosed_le continuous continuous_const)
      (fun densePoint => le_iSup
        (fun point : α => values (denseMap point)) densePoint)
  · exact iSup_comp_le values denseMap

/-- A continuous truth-value function has the same infimum on a space as
on the dense range of any map into that space. -/
theorem iInf_eq_iInf_comp_of_denseRange {α β : Type*}
    [TopologicalSpace β] (denseMap : α → β)
    (dense : DenseRange denseMap) (values : β → TruthValue)
    (continuous : Continuous values) :
    (⨅ point : β, values point) =
      ⨅ point : α, values (denseMap point) := by
  apply le_antisymm
  · exact le_iInf fun densePoint =>
      iInf_le values (denseMap densePoint)
  · refine le_iInf fun point => ?_
    exact dense.induction_on point
      (isClosed_le continuous_const continuous)
      (fun densePoint => iInf_le
        (fun point : α => values (denseMap point)) densePoint)

attribute [local instance] Structure.normedAddCommGroup Structure.normedSpace
  Structure.lattice Structure.realBanachLattice

namespace RationalFormula

/-- Recursive assignment Lipschitz bound for quantified rational formulas.
Quantification preserves the child bound. -/
@[simp]
def lipschitzBound : {n : ℕ} → RationalFormula n → NNReal
  | _, .qf quantifierFree => quantifierFree.lipschitzBound
  | _, .affine₂ _ first second left right =>
      rationalCoefficientBound first * left.lipschitzBound +
        rationalCoefficientBound second * right.lipschitzBound
  | _, .min left right => left.lipschitzBound + right.lipschitzBound
  | _, .max left right => left.lipschitzBound + right.lipschitzBound
  | _, .iSup body => body.lipschitzBound
  | _, .iInf body => body.lipschitzBound

/-- Real-valued notation for quantified formula evaluation. -/
def realEval {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) (assignment : Fin n → model.Ball) : ℝ :=
  formula.eval model assignment

/-- Extending two assignments by the same quantified point does not increase
their product distance. -/
theorem dist_finCons_le (model : Structure.{u}) {n : ℕ}
    (point : model.Ball) (first second : Fin n → model.Ball) :
    dist
        (Fin.cons (α := fun _ => model.Ball) point first)
        (Fin.cons (α := fun _ => model.Ball) point second) ≤
      dist first second := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using dist_le_pi_dist first second j

/-- The recursive bound controls the real difference between formula values
at any two assignments. -/
theorem abs_realEval_sub_le {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) (firstAssignment secondAssignment :
      Fin n → model.Ball) :
    |formula.realEval model firstAssignment -
        formula.realEval model secondAssignment| ≤
      formula.lipschitzBound *
        dist firstAssignment secondAssignment := by
  induction formula with
  | qf quantifierFree =>
      simpa only [realEval, eval, Structure.evalFormula, lipschitzBound,
        RationalQFFormula.realEval] using
        quantifierFree.abs_realEval_sub_le firstAssignment secondAssignment
  | affine₂ bias first second left right leftInduction rightInduction =>
      simp only [realEval, eval, clampTruthValue_val, lipschitzBound,
        NNReal.coe_add, NNReal.coe_mul, rationalCoefficientBound_coe]
      calc
        |(clampTruthValue
              ((bias : ℝ) + (first : ℝ) * left.realEval model firstAssignment +
                (second : ℝ) * right.realEval model firstAssignment) : ℝ) -
            (clampTruthValue
              ((bias : ℝ) + (first : ℝ) * left.realEval model secondAssignment +
                (second : ℝ) * right.realEval model secondAssignment) : ℝ)| ≤
            |((bias : ℝ) + (first : ℝ) * left.realEval model firstAssignment +
                (second : ℝ) * right.realEval model firstAssignment) -
              ((bias : ℝ) + (first : ℝ) * left.realEval model secondAssignment +
                (second : ℝ) * right.realEval model secondAssignment)| :=
          abs_clampTruthValue_sub_le _ _
        _ = |(first : ℝ) *
                (left.realEval model firstAssignment -
                  left.realEval model secondAssignment) +
              (second : ℝ) *
                (right.realEval model firstAssignment -
                  right.realEval model secondAssignment)| := by
          congr 1
          ring
        _ ≤ |(first : ℝ)| *
                |left.realEval model firstAssignment -
                  left.realEval model secondAssignment| +
              |(second : ℝ)| *
                |right.realEval model firstAssignment -
                  right.realEval model secondAssignment| := by
          simpa only [abs_mul] using abs_add_le
            ((first : ℝ) * (left.realEval model firstAssignment -
              left.realEval model secondAssignment))
            ((second : ℝ) * (right.realEval model firstAssignment -
              right.realEval model secondAssignment))
        _ ≤ |(first : ℝ)| *
                (left.lipschitzBound *
                  dist firstAssignment secondAssignment) +
              |(second : ℝ)| *
                (right.lipschitzBound *
                  dist firstAssignment secondAssignment) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (leftInduction firstAssignment secondAssignment) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left
              (rightInduction firstAssignment secondAssignment) (abs_nonneg _))
        _ = (|(first : ℝ)| * left.lipschitzBound +
              |(second : ℝ)| * right.lipschitzBound) *
                dist firstAssignment secondAssignment := by ring
  | min left right leftInduction rightInduction =>
      simp only [realEval, eval, minTruthValue_val, lipschitzBound,
        NNReal.coe_add]
      calc
        |Min.min (left.realEval model firstAssignment)
              (right.realEval model firstAssignment) -
            Min.min (left.realEval model secondAssignment)
              (right.realEval model secondAssignment)| ≤
            Max.max
              |left.realEval model firstAssignment -
                left.realEval model secondAssignment|
              |right.realEval model firstAssignment -
                right.realEval model secondAssignment| :=
          abs_min_sub_min_le_max _ _ _ _
        _ ≤ |left.realEval model firstAssignment -
                left.realEval model secondAssignment| +
              |right.realEval model firstAssignment -
                right.realEval model secondAssignment| := by
          exact max_le
            (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _))
        _ ≤ left.lipschitzBound * dist firstAssignment secondAssignment +
              right.lipschitzBound * dist firstAssignment secondAssignment :=
          add_le_add (leftInduction firstAssignment secondAssignment)
            (rightInduction firstAssignment secondAssignment)
        _ = (left.lipschitzBound + right.lipschitzBound) *
              dist firstAssignment secondAssignment := by ring
  | max left right leftInduction rightInduction =>
      simp only [realEval, eval, maxTruthValue_val, lipschitzBound,
        NNReal.coe_add]
      calc
        |Max.max (left.realEval model firstAssignment)
              (right.realEval model firstAssignment) -
            Max.max (left.realEval model secondAssignment)
              (right.realEval model secondAssignment)| ≤
            Max.max
              |left.realEval model firstAssignment -
                left.realEval model secondAssignment|
              |right.realEval model firstAssignment -
                right.realEval model secondAssignment| :=
          abs_max_sub_max_le_max _ _ _ _
        _ ≤ |left.realEval model firstAssignment -
                left.realEval model secondAssignment| +
              |right.realEval model firstAssignment -
                right.realEval model secondAssignment| := by
          exact max_le
            (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _))
        _ ≤ left.lipschitzBound * dist firstAssignment secondAssignment +
              right.lipschitzBound * dist firstAssignment secondAssignment :=
          add_le_add (leftInduction firstAssignment secondAssignment)
            (rightInduction firstAssignment secondAssignment)
        _ = (left.lipschitzBound + right.lipschitzBound) *
              dist firstAssignment secondAssignment := by ring
  | @iSup n body induction =>
      letI : Nonempty model.Ball := ⟨⟨0, by simp⟩⟩
      simpa only [realEval, eval, lipschitzBound] using
        abs_coe_iSup_sub_coe_iSup_le
          (fun point : model.Ball => body.eval model
            (Fin.cons point firstAssignment))
          (fun point : model.Ball => body.eval model
            (Fin.cons point secondAssignment))
          (fun point =>
            (induction
              (Fin.cons (α := fun _ => model.Ball) point firstAssignment)
              (Fin.cons (α := fun _ => model.Ball) point secondAssignment)).trans
                (mul_le_mul_of_nonneg_left
                  (dist_finCons_le model point firstAssignment
                    secondAssignment)
                  body.lipschitzBound.2))
  | @iInf n body induction =>
      letI : Nonempty model.Ball := ⟨⟨0, by simp⟩⟩
      simpa only [realEval, eval, lipschitzBound] using
        abs_coe_iInf_sub_coe_iInf_le
          (fun point : model.Ball => body.eval model
            (Fin.cons point firstAssignment))
          (fun point : model.Ball => body.eval model
            (Fin.cons point secondAssignment))
          (fun point =>
            (induction
              (Fin.cons (α := fun _ => model.Ball) point firstAssignment)
              (Fin.cons (α := fun _ => model.Ball) point secondAssignment)).trans
                (mul_le_mul_of_nonneg_left
                  (dist_finCons_le model point firstAssignment
                    secondAssignment)
                  body.lipschitzBound.2))

/-- Real-valued evaluation is Lipschitz with the recursive formula bound. -/
theorem realEval_lipschitz {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) :
    LipschitzWith formula.lipschitzBound (formula.realEval model) :=
  LipschitzWith.of_dist_le_mul fun first second => by
    simpa only [Real.dist_eq] using
      formula.abs_realEval_sub_le model first second

/-- Every quantified rational formula is uniformly continuous in its free
unit-ball assignment. -/
theorem realEval_uniformContinuous {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) :
    UniformContinuous (formula.realEval model) :=
  (formula.realEval_lipschitz model).uniformContinuous

/-- Every quantified rational formula is continuous in its free unit-ball
assignment. -/
theorem realEval_continuous {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) :
    Continuous (formula.realEval model) :=
  (formula.realEval_uniformContinuous model).continuous

/-- Truth-valued evaluation is continuous in the full free assignment. -/
theorem eval_continuous {n : ℕ} (formula : RationalFormula n)
    (model : Structure.{u}) :
    Continuous (formula.eval model) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr
    (formula.realEval_continuous model)

/-- Varying the head of a finite assignment is continuous. -/
theorem continuous_finCons (model : Structure.{u}) {n : ℕ}
    (assignment : Fin n → model.Ball) :
    Continuous (fun point : model.Ball =>
      (Fin.cons point assignment : Fin (n + 1) → model.Ball)) := by
  apply continuous_pi
  intro coordinate
  refine Fin.cases ?_ (fun _ => ?_) coordinate
  · exact continuous_id
  · exact continuous_const

/-- Evaluation remains continuous when only the newly quantified head
variable varies. -/
theorem eval_finCons_continuous {n : ℕ}
    (formula : RationalFormula (n + 1)) (model : Structure.{u})
    (assignment : Fin n → model.Ball) :
    Continuous (fun point : model.Ball =>
      formula.eval model (Fin.cons point assignment)) :=
  (formula.eval_continuous model).comp
    (continuous_finCons model assignment)

end RationalFormula

end BoundedUnitBall

end

end GurarijBanachLattice
