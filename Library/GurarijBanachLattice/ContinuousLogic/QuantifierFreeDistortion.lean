import GurarijBanachLattice.ContinuousLogic.QuantifierFreeContinuity

/-!
# Finite-family quantifier-free distortion

Every formula contains finitely many norm atoms.  This file proves that a
uniform perturbation of those atomic norm values controls the whole formula,
and then combines the bounds over a finite family of formulas.  The source
and target assignments may live in different real Banach lattices.
-/

namespace GurarijBanachLattice

noncomputable section

namespace RationalQFFormula

variable {n : ℕ}

/-- The finite set of genuine unit-ball terms occurring in norm atoms. -/
@[simp]
def atoms : RationalQFFormula n → Finset (UnitBallTerm n)
  | .norm term => {term}
  | .constant _ => ∅
  | .affine₂ _ _ _ left right => left.atoms ∪ right.atoms
  | .min left right => left.atoms ∪ right.atoms
  | .max left right => left.atoms ∪ right.atoms

/-- Sensitivity of a formula to a common additive perturbation of all of its
atomic norm values. -/
@[simp]
def atomicSensitivity : RationalQFFormula n → NNReal
  | .norm _ => 1
  | .constant _ => 0
  | .affine₂ _ first second left right =>
      rationalCoefficientBound first * left.atomicSensitivity +
        rationalCoefficientBound second * right.atomicSensitivity
  | .min left right => left.atomicSensitivity + right.atomicSensitivity
  | .max left right => left.atomicSensitivity + right.atomicSensitivity

variable {E F : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [RealBanachLattice E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [Lattice F]
  [RealBanachLattice F]

/-- A common error bound on the finitely many norm atoms propagates through
all rational connectives with the recursive sensitivity constant. -/
theorem abs_realEval_sub_le_of_atoms (formula : RationalQFFormula n)
    (leftAssignment : Fin n → ClosedUnitBall E)
    (rightAssignment : Fin n → ClosedUnitBall F)
    (error : ℝ)
    (atoms_close : ∀ term ∈ formula.atoms,
      |‖(term.eval leftAssignment).1‖ -
        ‖(term.eval rightAssignment).1‖| ≤ error) :
    |formula.realEval leftAssignment - formula.realEval rightAssignment| ≤
      formula.atomicSensitivity * error := by
  induction formula with
  | norm term =>
      simpa only [realEval, eval, normTruthValue_val, atomicSensitivity,
        NNReal.coe_one, one_mul] using atoms_close term (by simp)
  | constant value => simp [realEval]
  | affine₂ bias first second left right leftInduction rightInduction =>
      have leftClose := leftInduction fun term hterm =>
        atoms_close term (by simp [hterm])
      have rightClose := rightInduction fun term hterm =>
        atoms_close term (by simp [hterm])
      simp only [realEval, eval, clampTruthValue_val, atomicSensitivity,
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
        _ ≤ |(first : ℝ)| * (left.atomicSensitivity * error) +
              |(second : ℝ)| * (right.atomicSensitivity * error) := by
          gcongr
        _ = (|(first : ℝ)| * left.atomicSensitivity +
              |(second : ℝ)| * right.atomicSensitivity) * error := by ring
  | min left right leftInduction rightInduction =>
      have leftClose := leftInduction fun term hterm =>
        atoms_close term (by simp [hterm])
      have rightClose := rightInduction fun term hterm =>
        atoms_close term (by simp [hterm])
      simp only [realEval, eval, minTruthValue_val, atomicSensitivity,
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
        _ ≤ left.atomicSensitivity * error +
              right.atomicSensitivity * error :=
          add_le_add leftClose rightClose
        _ = (left.atomicSensitivity + right.atomicSensitivity) * error := by ring
  | max left right leftInduction rightInduction =>
      have leftClose := leftInduction fun term hterm =>
        atoms_close term (by simp [hterm])
      have rightClose := rightInduction fun term hterm =>
        atoms_close term (by simp [hterm])
      simp only [realEval, eval, maxTruthValue_val, atomicSensitivity,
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
        _ ≤ left.atomicSensitivity * error +
              right.atomicSensitivity * error :=
          add_le_add leftClose rightClose
        _ = (left.atomicSensitivity + right.atomicSensitivity) * error := by ring

/-- The finite collection of norm terms occurring in a finite family of
formulas. -/
def familyAtoms (formulas : Finset (RationalQFFormula n)) :
    Finset (UnitBallTerm n) :=
  formulas.biUnion atoms

/-- A common sensitivity constant for every formula in a finite family. -/
def familySensitivity (formulas : Finset (RationalQFFormula n)) : NNReal :=
  ∑ formula ∈ formulas, formula.atomicSensitivity

/-- Finite-family distortion theorem: controlling the one finite inventory
of atomic norms controls every formula in the family. -/
theorem family_abs_realEval_sub_le
    (formulas : Finset (RationalQFFormula n))
    (leftAssignment : Fin n → ClosedUnitBall E)
    (rightAssignment : Fin n → ClosedUnitBall F)
    (error : ℝ) (error_nonneg : 0 ≤ error)
    (atoms_close : ∀ term ∈ familyAtoms formulas,
      |‖(term.eval leftAssignment).1‖ -
        ‖(term.eval rightAssignment).1‖| ≤ error)
    (formula : RationalQFFormula n) (formula_mem : formula ∈ formulas) :
    |formula.realEval leftAssignment - formula.realEval rightAssignment| ≤
      familySensitivity formulas * error := by
  have formulaAtomsClose : ∀ term ∈ formula.atoms,
      |‖(term.eval leftAssignment).1‖ -
        ‖(term.eval rightAssignment).1‖| ≤ error := by
    intro term term_mem
    exact atoms_close term (by
      rw [familyAtoms, Finset.mem_biUnion]
      exact ⟨formula, formula_mem, term_mem⟩)
  calc
    |formula.realEval leftAssignment - formula.realEval rightAssignment| ≤
        formula.atomicSensitivity * error :=
      formula.abs_realEval_sub_le_of_atoms leftAssignment rightAssignment
        error formulaAtomsClose
    _ ≤ familySensitivity formulas * error := by
      have sensitivity_le :
          formula.atomicSensitivity ≤ familySensitivity formulas := by
        rw [familySensitivity]
        exact Finset.single_le_sum
          (fun candidate _ => (candidate.atomicSensitivity).2) formula_mem
      change (formula.atomicSensitivity : ℝ) * error ≤
        (familySensitivity formulas : ℝ) * error
      apply mul_le_mul_of_nonneg_right _ error_nonneg
      exact_mod_cast sensitivity_le

end RationalQFFormula

end

end GurarijBanachLattice
