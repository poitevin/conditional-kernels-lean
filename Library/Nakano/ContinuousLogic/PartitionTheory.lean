import Nakano.ContinuousLogic.LogConvexityTheory
import Nakano.ContinuousLogic.PartitionDecompositionType

/-!
# Scheduled partition-defect theory

This module compiles the manuscript's `Sigma_PD` family.  It retains the
literal numerical target `Dec + (PDef - epsilon)_+`, including the canonical
finite mesh arity, rather than reusing the earlier maximum-based formula that
preserves only the same zero locus.  Guard schedules remain syntax data and
do not assert the analytic exponent-cell partition theorem.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

@[simp]
private theorem vectorThree_get_two {α : Type*} (first second third : α) :
    (![first, second, third] : Fin 3 → α) 2 = third :=
  rfl

/-- The positive mesh contribution of one rational scale.  Treating scale one
as the value one makes the finite infimum exactly the manuscript's case split. -/
def partitionScaleMesh (parameters : LanguageParameters) (n : BallRadius)
    (epsilon : PositiveRational) (scale : ℚ) : ℝ :=
  if scale = 1 then 1 else
    min 1 ((2 / |Real.log (scale : ℝ)|) *
      Real.sqrt ((epsilon.value : ℝ) / modularBound parameters n))

theorem partitionScaleMesh_pos (parameters : LanguageParameters)
    (n : BallRadius) (epsilon : PositiveRational) {scale : ℚ}
    (hscale : 0 < scale) :
    0 < partitionScaleMesh parameters n epsilon scale := by
  rw [partitionScaleMesh]
  split_ifs with hone
  · norm_num
  · apply lt_min zero_lt_one
    apply mul_pos
    · apply div_pos
      · norm_num
      · rw [abs_pos]
        apply Real.log_ne_zero_of_pos_of_ne_one
        · exact_mod_cast hscale
        · exact_mod_cast hone
    · apply Real.sqrt_pos.2
      apply div_pos
      · exact_mod_cast epsilon.positive
      · exact_mod_cast modularBound_pos parameters n

/-- The positive real mesh width `omega_(n,Lambda,epsilon)`. -/
def partitionMesh (parameters : LanguageParameters) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) : ℝ :=
  Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr scales.nonempty)
    (fun i ↦ partitionScaleMesh parameters n epsilon (scales.scale i))

theorem partitionMesh_pos (parameters : LanguageParameters) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) :
    0 < partitionMesh parameters scales epsilon := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr scales.nonempty)
    (fun i ↦ partitionScaleMesh parameters n epsilon (scales.scale i))
  rw [partitionMesh, hi]
  exact partitionScaleMesh_pos parameters n epsilon (scales.positive i)

/-- The manuscript's least positive number of exponent cells, expressed by
the equivalent interval-width inequality. -/
def partitionPieceCount (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) : ℕ :=
  max 1 (Nat.ceil ((interval.upper - interval.lower) /
    partitionMesh parameters scales epsilon))

theorem partitionPieceCount_pos (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) :
    0 < partitionPieceCount parameters interval scales epsilon := by
  unfold partitionPieceCount
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- The `k` for which the canonical witness tuple has arity `k + 1`. -/
def partitionPieceTail (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) : ℕ :=
  partitionPieceCount parameters interval scales epsilon - 1

theorem partitionPieceTail_succ (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) :
    partitionPieceTail parameters interval scales epsilon + 1 =
      partitionPieceCount parameters interval scales epsilon := by
  unfold partitionPieceTail
  exact Nat.sub_add_cancel
    (partitionPieceCount_pos parameters interval scales epsilon)

theorem partitionPieceCount_width_le (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) :
    interval.upper - interval.lower ≤
      partitionPieceCount parameters interval scales epsilon *
        partitionMesh parameters scales epsilon := by
  let width := interval.upper - interval.lower
  let mesh := partitionMesh parameters scales epsilon
  have hmesh : 0 < mesh := partitionMesh_pos parameters scales epsilon
  have hceil : width / mesh ≤ (Nat.ceil (width / mesh) : ℝ) := Nat.le_ceil _
  have hcount : (Nat.ceil (width / mesh) : ℝ) ≤
      (partitionPieceCount parameters interval scales epsilon : ℕ) := by
    exact_mod_cast le_max_right 1 (Nat.ceil (width / mesh))
  change width ≤
    (partitionPieceCount parameters interval scales epsilon : ℕ) * mesh
  rw [← (div_le_iff₀ hmesh)]
  exact hceil.trans hcount

theorem partitionPieceCount_le_of_width_le (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) {count : ℕ} (hcount : 0 < count)
    (hwidth : interval.upper - interval.lower ≤
      count * partitionMesh parameters scales epsilon) :
    partitionPieceCount parameters interval scales epsilon ≤ count := by
  let width := interval.upper - interval.lower
  let mesh := partitionMesh parameters scales epsilon
  have hmesh : 0 < mesh := partitionMesh_pos parameters scales epsilon
  have hceil : Nat.ceil (width / mesh) ≤ count := by
    rw [Nat.ceil_le]
    rw [div_le_iff₀ hmesh]
    exact hwidth
  unfold partitionPieceCount
  exact max_le hcount hceil

/-- The computed arity is exactly the least positive count whose uniform
mesh covers the exponent interval. -/
theorem partitionPieceCount_isLeast (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) :
    IsLeast {count : ℕ | 0 < count ∧
      interval.upper - interval.lower ≤
        count * partitionMesh parameters scales epsilon}
      (partitionPieceCount parameters interval scales epsilon) := by
  constructor
  · exact ⟨partitionPieceCount_pos parameters interval scales epsilon,
      partitionPieceCount_width_le parameters interval scales epsilon⟩
  · intro count hcount
    exact partitionPieceCount_le_of_width_le parameters interval scales epsilon
      hcount.1 hcount.2

/-! ## Exact normalized weighted partition defect -/

/-- A positive safe bound for one raw weighted profile defect. -/
def partitionWeightedBound (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) : ℝ :=
  (modularBound parameters n : ℝ) *
      WeightedDefect.logBound
        (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
          (scales.positive scaleIndex)) + 1

theorem partitionWeightedBound_pos (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) :
    0 < partitionWeightedBound parameters interval scales scaleIndex := by
  unfold partitionWeightedBound
  have hmodular : 0 ≤ (modularBound parameters n : ℝ) := by positivity
  have hlog := WeightedDefect.logBound_nonneg
    (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
      (scales.positive scaleIndex))
  positivity

/-- The normalized weighted-defect connective used when exact numerical
recovery, rather than only subunit threshold semantics, is required. -/
def partitionWeightedConnective (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) : Connective 3 :=
  let window := WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
    (scales.positive scaleIndex)
  let massBound : ℝ := modularBound parameters n
  let scaledBound : ℝ := modularBound parameters N
  let bound := partitionWeightedBound parameters interval scales scaleIndex
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (massBound * WeightedDefect.raw window (scaledBound / massBound) values /
        bound))
    (continuous_clampTruthValue.comp <| by
      exact (continuous_const.mul
        (WeightedDefect.continuous_raw window
          (scaledBound / massBound))).div_const _)

@[simp]
theorem partitionWeightedConnective_apply (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) (values : Fin 3 → TruthValue) :
    partitionWeightedConnective parameters interval scales scaleIndex values =
      clampTruthValue
        ((modularBound parameters n : ℝ) *
          WeightedDefect.raw
            (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
              (scales.positive scaleIndex))
            ((modularBound parameters N : ℝ) /
              modularBound parameters n) values /
          partitionWeightedBound parameters interval scales scaleIndex) :=
  rfl

theorem partitionWeightedConnective_scaledValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) (values : Fin 3 → TruthValue) :
    partitionWeightedBound parameters interval scales scaleIndex *
        (partitionWeightedConnective parameters interval scales scaleIndex
          values : ℝ) =
      (modularBound parameters n : ℝ) *
        WeightedDefect.raw
          (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
            (scales.positive scaleIndex))
          ((modularBound parameters N : ℝ) /
            modularBound parameters n) values := by
  let window := WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
    (scales.positive scaleIndex)
  let massBound : ℝ := modularBound parameters n
  let scaledBound : ℝ := modularBound parameters N
  let raw := massBound * WeightedDefect.raw window
    (scaledBound / massBound) values
  let bound := partitionWeightedBound parameters interval scales scaleIndex
  have hmass : 0 < massBound := by
    exact_mod_cast modularBound_pos parameters n
  have hraw0 : 0 ≤ raw := mul_nonneg hmass.le
    (WeightedDefect.raw_nonneg window (scaledBound / massBound) values)
  have hrawBound : raw ≤ bound := by
    calc
      raw ≤ massBound * (WeightedDefect.logBound window * (values 0 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (WeightedDefect.raw_le window (scaledBound / massBound) values)
          hmass.le
      _ = (massBound * WeightedDefect.logBound window) * (values 0 : ℝ) := by
        ring
      _ ≤ massBound * WeightedDefect.logBound window :=
        mul_le_of_le_one_right
          (mul_nonneg hmass.le (WeightedDefect.logBound_nonneg window))
          (values 0).property.2
      _ ≤ bound := by
        unfold bound partitionWeightedBound window massBound
        linarith
  have hbound : 0 < bound :=
    partitionWeightedBound_pos parameters interval scales scaleIndex
  have hratio0 : 0 ≤ raw / bound := div_nonneg hraw0 hbound.le
  have hratio1 : raw / bound ≤ 1 := (div_le_one hbound).2 hrawBound
  rw [partitionWeightedConnective_apply]
  change bound * (clampTruthValue (raw / bound) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1, max_eq_right hratio0]
  exact mul_div_cancel₀ _ hbound.ne'

/-- One exactly normalized weighted-defect formula for one piece and scale. -/
def partitionWeightedFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (term : Term (nakanoSignature parameters) domain n) :
    Formula (nakanoSignature parameters) domain :=
  .connective (partitionWeightedConnective parameters interval scales scaleIndex)
    ![modularFormula term,
      modularFormula (NakanoTerm.smul (scales.scale scaleIndex) n N
        (scales.forwardBound scaleIndex) term),
      modularFormula (NakanoTerm.smul (scales.scale scaleIndex)⁻¹ n N
        (scales.backwardBound scaleIndex) term)]

theorem partitionWeightedFormula_scaledValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (term : Term (nakanoSignature parameters) domain n)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain) :
    partitionWeightedBound parameters interval scales scaleIndex *
        ((partitionWeightedFormula parameters interval scales scaleIndex term).realize
          M assignment : ℝ) =
      PartitionDefect.rawWeightedValue parameters interval scales scaleIndex
        M term assignment := by
  rw [partitionWeightedFormula]
  change partitionWeightedBound parameters interval scales scaleIndex *
      (partitionWeightedConnective parameters interval scales scaleIndex ![
        M.predicateInterpretation (.modular n)
          (fun _ ↦ term.realize M assignment),
        M.predicateInterpretation (.modular N) (fun _ ↦
          (NakanoTerm.smul (scales.scale scaleIndex) n N
            (scales.forwardBound scaleIndex) term).realize M assignment),
        M.predicateInterpretation (.modular N) (fun _ ↦
          (NakanoTerm.smul (scales.scale scaleIndex)⁻¹ n N
            (scales.backwardBound scaleIndex) term).realize M assignment)] : ℝ) = _
  rw [partitionWeightedConnective_scaledValue]
  unfold PartitionDefect.rawWeightedValue
  rw [WeightedDefect.normalize_raw _ _ _ (by
    exact_mod_cast modularBound_pos parameters n)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, vectorThree_get_two]

/-- The raw bound for the sum over all canonical decomposition pieces at one
scale. -/
def partitionScaleSumBound (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) (pieceTail : ℕ) : ℝ :=
  Connective.rawSumBound
    (fun _ : Fin (pieceTail + 1) ↦
      partitionWeightedBound parameters interval scales scaleIndex)

theorem partitionScaleSumBound_pos (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) (pieceTail : ℕ) :
    0 < partitionScaleSumBound parameters interval scales scaleIndex pieceTail := by
  unfold partitionScaleSumBound Connective.rawSumBound
  have hterm := partitionWeightedBound_pos parameters interval scales scaleIndex
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun i _ ↦ hterm.le)
      (Finset.mem_univ (0 : Fin (pieceTail + 1))))

/-- The exact normalized sum of weighted defects at one scale. -/
def partitionScaleSumFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {pieceTail arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n) :
    Formula (nakanoSignature parameters) domain :=
  .connective
    (Connective.rawSum (fun _ : Fin (pieceTail + 1) ↦
      partitionWeightedBound parameters interval scales scaleIndex))
    (fun i ↦ partitionWeightedFormula parameters interval scales scaleIndex
      (pieces i))

theorem partitionScaleSumFormula_scaledValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {pieceTail arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain) :
    partitionScaleSumBound parameters interval scales scaleIndex pieceTail *
        ((partitionScaleSumFormula parameters interval scales scaleIndex pieces).realize
          M assignment : ℝ) =
      ∑ i, PartitionDefect.rawWeightedValue parameters interval scales scaleIndex
        M (pieces i) assignment := by
  change Connective.rawSumBound (fun _ : Fin (pieceTail + 1) ↦
      partitionWeightedBound parameters interval scales scaleIndex) *
      (Connective.rawSum (fun _ : Fin (pieceTail + 1) ↦
        partitionWeightedBound parameters interval scales scaleIndex)
        (fun i ↦ (partitionWeightedFormula parameters interval scales scaleIndex
          (pieces i)).realize M assignment) : ℝ) = _
  rw [Connective.rawSum_scaledValue]
  · apply Finset.sum_congr rfl
    intro i _
    exact partitionWeightedFormula_scaledValue parameters interval scales
      scaleIndex (pieces i) M assignment
  · intro i
    exact (partitionWeightedBound_pos parameters interval scales scaleIndex).le
  · exact partitionScaleSumBound_pos parameters interval scales scaleIndex pieceTail

/-- A positive safe bound for the finite maximum over all scales. -/
def exactPartitionDefectBound (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (pieceTail : ℕ) : ℝ :=
  Connective.rawSumBound
    (fun scaleIndex ↦ partitionScaleSumBound parameters interval scales
      scaleIndex pieceTail)

theorem exactPartitionDefectBound_pos (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (pieceTail : ℕ) :
    0 < exactPartitionDefectBound parameters interval scales pieceTail := by
  unfold exactPartitionDefectBound Connective.rawSumBound
  let i : Fin scaleCount := Classical.choice scales.nonempty
  have hi := partitionScaleSumBound_pos parameters interval scales i pieceTail
  exact lt_of_lt_of_le hi
    (Finset.single_le_sum
      (fun j _ ↦ (partitionScaleSumBound_pos parameters interval scales
        j pieceTail).le) (Finset.mem_univ i))

/-- The exactly normalized literal finite partition defect `PDef`. -/
def exactPartitionDefectFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n) :
    Formula (nakanoSignature parameters) domain := by
  letI : Nonempty (Fin scaleCount) := scales.nonempty
  exact .connective
    (Connective.rawSup (fun scaleIndex ↦
      partitionScaleSumBound parameters interval scales scaleIndex pieceTail))
    (fun scaleIndex ↦ partitionScaleSumFormula parameters interval scales
      scaleIndex pieces)

/-- The raw manuscript maximum of scale-wise weighted-defect sums. -/
def rawExactPartitionDefectValue (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr scales.nonempty)
    (fun scaleIndex ↦ ∑ pieceIndex,
      PartitionDefect.rawWeightedValue parameters interval scales scaleIndex
        M (pieces pieceIndex) assignment)

theorem exactPartitionDefectFormula_scaledValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain) :
    exactPartitionDefectBound parameters interval scales pieceTail *
        ((exactPartitionDefectFormula parameters interval scales pieces).realize
          M assignment : ℝ) =
      rawExactPartitionDefectValue parameters interval scales pieces
        M assignment := by
  letI : Nonempty (Fin scaleCount) := scales.nonempty
  change Connective.rawSumBound (fun scaleIndex ↦
      partitionScaleSumBound parameters interval scales scaleIndex pieceTail) *
      (Connective.rawSup (fun scaleIndex ↦
        partitionScaleSumBound parameters interval scales scaleIndex pieceTail)
        (fun scaleIndex ↦
          (partitionScaleSumFormula parameters interval scales scaleIndex pieces).realize
            M assignment) : ℝ) = _
  rw [Connective.rawSup_scaledValue]
  · unfold rawExactPartitionDefectValue
    apply congrArg (fun values ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr scales.nonempty) values)
    funext i
    exact partitionScaleSumFormula_scaledValue parameters interval scales i pieces
      M assignment
  · intro i
    exact (partitionScaleSumBound_pos parameters interval scales i pieceTail).le
  · exact exactPartitionDefectBound_pos parameters interval scales pieceTail

/-! ## Literal general decomposition sum -/

/-- The outer context consists of the tested `e : B_n`. -/
def partitionOuterContext (parameters : LanguageParameters) (n : BallRadius) :
    Context (nakanoSignature parameters) 1 :=
  BanachLatticeTheory.unaryContext n

/-- The uniform context of canonical decomposition witnesses. -/
def partitionPieceContext (parameters : LanguageParameters) (n : BallRadius)
    (pieceTail : ℕ) : Context (nakanoSignature parameters) (pieceTail + 1) :=
  fun _ ↦ n

/-- The canonical witness tuple contains `pieceTail + 1` elements of `B_n`. -/
def partitionWitnessSorts (parameters : LanguageParameters) (n : BallRadius)
    (pieceTail : ℕ) : List (nakanoSignature parameters).SortType :=
  Context.sorts (partitionPieceContext parameters n pieceTail)

/-- The target context consists of all pieces followed by the outer whole. -/
def partitionTargetContext (parameters : LanguageParameters) (n : BallRadius)
    (pieceTail : ℕ) :
    Context (nakanoSignature parameters)
      (1 + (partitionWitnessSorts parameters n pieceTail).length) :=
  Context.prepend (partitionWitnessSorts parameters n pieceTail)
    (partitionOuterContext parameters n)

/-- One canonical decomposition-piece variable. -/
def partitionPieceTerm (parameters : LanguageParameters) (n : BallRadius)
    (pieceTail : ℕ) (i : Fin (pieceTail + 1)) :
    Term (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) n :=
  .variable ((Context.Variable.ofIndex
    (Γ := partitionPieceContext parameters n pieceTail) i).inSortsPrepend
      (suffix := partitionOuterContext parameters n))

/-- The outer whole variable, after all prepended witnesses. -/
def partitionWholeTerm (parameters : LanguageParameters) (n : BallRadius)
    (pieceTail : ℕ) :
    Term (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) n :=
  .variable ((Context.Variable.ofIndex
    (Γ := partitionOuterContext parameters n) 0).prependSuffix
      (partitionWitnessSorts parameters n pieceTail))

/-- Indices for the literal decomposition sum: reconstruction; four component
summands for every piece; and every pairwise-disjointness summand. -/
abbrev PartitionDecompositionIndex (pieceTail : ℕ) :=
  Unit ⊕ ((Fin (pieceTail + 1) × Fin 4) ⊕
    BanachLatticeFormula.StrictPair (pieceTail + 1))

/-- A fixed finite enumeration of all literal decomposition summands. -/
noncomputable def partitionDecompositionIndexEquivFin (pieceTail : ℕ) :
    Fin (Fintype.card (PartitionDecompositionIndex pieceTail)) ≃
      PartitionDecompositionIndex pieceTail :=
  (Fintype.equivFin (PartitionDecompositionIndex pieceTail)).symm

/-- Full-language inclusion term. -/
def partitionInclusionTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    {n N : BallRadius} (h : n ≤ N)
    (term : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain N :=
  .func (.inclusion h) (fun _ ↦ term)

/-- Full-language negation term. -/
def partitionNegTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain n :=
  NakanoTerm.smul (-1) n n (by
    have h : (-1 : ℚ).nnabs = 1 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    simp [h]) term

/-- The dependent arguments for a binary full-language lattice term. -/
def partitionBinaryArguments {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n) :
    ∀ i, Term (nakanoSignature parameters) domain (![n, n] i) :=
  fun i ↦ Fin.cases left
    (fun j ↦ Fin.cases right (fun k ↦ Fin.elim0 k) j) i

/-- Full-language addition in the doubled ball. -/
def partitionAddTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain (n + n) :=
  .func (.add n) (partitionBinaryArguments left right)

/-- Full-language lattice infimum in the doubled ball. -/
def partitionInfTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain (n + n) :=
  .func (.inf n) (partitionBinaryArguments left right)

/-- Full-language absolute value. -/
def partitionAbsTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain n :=
  .func (.abs n) (fun _ ↦ term)

/-- Full-language subtraction in the doubled ball. -/
def partitionSubTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain (n + n) :=
  partitionAddTerm left (partitionNegTerm right)

/-- Full-language iterated left-associated sum. -/
def partitionIteratedSumTerm {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity} {n : BallRadius} :
    (k : ℕ) → (Fin (k + 1) → Term (nakanoSignature parameters) domain n) →
      Term (nakanoSignature parameters) domain
        (BanachLatticeTerm.sumRadius k n)
  | 0, terms => terms 0
  | k + 1, terms =>
      partitionAddTerm
        (partitionIteratedSumTerm k (fun i ↦ terms i.castSucc))
        (partitionInclusionTerm (BanachLatticeTerm.le_sumRadius k n)
          (terms (Fin.last (k + 1))))

/-- Full-language positivity-difference term. -/
def partitionPositivityDifferenceTerm {parameters : LanguageParameters}
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius} (term : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain (n + n) :=
  partitionSubTerm (partitionAbsTerm term) term

/-- Full-language component order-difference term. -/
def partitionComponentOrderDifferenceTerm {parameters : LanguageParameters}
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (candidate whole : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain ((n + n) + (n + n)) :=
  partitionSubTerm
    (partitionInclusionTerm (PNat.lt_add_right n n).le candidate)
    (partitionInfTerm candidate whole)

/-- Full-language component disjointness term. -/
def partitionComponentDisjointnessTerm {parameters : LanguageParameters}
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (candidate whole : Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain ((n + n) + (n + n)) :=
  partitionInfTerm
    (partitionInclusionTerm (PNat.lt_add_right n n).le candidate)
    (partitionSubTerm whole candidate)

/-- Full-language reconstruction-difference term. -/
def partitionReconstructionDifferenceTerm {parameters : LanguageParameters}
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (whole : Term (nakanoSignature parameters) domain N)
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n) :
    Term (nakanoSignature parameters) domain (N + N) :=
  partitionSubTerm whole
    (partitionInclusionTerm h (partitionIteratedSumTerm pieceTail pieces))

/-- Every typed norm term in the manuscript's literal general `Dec` sum. -/
def partitionDecompositionNormTerm (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (index : Fin (Fintype.card (PartitionDecompositionIndex pieceTail))) :
    Σ sort : BallRadius,
      Term (nakanoSignature parameters)
        (partitionTargetContext parameters n pieceTail) sort := by
  let whole := partitionWholeTerm parameters n pieceTail
  let pieces := partitionPieceTerm parameters n pieceTail
  let wholeN := partitionInclusionTerm
      ((BanachLatticeTerm.le_sumRadius pieceTail n).trans h) whole
  rcases partitionDecompositionIndexEquivFin pieceTail index with
    (_ | ⟨pieceKind | pair⟩)
  · exact ⟨N + N, partitionReconstructionDifferenceTerm h wholeN pieces⟩
  · rcases pieceKind with ⟨piece, kind⟩
    exact (![
      ⟨n + n, partitionPositivityDifferenceTerm whole⟩,
      ⟨n + n, partitionPositivityDifferenceTerm (pieces piece)⟩,
      ⟨(n + n) + (n + n),
        partitionComponentOrderDifferenceTerm (pieces piece) whole⟩,
      ⟨(n + n) + (n + n),
        partitionComponentDisjointnessTerm (pieces piece) whole⟩] kind)
  · exact ⟨n + n, partitionInfTerm (pieces pair.1.1) (pieces pair.1.2)⟩

/-- The raw range bound of one literal decomposition norm. -/
def partitionDecompositionNormBound (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (index : Fin (Fintype.card (PartitionDecompositionIndex pieceTail))) : ℝ :=
  (((partitionDecompositionNormTerm parameters h index).1 : ℕ) : ℝ)

theorem partitionDecompositionNormBound_pos (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (index : Fin (Fintype.card (PartitionDecompositionIndex pieceTail))) :
    0 < partitionDecompositionNormBound parameters h index := by
  unfold partitionDecompositionNormBound
  positivity

/-- A positive safe bound for the complete raw decomposition sum. -/
def partitionDecompositionBound (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N) : ℝ :=
  Connective.rawSumBound (partitionDecompositionNormBound parameters h)

theorem partitionDecompositionBound_pos (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N) :
    0 < partitionDecompositionBound parameters h := by
  unfold partitionDecompositionBound Connective.rawSumBound
  let rawIndex : PartitionDecompositionIndex pieceTail := Sum.inl ()
  let index := (partitionDecompositionIndexEquivFin pieceTail).symm rawIndex
  have hindex := partitionDecompositionNormBound_pos parameters h index
  exact lt_of_lt_of_le hindex
    (Finset.single_le_sum
      (fun i _ ↦ (partitionDecompositionNormBound_pos parameters h i).le)
      (Finset.mem_univ index))

/-- The exactly normalized literal general decomposition sum. -/
def partitionDecompositionFormula (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N) :
    Formula (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) :=
  .connective
    (Connective.rawSum (partitionDecompositionNormBound parameters h))
    (fun i ↦ normFormula (partitionDecompositionNormTerm parameters h i).2)

/-- The manuscript's literal raw `Dec` value. -/
def rawPartitionDecompositionValue (parameters : LanguageParameters)
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (partitionTargetContext parameters n pieceTail)) : ℝ :=
  ∑ i, rawNormValue parameters M
    (partitionDecompositionNormTerm parameters h i).1
    ((partitionDecompositionNormTerm parameters h i).2.realize M assignment)

theorem partitionDecompositionFormula_scaledValue
    (parameters : LanguageParameters) {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (partitionTargetContext parameters n pieceTail)) :
    partitionDecompositionBound parameters h *
        ((partitionDecompositionFormula parameters h).realize M assignment : ℝ) =
      rawPartitionDecompositionValue parameters h M assignment := by
  change Connective.rawSumBound (partitionDecompositionNormBound parameters h) *
      (Connective.rawSum (partitionDecompositionNormBound parameters h)
        (fun i ↦ (normFormula
          (partitionDecompositionNormTerm parameters h i).2).realize
            M assignment) : ℝ) = _
  rw [Connective.rawSum_scaledValue]
  · unfold rawPartitionDecompositionValue
    apply Finset.sum_congr rfl
    intro i _
    exact normFormula_scaledValue
      (partitionDecompositionNormTerm parameters h i).2 M assignment
  · intro i
    exact (partitionDecompositionNormBound_pos parameters h i).le
  · exact partitionDecompositionBound_pos parameters h

/-! ## Literal `Dec + (PDef - epsilon)_+` target -/

/-- The exact partition-defect formula specialized to the canonical witness
coordinates. -/
def partitionDefectFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (pieceTail : ℕ) :
    Formula (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) :=
  exactPartitionDefectFormula parameters interval scales
    (partitionPieceTerm parameters n pieceTail)

/-- A positive safe bound for the positive excess of a bounded raw value. -/
def rawPositiveExcessBound (bound tolerance : ℝ) : ℝ :=
  bound + |tolerance| + 1

theorem rawPositiveExcessBound_pos {bound tolerance : ℝ}
    (hbound : 0 ≤ bound) :
    0 < rawPositiveExcessBound bound tolerance := by
  unfold rawPositiveExcessBound
  positivity

/-- The normalized positive part `(bound * value - tolerance)_+`. -/
def rawPositiveExcessConnective (bound tolerance : ℝ) : Connective 1 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (max (bound * (values 0 : ℝ) - tolerance) 0 /
        rawPositiveExcessBound bound tolerance))
    (continuous_clampTruthValue.comp <| by
      exact (((continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply 0))).sub
          continuous_const).max continuous_const).div_const _)

@[simp]
theorem rawPositiveExcessConnective_apply (bound tolerance : ℝ)
    (values : Fin 1 → TruthValue) :
    rawPositiveExcessConnective bound tolerance values =
      clampTruthValue
        (max (bound * (values 0 : ℝ) - tolerance) 0 /
          rawPositiveExcessBound bound tolerance) :=
  rfl

theorem rawPositiveExcessConnective_scaledValue
    (bound tolerance : ℝ) (hbound : 0 ≤ bound)
    (values : Fin 1 → TruthValue) :
    rawPositiveExcessBound bound tolerance *
        (rawPositiveExcessConnective bound tolerance values : ℝ) =
      max (bound * (values 0 : ℝ) - tolerance) 0 := by
  let raw := max (bound * (values 0 : ℝ) - tolerance) 0
  let normalizer := rawPositiveExcessBound bound tolerance
  have hnormalizer : 0 < normalizer := rawPositiveExcessBound_pos hbound
  have hvalue : bound * (values 0 : ℝ) ≤ bound :=
    mul_le_of_le_one_right hbound (values 0).property.2
  have hraw0 : 0 ≤ raw := le_max_right _ _
  have hrawBound : raw ≤ normalizer := by
    apply max_le
    · unfold normalizer rawPositiveExcessBound
      linarith [neg_le_abs tolerance]
    · exact hnormalizer.le
  have hratio0 : 0 ≤ raw / normalizer :=
    div_nonneg hraw0 hnormalizer.le
  have hratio1 : raw / normalizer ≤ 1 :=
    (div_le_one hnormalizer).2 hrawBound
  rw [rawPositiveExcessConnective_apply]
  change normalizer * (clampTruthValue (raw / normalizer) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1, max_eq_right hratio0]
  exact mul_div_cancel₀ _ hnormalizer.ne'

/-- The normalized literal positive excess `(PDef - epsilon)_+`. -/
def partitionDefectExcessFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (pieceTail : ℕ) (epsilon : PositiveRational) :
    Formula (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) :=
  .connective
    (rawPositiveExcessConnective
      (exactPartitionDefectBound parameters interval scales pieceTail)
      epsilon.value)
    ![partitionDefectFormula parameters interval scales pieceTail]

theorem partitionDefectExcessFormula_scaledValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (pieceTail : ℕ) (epsilon : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (partitionTargetContext parameters n pieceTail)) :
    rawPositiveExcessBound
        (exactPartitionDefectBound parameters interval scales pieceTail)
        epsilon.value *
      ((partitionDefectExcessFormula parameters interval scales pieceTail
        epsilon).realize M assignment : ℝ) =
      max (rawExactPartitionDefectValue parameters interval scales
        (partitionPieceTerm parameters n pieceTail) M assignment -
          (epsilon.value : ℝ)) 0 := by
  rw [partitionDefectExcessFormula]
  change rawPositiveExcessBound _ _ *
      (rawPositiveExcessConnective _ _ ![
        (partitionDefectFormula parameters interval scales pieceTail).realize
          M assignment] : ℝ) = _
  rw [rawPositiveExcessConnective_scaledValue]
  · simp only [Matrix.cons_val_zero]
    unfold partitionDefectFormula
    rw [exactPartitionDefectFormula_scaledValue]
  · exact (exactPartitionDefectBound_pos parameters interval scales pieceTail).le

/-- Bounds of the literal decomposition and partition-excess summands. -/
def partitionTargetBounds (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon : PositiveRational) : Fin 2 → ℝ :=
  ![partitionDecompositionBound parameters h,
    rawPositiveExcessBound
      (exactPartitionDefectBound parameters interval scales pieceTail)
      epsilon.value]

theorem partitionTargetBounds_nonneg (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon : PositiveRational) (i : Fin 2) :
    0 ≤ partitionTargetBounds parameters interval scales h epsilon i := by
  fin_cases i
  · exact (partitionDecompositionBound_pos parameters h).le
  · exact rawPositiveExcessBound_pos
      (exactPartitionDefectBound_pos parameters interval scales pieceTail).le |>.le

theorem partitionTargetBound_pos (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon : PositiveRational) :
    0 < Connective.rawSumBound
      (partitionTargetBounds parameters interval scales h epsilon) := by
  unfold Connective.rawSumBound
  have hfirst : 0 <
      partitionTargetBounds parameters interval scales h epsilon (0 : Fin 2) :=
    partitionDecompositionBound_pos parameters h
  exact lt_of_lt_of_le hfirst
    (Finset.single_le_sum
      (fun i _ ↦ partitionTargetBounds_nonneg parameters interval scales h epsilon i)
      (Finset.mem_univ (0 : Fin 2)))

/-- The normalized literal target `Dec + (PDef - epsilon)_+`. -/
def partitionTargetFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon : PositiveRational) :
    Formula (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) :=
  .connective
    (Connective.rawSum
      (partitionTargetBounds parameters interval scales h epsilon))
    ![partitionDecompositionFormula parameters h,
      partitionDefectExcessFormula parameters interval scales pieceTail epsilon]

/-- The raw manuscript target value. -/
def rawPartitionTargetValue (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (partitionTargetContext parameters n pieceTail)) : ℝ :=
  rawPartitionDecompositionValue parameters h M assignment +
    max (rawExactPartitionDefectValue parameters interval scales
      (partitionPieceTerm parameters n pieceTail) M assignment -
        (epsilon.value : ℝ)) 0

theorem partitionTargetFormula_scaledValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (partitionTargetContext parameters n pieceTail)) :
    Connective.rawSumBound
        (partitionTargetBounds parameters interval scales h epsilon) *
      ((partitionTargetFormula parameters interval scales h epsilon).realize
        M assignment : ℝ) =
      rawPartitionTargetValue parameters interval scales h epsilon
        M assignment := by
  change Connective.rawSumBound
      (partitionTargetBounds parameters interval scales h epsilon) *
    (Connective.rawSum
      (partitionTargetBounds parameters interval scales h epsilon) ![
        (partitionDecompositionFormula parameters h).realize M assignment,
        (partitionDefectExcessFormula parameters interval scales pieceTail
          epsilon).realize M assignment] : ℝ) = _
  rw [Connective.rawSum_scaledValue]
  · simp [Fin.sum_univ_succ, partitionTargetBounds,
      rawPartitionTargetValue]
    rw [partitionDecompositionFormula_scaledValue,
      partitionDefectExcessFormula_scaledValue]
  · exact partitionTargetBounds_nonneg parameters interval scales h epsilon
  · exact partitionTargetBound_pos parameters interval scales h epsilon

/-! ## Scheduled universally-existential clauses -/

/-- The quantified target residual at one requested raw tolerance. -/
def partitionResidualFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon rho : PositiveRational) :
    Formula (nakanoSignature parameters) (partitionOuterContext parameters n) :=
  (Formula.rawExcess
      (Connective.rawSumBound
        (partitionTargetBounds parameters interval scales h epsilon))
      rho.value
      (partitionTargetFormula parameters interval scales h epsilon)).iInfList
    (partitionWitnessSorts parameters n pieceTail)
    (partitionOuterContext parameters n)

/-- One scheduled `Sigma_PD` clause with its literal positivity guard. -/
def partitionFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters) (partitionOuterContext parameters n) :=
  Formula.scheduledMultiGuard
    (partitionOuterContext parameters n)
    (partitionWitnessSorts parameters n pieceTail)
    ![(((n + n : BallRadius) : ℕ) : ℝ)] sigma.value
    ![fragmentationPositivityGuardFormula parameters n]
    (Connective.rawSumBound
      (partitionTargetBounds parameters interval scales h epsilon))
    rho.value (partitionTargetFormula parameters interval scales h epsilon)

theorem partitionFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (partitionOuterContext parameters n)) :
    (partitionFormula parameters interval scales h epsilon rho sigma).realize
        M assignment = trueValue ↔
      rawNormValue parameters M (n + n)
          ((fragmentationPositivityGuardTerm parameters n).realize M assignment) <
        (sigma.value : ℝ) →
      (partitionResidualFormula parameters interval scales h epsilon rho).realize
        M assignment = trueValue := by
  rw [partitionFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_one, Matrix.cons_val_zero]
  rw [← fragmentationPositivityGuardFormula_scaledValue]
  rfl

/-- A zero residual yields witnesses whose literal raw partition target is
within every positive error above `rho`. -/
theorem exists_partitionTarget_lt_add_of_residual
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {pieceTail : ℕ} (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (epsilon rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (partitionOuterContext parameters n))
    (hresidual :
      (partitionResidualFormula parameters interval scales h epsilon rho).realize
        M assignment = trueValue)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ targetAssignment : M.Assignment
        (partitionTargetContext parameters n pieceTail),
      Context.dropPrepend M
          (partitionWitnessSorts parameters n pieceTail) targetAssignment =
        assignment ∧
      rawPartitionTargetValue parameters interval scales h epsilon
          M targetAssignment < (rho.value : ℝ) + eta := by
  let error : ℝ := min eta 1 / 2
  have herror : 0 < error := by
    unfold error
    positivity
  have herrorEta : error ≤ eta := by
    unfold error
    have hmin : min eta 1 ≤ eta := min_le_left _ _
    nlinarith
  have herrorOne : error ≤ 1 := by
    unfold error
    have hmin : min eta 1 ≤ 1 := min_le_right _ _
    nlinarith
  let excess : Formula (nakanoSignature parameters)
      (partitionTargetContext parameters n pieceTail) :=
    Formula.rawExcess
      (Connective.rawSumBound
        (partitionTargetBounds parameters interval scales h epsilon))
      rho.value (partitionTargetFormula parameters interval scales h epsilon)
  have hinf :
      ((excess.iInfList (partitionWitnessSorts parameters n pieceTail)
        (partitionOuterContext parameters n)).realize M assignment : ℝ) = 0 := by
    have hcoe := congrArg (fun value : TruthValue ↦ (value : ℝ)) hresidual
    change ((excess.iInfList (partitionWitnessSorts parameters n pieceTail)
      (partitionOuterContext parameters n)).realize M assignment : ℝ) = 0 at hcoe
    exact hcoe
  obtain ⟨targetAssignment, hdrop, htarget⟩ :=
    Formula.exists_realize_lt_iInfList_add
      (partitionWitnessSorts parameters n pieceTail)
      (partitionOuterContext parameters n) excess M assignment error herror
  rw [hinf, zero_add] at htarget
  change (clampTruthValue
      (max (Connective.rawSumBound
          (partitionTargetBounds parameters interval scales h epsilon) *
            ((partitionTargetFormula parameters interval scales h epsilon).realize
              M targetAssignment : ℝ) - (rho.value : ℝ)) 0) : ℝ) <
        error at htarget
  rw [partitionTargetFormula_scaledValue] at htarget
  rw [Connective.coe_clampTruthValue_lt_iff
    (le_max_right _ _) herrorOne] at htarget
  refine ⟨targetAssignment, hdrop, ?_⟩
  have hraw := (le_max_left
    (rawPartitionTargetValue parameters interval scales h epsilon
      M targetAssignment - (rho.value : ℝ)) 0).trans_lt htarget
  linarith

/-- Explicit syntax-level guard schedules for the partition clauses. -/
abbrev PartitionGuardSchedule :=
  (n N : BallRadius) → (scaleCount : ℕ) →
    PartitionDefect.ScaleFamily n N scaleCount →
      PositiveRational → PositiveRational → PositiveRational

/-- Countable codes for all scheduled partition-defect clauses.  The witness
arity is computed canonically from `n`, the scale family, and `epsilon`. -/
inductive PartitionAxiom (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) : Type
  | atTolerance (n N : BallRadius) (scaleCount : ℕ)
      (scales : PartitionDefect.ScaleFamily n N scaleCount)
      (epsilon rho : PositiveRational)
      (sumBound : BanachLatticeTerm.sumRadius
        (partitionPieceTail parameters interval scales epsilon) n ≤ N)
  deriving Countable

def PartitionAxiom.condition (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : PartitionGuardSchedule) :
    PartitionAxiom parameters interval →
      ClosedCondition (nakanoSignature parameters)
  | .atTolerance n N scaleCount scales epsilon rho sumBound =>
      universalExactCondition (partitionOuterContext parameters n)
        (partitionFormula parameters interval scales sumBound epsilon rho
          (schedule n N scaleCount scales epsilon rho))

def partitionTheory (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : PartitionGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  Set.range (PartitionAxiom.condition parameters interval schedule)

theorem partitionTheory_countable (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : PartitionGuardSchedule) :
    Set.Countable (partitionTheory parameters interval schedule) :=
  Set.countable_range _

theorem PartitionAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (schedule : PartitionGuardSchedule)
    (n N : BallRadius) (scaleCount : ℕ)
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon rho : PositiveRational)
    (sumBound : BanachLatticeTerm.sumRadius
      (partitionPieceTail parameters interval scales epsilon) n ≤ N)
    (M : Prestructure (nakanoSignature parameters)) :
    (PartitionAxiom.condition parameters interval schedule
      (.atTolerance n N scaleCount scales epsilon rho sumBound)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (partitionOuterContext parameters n),
        rawNormValue parameters M (n + n)
            ((fragmentationPositivityGuardTerm parameters n).realize M assignment) <
          ((schedule n N scaleCount scales epsilon rho).value : ℝ) →
        (partitionResidualFormula parameters interval scales sumBound epsilon rho).realize
          M assignment = trueValue := by
  rw [PartitionAxiom.condition, universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    partitionFormula_realize_eq_trueValue_iff parameters interval scales sumBound
      epsilon rho (schedule n N scaleCount scales epsilon rho) M assignment

/-- The complete seven-fragment scheduled syntactic core.  Its schedule
arguments carry no assertion of canonical analytic correctness. -/
def sigmaNakanoScheduledCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (logConvexitySchedule : LogConvexityGuardSchedule)
    (partitionSchedule : PartitionGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoScheduledLogConvexityCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule logConvexitySchedule ∪
    partitionTheory parameters interval partitionSchedule

theorem sigmaNakanoScheduledCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (logConvexitySchedule : LogConvexityGuardSchedule)
    (partitionSchedule : PartitionGuardSchedule) :
    Set.Countable (sigmaNakanoScheduledCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule logConvexitySchedule partitionSchedule) :=
  (sigmaNakanoScheduledLogConvexityCore_countable parameters interval
    monotonicitySchedule additivitySchedule luxemburgSchedule
    fragmentationSchedule logConvexitySchedule).union
      (partitionTheory_countable parameters interval partitionSchedule)

theorem models_sigmaNakanoScheduledCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (logConvexitySchedule : LogConvexityGuardSchedule)
    (partitionSchedule : PartitionGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoScheduledCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule logConvexitySchedule partitionSchedule) M ↔
      Theory.Models (sigmaNakanoScheduledLogConvexityCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule logConvexitySchedule) M ∧
      Theory.Models (partitionTheory parameters interval partitionSchedule) M := by
  simp only [sigmaNakanoScheduledCore, Theory.Models]
  aesop

end NakanoTheory

end

end Nakano.ContinuousLogic
