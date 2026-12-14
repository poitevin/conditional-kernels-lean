import Nakano.Analysis.ExponentPartition
import Nakano.ContinuousLogic.LogConvexityModelTheory
import Nakano.ContinuousLogic.PartitionTheory

/-!
# Canonical exponent-cell bounds for the partition theory

This module connects the canonical uniform exponent partition to the literal
clamped weighted defect used by `Sigma_PD`.  It proves that clamping is exact
on positive-mass cells, handles zero-mass cells by continuity, and aggregates
the interval-defect estimates over every cell and every scale in a finite
scale family.

The final theorem constructs the actual closed-ball witness assignment and
proves that its raw exact partition defect is at most the requested
`epsilon`.  Controlling the separate literal Banach-lattice decomposition sum
for the same assignment remains the next model-theoretic step.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace Nakano.ContinuousLogic

noncomputable section

namespace NakanoTheory

open _root_.ContinuousLogic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- In a standard Nakano structure, the raw weighted formula value is exactly
the clamped semantic defect of the three corresponding real modulars. -/
theorem standard_rawWeightedValue
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (scaleIndex : Fin scaleCount) {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (term : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    PartitionDefect.rawWeightedValue parameters interval scales scaleIndex
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        term assignment =
      WeightedDefect.semanticRaw
        (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
          (scales.positive scaleIndex))
        (p.realModular μ (term.realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment).1)
        (p.realModular μ ((scales.scale scaleIndex : ℝ) •
          (term.realize
            (standardNakanoStructure parameters p μ hparameters).toPrestructure
            assignment).1))
        (p.realModular μ ((((scales.scale scaleIndex)⁻¹ : ℚ) : ℝ) •
          (term.realize
            (standardNakanoStructure parameters p μ hparameters).toPrestructure
            assignment).1)) := by
  unfold PartitionDefect.rawWeightedValue
  change WeightedDefect.semanticRaw _
    (rawModularValue parameters
      (standardNakanoStructure parameters p μ hparameters).toPrestructure n
      (term.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure assignment))
    (rawModularValue parameters
      (standardNakanoStructure parameters p μ hparameters).toPrestructure N
      ((NakanoTerm.smul (scales.scale scaleIndex) n N
        (scales.forwardBound scaleIndex) term).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment))
    (rawModularValue parameters
      (standardNakanoStructure parameters p μ hparameters).toPrestructure N
      ((NakanoTerm.smul (scales.scale scaleIndex)⁻¹ n N
        (scales.backwardBound scaleIndex) term).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment)) = _
  rw [standard_rawModularValue, standard_rawModularValue, standard_rawModularValue]
  rfl

/-- On a positive-mass uniform cell, the global scaling window contains the
two raw modular ratios, so the clamped semantic defect is the exact
unclamped logarithmic defect. -/
theorem standard_semanticRaw_uniformPiece_eq
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hinterval : interval.Contains p)
    (f : p.Space μ) (pieceTail : ℕ) (i : Fin (pieceTail + 1))
    {scale : ℚ} (hscale : 0 < scale)
    (hpiecepos : 0 < (p.modular μ
      (Analysis.Exponent.uniformPiece p f interval.lower interval.upper
        pieceTail i)).toReal) :
    let piece := Analysis.Exponent.uniformPiece p f interval.lower interval.upper
      pieceTail i
    WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale interval scale hscale)
      (p.realModular μ piece)
      (p.realModular μ ((scale : ℝ) • piece))
      (p.realModular μ (((scale⁻¹ : ℚ) : ℝ) • piece)) =
    (p.modular μ piece).toReal * max (Real.log
      (((p.modular μ ((scale : ℝ) • piece)).toReal /
          (p.modular μ piece).toReal) *
        ((p.modular μ (((scale⁻¹ : ℚ) : ℝ) • piece)).toReal /
          (p.modular μ piece).toReal))) 0 := by
  dsimp only
  let piece := Analysis.Exponent.uniformPiece p f interval.lower interval.upper
    pieceTail i
  have hrangeLower : ∀ᵐ ω ∂μ, interval.lower ≤ p ω :=
    ae_of_all μ fun ω ↦ hinterval.1.trans (p.lower_le ω)
  have hrangeUpper : ∀ᵐ ω ∂μ, p ω ≤ interval.upper :=
    ae_of_all μ fun ω ↦ (p.le_upper ω).trans hinterval.2
  have hforward := p.realModular_scaling μ piece
    (c := (scale : ℝ)) (r := interval.lower) (s := interval.upper)
    (by exact_mod_cast hscale)
    (zero_le_one.trans interval.one_le_lower)
    (zero_le_one.trans (interval.one_le_lower.trans interval.lower_le_upper))
    hrangeLower hrangeUpper
  have hbackward := p.realModular_scaling μ piece
    (c := ((scale⁻¹ : ℚ) : ℝ)) (r := interval.lower) (s := interval.upper)
    (by exact_mod_cast inv_pos.mpr hscale)
    (zero_le_one.trans interval.one_le_lower)
    (zero_le_one.trans (interval.one_le_lower.trans interval.lower_le_upper))
    hrangeLower hrangeUpper
  apply WeightedDefect.semanticRaw_eq_of_pos_of_ratio_mem
      (WeightedDefect.Window.ofScale interval scale hscale) hpiecepos
  · exact (le_div_iff₀ hpiecepos).2 (by
      simpa [WeightedDefect.Window.ofScale, Analysis.Exponent.realModular]
        using hforward.1)
  · exact (div_le_iff₀ hpiecepos).2 (by
      simpa [WeightedDefect.Window.ofScale, Analysis.Exponent.realModular]
        using hforward.2)
  · exact (le_div_iff₀ hpiecepos).2 (by
      simpa [WeightedDefect.Window.ofScale, Analysis.Exponent.realModular]
        using hbackward.1)
  · exact (div_le_iff₀ hpiecepos).2 (by
      simpa [WeightedDefect.Window.ofScale, Analysis.Exponent.realModular]
        using hbackward.2)

/-- Every uniform cell, including a zero-mass cell, satisfies the exact
clamped weighted defect bound at the uniform mesh width. -/
theorem standard_semanticRaw_uniformPiece_le
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hinterval : interval.Contains p)
    (f : p.Space μ) (pieceTail : ℕ) (i : Fin (pieceTail + 1))
    {scale : ℚ} (hscale : 0 < scale) :
    let piece := Analysis.Exponent.uniformPiece p f interval.lower interval.upper
      pieceTail i
    WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale interval scale hscale)
      (p.realModular μ piece)
      (p.realModular μ ((scale : ℝ) • piece))
      (p.realModular μ (((scale⁻¹ : ℚ) : ℝ) • piece)) ≤
    p.realModular μ piece *
      (Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail ^ 2 *
        Real.log (scale : ℝ) ^ 2 / 4) := by
  dsimp only
  let piece := Analysis.Exponent.uniformPiece p f interval.lower interval.upper
    pieceTail i
  have hmass : 0 ≤ p.realModular μ piece := p.realModular_nonneg μ piece
  rcases hmass.eq_or_lt with hzero | hpos
  · rw [← hzero]
    simp
  · rw [standard_semanticRaw_uniformPiece_eq interval p μ hinterval f
      pieceTail i hscale
      (by simpa [piece, Analysis.Exponent.realModular] using hpos)]
    simpa [piece, Analysis.Exponent.realModular, Rat.cast_inv] using
      (Analysis.Exponent.weightedLogModularDefect_uniformPiece_le p f
        interval.lower interval.upper pieceTail i
        (by simpa [piece, Analysis.Exponent.realModular] using hpos)
        (by exact_mod_cast hscale))

/-- Summing the uniform-cell estimates gives the whole-vector mass times one
mesh-width factor. -/
theorem standard_sum_semanticRaw_uniformPiece_le
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hinterval : interval.Contains p)
    (f : p.Space μ) (pieceTail : ℕ)
    {scale : ℚ} (hscale : 0 < scale) :
    (∑ i : Fin (pieceTail + 1),
      let piece := Analysis.Exponent.uniformPiece p f interval.lower interval.upper
        pieceTail i
      WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale interval scale hscale)
        (p.realModular μ piece)
        (p.realModular μ ((scale : ℝ) • piece))
        (p.realModular μ (((scale⁻¹ : ℚ) : ℝ) • piece))) ≤
    p.realModular μ f *
      (Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail ^ 2 *
        Real.log (scale : ℝ) ^ 2 / 4) := by
  let factor :=
    Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail ^ 2 *
      Real.log (scale : ℝ) ^ 2 / 4
  calc
    _ ≤ ∑ i : Fin (pieceTail + 1),
        p.realModular μ (Analysis.Exponent.uniformPiece p f
          interval.lower interval.upper pieceTail i) * factor := by
      apply Finset.sum_le_sum
      intro i _hi
      exact standard_semanticRaw_uniformPiece_le interval p μ hinterval f
        pieceTail i hscale
    _ = (∑ i : Fin (pieceTail + 1),
        p.realModular μ (Analysis.Exponent.uniformPiece p f
          interval.lower interval.upper pieceTail i)) * factor := by
      rw [Finset.sum_mul]
    _ = p.realModular μ f * factor := by
      congr 1
      simpa only [Analysis.Exponent.realModular] using
        (Analysis.Exponent.sum_toReal_modular_uniformPiece p f
          hinterval.1 hinterval.2 pieceTail)

/-- The numerical definition of `partitionScaleMesh` forces the Gaussian
mesh factor for every enumerated scale to be at most
`epsilon / modularBound`. -/
theorem uniformStep_log_sq_div_four_le
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) (pieceTail : ℕ)
    (hstep : Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail ≤
      partitionMesh parameters scales epsilon)
    (scaleIndex : Fin scaleCount) :
    Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail ^ 2 *
        Real.log (scales.scale scaleIndex : ℝ) ^ 2 / 4 ≤
      (epsilon.value : ℝ) / modularBound parameters n := by
  let step := Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail
  let scale : ℝ := scales.scale scaleIndex
  let target : ℝ := (epsilon.value : ℝ) / modularBound parameters n
  have hstep0 : 0 ≤ step :=
    Analysis.Exponent.uniformStep_nonneg interval.lower_le_upper pieceTail
  have hmeshle : partitionMesh parameters scales epsilon ≤
      partitionScaleMesh parameters n epsilon (scales.scale scaleIndex) := by
    unfold partitionMesh
    exact Finset.inf'_le _ (Finset.mem_univ scaleIndex)
  by_cases hone : scales.scale scaleIndex = 1
  · have hscale : scale = 1 := by
      dsimp [scale]
      exact_mod_cast hone
    simp [scale, hscale]
    exact div_nonneg (by exact_mod_cast epsilon.positive.le) (by positivity)
  · have hscalePos : 0 < scale := by
      dsimp [scale]
      exact_mod_cast scales.positive scaleIndex
    have hlog : 0 < |Real.log scale| := by
      rw [abs_pos]
      apply Real.log_ne_zero_of_pos_of_ne_one hscalePos
      dsimp [scale]
      exact_mod_cast hone
    have hmodularBound : 0 < (modularBound parameters n : ℝ) := by
      exact_mod_cast modularBound_pos parameters n
    have htarget0 : 0 ≤ target := by
      exact div_nonneg (by exact_mod_cast epsilon.positive.le) hmodularBound.le
    have htarget : 0 < target := by
      exact div_pos (by exact_mod_cast epsilon.positive) hmodularBound
    have hstepBound : step ≤ (2 / |Real.log scale|) * Real.sqrt target := by
      calc
        step ≤ partitionMesh parameters scales epsilon := hstep
        _ ≤ partitionScaleMesh parameters n epsilon (scales.scale scaleIndex) :=
          hmeshle
        _ ≤ (2 / |Real.log scale|) * Real.sqrt target := by
          rw [partitionScaleMesh, if_neg hone]
          exact min_le_right _ _
    have hprod : step * |Real.log scale| ≤ 2 * Real.sqrt target := by
      calc
        step * |Real.log scale| ≤
            ((2 / |Real.log scale|) * Real.sqrt target) *
              |Real.log scale| :=
          mul_le_mul_of_nonneg_right hstepBound hlog.le
        _ = 2 * Real.sqrt target := by field_simp
    have hprod0 : 0 ≤ step * |Real.log scale| :=
      mul_nonneg hstep0 hlog.le
    have hsqrt0 : 0 ≤ Real.sqrt target := Real.sqrt_nonneg _
    have hsqrtSq : Real.sqrt target ^ 2 = target := Real.sq_sqrt htarget0
    change step ^ 2 * Real.log scale ^ 2 / 4 ≤ target
    rw [← sq_abs (Real.log scale)]
    nlinarith [sq_nonneg (step * |Real.log scale| - 2 * Real.sqrt target)]

/-- The canonical least positive piece count makes its uniform step no larger
than `partitionMesh`. -/
theorem canonicalUniformStep_le_partitionMesh
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) :
    Analysis.Exponent.uniformStep interval.lower interval.upper
        (partitionPieceTail parameters interval scales epsilon) ≤
      partitionMesh parameters scales epsilon := by
  apply Analysis.Exponent.uniformStep_le_of_width_le
  simpa only [partitionPieceTail_succ] using
    (partitionPieceCount_width_le parameters interval scales epsilon)

/-- For every scale in the finite family, the canonical uniform partition of
any vector in `B_n` has total clamped weighted defect at most `epsilon`. -/
theorem standard_canonicalUniformPartition_scale_le
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational) (f : p.Space μ) (hf : ‖f‖ ≤ (n : ℕ))
    (scaleIndex : Fin scaleCount) :
    let pieceTail := partitionPieceTail parameters interval scales epsilon
    (∑ i : Fin (pieceTail + 1),
      let piece := Analysis.Exponent.uniformPiece p f interval.lower interval.upper
        pieceTail i
      WeightedDefect.semanticRaw
        (WeightedDefect.Window.ofScale interval (scales.scale scaleIndex)
          (scales.positive scaleIndex))
        (p.realModular μ piece)
        (p.realModular μ ((scales.scale scaleIndex : ℝ) • piece))
        (p.realModular μ ((((scales.scale scaleIndex)⁻¹ : ℚ) : ℝ) • piece))) ≤
      (epsilon.value : ℝ) := by
  dsimp only
  let pieceTail := partitionPieceTail parameters interval scales epsilon
  let factor :=
    Analysis.Exponent.uniformStep interval.lower interval.upper pieceTail ^ 2 *
      Real.log (scales.scale scaleIndex : ℝ) ^ 2 / 4
  let mass := p.realModular μ f
  let bound : ℝ := modularBound parameters n
  have hsum := standard_sum_semanticRaw_uniformPiece_le interval p μ hinterval f
    pieceTail (scales.positive scaleIndex)
  have hmass : mass ≤ bound := by
    exact p.realModular_le_modularBound_of_norm_le μ parameters hparameters n f hf
  have hfactor0 : 0 ≤ factor := by
    dsimp [factor]
    positivity
  have hbound0 : 0 ≤ bound := by
    dsimp [bound]
    positivity
  have hfactor : factor ≤ (epsilon.value : ℝ) / bound := by
    exact uniformStep_log_sq_div_four_le parameters interval scales epsilon
      pieceTail (canonicalUniformStep_le_partitionMesh parameters interval scales epsilon)
      scaleIndex
  have hboundPos : 0 < bound := by
    dsimp [bound]
    exact_mod_cast modularBound_pos parameters n
  calc
    _ ≤ mass * factor := hsum
    _ ≤ bound * factor := mul_le_mul_of_nonneg_right hmass hfactor0
    _ ≤ bound * ((epsilon.value : ℝ) / bound) :=
      mul_le_mul_of_nonneg_left hfactor hbound0
    _ = (epsilon.value : ℝ) := by field_simp

/-- One canonical uniform indicator piece, packaged in the same closed ball
as the original assignment. -/
def standardUniformPieceBall
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n))
    (i : Fin (partitionPieceTail parameters interval scales epsilon + 1)) :
    ClosedBall (p.Space μ) n := by
  let x : p.Space μ := (assignment 0).1
  let piece := Analysis.Exponent.uniformPiece p |x| interval.lower interval.upper
    (partitionPieceTail parameters interval scales epsilon) i
  refine ⟨piece, ?_⟩
  exact (Analysis.Exponent.Space.norm_indicatorPart_abs_le p x
    (Analysis.Exponent.uniformCell p interval.lower interval.upper
      (partitionPieceTail parameters interval scales epsilon) i)
    (Analysis.Exponent.measurableSet_uniformCell p interval.lower interval.upper
      (partitionPieceTail parameters interval scales epsilon) i)).trans
        (assignment 0).2

/-- The target-context assignment obtained by prepending all canonical
uniform indicator pieces to the original whole-vector assignment. -/
def standardPartitionTargetAssignment
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n)) :
    (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
      (partitionTargetContext parameters n
        (partitionPieceTail parameters interval scales epsilon)) :=
  Context.prependSortsAssignment
    (standardNakanoStructure parameters p μ hparameters).toPrestructure
    (partitionPieceContext parameters n
      (partitionPieceTail parameters interval scales epsilon))
    (standardUniformPieceBall parameters interval p μ hparameters scales epsilon assignment)
    (partitionOuterContext parameters n) assignment

/-- Each canonical partition-piece variable realizes to its intended uniform
indicator piece. -/
@[simp]
theorem standard_partitionPieceTerm_realize
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n))
    (i : Fin (partitionPieceTail parameters interval scales epsilon + 1)) :
    ((partitionPieceTerm parameters n
        (partitionPieceTail parameters interval scales epsilon) i).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      (standardPartitionTargetAssignment parameters interval p μ hparameters
        scales epsilon assignment)).1 =
      Analysis.Exponent.uniformPiece p |(assignment 0).1| interval.lower
        interval.upper (partitionPieceTail parameters interval scales epsilon) i := by
  unfold partitionPieceTerm
  rw [Term.realize_variable]
  unfold standardPartitionTargetAssignment
  have hlookup := Context.Variable.lookup_inSortsPrepend_prependSortsAssignment
    (standardNakanoStructure parameters p μ hparameters).toPrestructure
    (partitionPieceContext parameters n
      (partitionPieceTail parameters interval scales epsilon))
    (standardUniformPieceBall parameters interval p μ hparameters
      scales epsilon assignment)
    (partitionOuterContext parameters n) assignment
    (Context.Variable.ofIndex i)
  exact congrArg Subtype.val hlookup

/-- The actual canonical closed-ball witness assignment has literal raw
finite-scale partition defect at most the requested `epsilon`. -/
theorem standard_rawExactPartitionDefectValue_le
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n)) :
    rawExactPartitionDefectValue parameters interval scales
        (partitionPieceTerm parameters n
          (partitionPieceTail parameters interval scales epsilon))
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        (standardPartitionTargetAssignment parameters interval p μ hparameters
          scales epsilon assignment) ≤ (epsilon.value : ℝ) := by
  unfold rawExactPartitionDefectValue
  apply Finset.sup'_le
  intro scaleIndex _hscaleIndex
  simp_rw [standard_rawWeightedValue, standard_partitionPieceTerm_realize]
  have hxnorm : ‖(assignment 0).1‖ ≤ (n : ℕ) := by
    simpa [partitionOuterContext, BanachLatticeTheory.unaryContext] using
      (assignment 0).2
  have hxabsnorm : ‖|(assignment 0).1|‖ ≤ (n : ℕ) := by
    simpa only [norm_abs_eq_norm] using hxnorm
  exact standard_canonicalUniformPartition_scale_le parameters interval p μ
    hparameters hinterval scales epsilon |(assignment 0).1|
    hxabsnorm scaleIndex

/-! ## Literal Banach-lattice decomposition on the canonical assignment -/

/-- Full-language inclusion terms evaluate to the same vector in the
standard many-ball structure. -/
@[simp]
theorem standard_partitionInclusionTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n N : BallRadius} (h : n ≤ N)
    (term : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionInclusionTerm h term).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (term.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  rfl

/-- Full-language negation terms evaluate to vector negation in the standard
many-ball structure. -/
@[simp]
theorem standard_partitionNegTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionNegTerm term).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      -(term.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  simp [partitionNegTerm, NakanoTerm.smul, standardNakanoStructure,
    standardFunctionInterpretation]

/-- Full-language addition terms evaluate to vector addition in the standard
many-ball structure. -/
@[simp]
theorem standard_partitionAddTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionAddTerm left right).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (left.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 +
      (right.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  rfl

/-- Full-language lattice-infimum terms evaluate to lattice infimum in the
standard many-ball structure. -/
@[simp]
theorem standard_partitionInfTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionInfTerm left right).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (left.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 ⊓
      (right.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  rfl

/-- Full-language absolute-value terms evaluate to lattice absolute value in
the standard many-ball structure. -/
@[simp]
theorem standard_partitionAbsTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionAbsTerm term).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      |(term.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1| := by
  rfl

/-- Full-language subtraction terms evaluate to vector subtraction in the
standard many-ball structure. -/
@[simp]
theorem standard_partitionSubTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (left right : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionSubTerm left right).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (left.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 -
      (right.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  rw [partitionSubTerm,
    standard_partitionAddTerm_realize parameters p μ hparameters,
    standard_partitionNegTerm_realize parameters p μ hparameters,
    sub_eq_add_neg]

/-- The full-language positivity-difference term has its literal vector
semantics in the standard many-ball structure. -/
@[simp]
theorem standard_partitionPositivityDifferenceTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (term : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionPositivityDifferenceTerm term).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      |(term.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1| -
      (term.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  rw [partitionPositivityDifferenceTerm,
    standard_partitionSubTerm_realize parameters p μ hparameters,
    standard_partitionAbsTerm_realize parameters p μ hparameters]

/-- The full-language component-order term has its literal vector semantics
in the standard many-ball structure. -/
@[simp]
theorem standard_partitionComponentOrderDifferenceTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (candidate whole : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionComponentOrderDifferenceTerm candidate whole).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (candidate.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 -
      ((candidate.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 ⊓
      (whole.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1) := by
  rw [partitionComponentOrderDifferenceTerm,
    standard_partitionSubTerm_realize parameters p μ hparameters,
    standard_partitionInclusionTerm_realize parameters p μ hparameters,
    standard_partitionInfTerm_realize parameters p μ hparameters]

/-- The full-language component-disjointness term has its literal vector
semantics in the standard many-ball structure. -/
@[simp]
theorem standard_partitionComponentDisjointnessTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius}
    (candidate whole : Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionComponentDisjointnessTerm candidate whole).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (candidate.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 ⊓
      ((whole.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 -
      (candidate.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1) := by
  rw [partitionComponentDisjointnessTerm,
    standard_partitionInfTerm_realize parameters p μ hparameters,
    standard_partitionInclusionTerm_realize parameters p μ hparameters,
    standard_partitionSubTerm_realize parameters p μ hparameters]

/-- The full-language left-associated sum realizes to the finite vector sum
in the standard many-ball structure. -/
@[simp]
theorem standard_partitionIteratedSumTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n : BallRadius} (k : ℕ)
    (terms : Fin (k + 1) → Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionIteratedSumTerm k terms).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      ∑ i, ((terms i).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  induction k with
  | zero => simp [partitionIteratedSumTerm]
  | succ k induction =>
      rw [partitionIteratedSumTerm]
      change
        ((partitionIteratedSumTerm k (fun i ↦ terms i.castSucc)).realize
            (standardNakanoStructure parameters p μ hparameters).toPrestructure
            assignment).1 +
          ((partitionInclusionTerm (BanachLatticeTerm.le_sumRadius k n)
            (terms (Fin.last (k + 1)))).realize
              (standardNakanoStructure parameters p μ hparameters).toPrestructure
              assignment).1 = _
      rw [induction,
        standard_partitionInclusionTerm_realize parameters p μ hparameters]
      exact (Fin.sum_univ_castSucc
        (f := fun i : Fin (k + 2) ↦ ((terms i).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment).1)).symm

/-- The full-language reconstruction-difference term realizes to the whole
vector minus the finite sum of its proposed pieces. -/
@[simp]
theorem standard_partitionReconstructionDifferenceTerm_realize
    (parameters : LanguageParameters)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    {n N : BallRadius} {pieceTail : ℕ}
    (h : BanachLatticeTerm.sumRadius pieceTail n ≤ N)
    (whole : Term (nakanoSignature parameters) domain N)
    (pieces : Fin (pieceTail + 1) →
      Term (nakanoSignature parameters) domain n)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        domain) :
    ((partitionReconstructionDifferenceTerm h whole pieces).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment).1 =
      (whole.realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 -
      ∑ i, ((pieces i).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 := by
  rw [partitionReconstructionDifferenceTerm,
    standard_partitionSubTerm_realize parameters p μ hparameters,
    standard_partitionInclusionTerm_realize parameters p μ hparameters,
    standard_partitionIteratedSumTerm_realize parameters p μ hparameters]

/-- The whole-vector coordinate in the canonical partition assignment
realizes to the original outer assignment. -/
@[simp]
theorem standard_partitionWholeTerm_realize
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n)) :
    ((partitionWholeTerm parameters n
        (partitionPieceTail parameters interval scales epsilon)).realize
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      (standardPartitionTargetAssignment parameters interval p μ hparameters
        scales epsilon assignment)).1 = (assignment 0).1 := by
  unfold partitionWholeTerm
  rw [Term.realize_variable]
  unfold standardPartitionTargetAssignment
  have hlookup := Context.Variable.lookup_prependSuffix_prependSortsAssignment
    (standardNakanoStructure parameters p μ hparameters).toPrestructure
    (partitionPieceContext parameters n
      (partitionPieceTail parameters interval scales epsilon))
    (standardUniformPieceBall parameters interval p μ hparameters
      scales epsilon assignment)
    (partitionOuterContext parameters n) assignment
    (Context.Variable.ofIndex 0)
  exact congrArg Subtype.val hlookup

/-- Dropping the prepended canonical partition pieces recovers the original
whole-vector assignment. -/
@[simp]
theorem standardPartitionTargetAssignment_drop
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n)) :
    Context.dropPrepend
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        (partitionWitnessSorts parameters n
          (partitionPieceTail parameters interval scales epsilon))
        (standardPartitionTargetAssignment parameters interval p μ hparameters
          scales epsilon assignment) = assignment := by
  unfold standardPartitionTargetAssignment
  exact Context.dropPrepend_prependSortsAssignment
    (standardNakanoStructure parameters p μ hparameters).toPrestructure
    (partitionPieceContext parameters n
      (partitionPieceTail parameters interval scales epsilon))
    (standardUniformPieceBall parameters interval p μ hparameters
      scales epsilon assignment)
    (partitionOuterContext parameters n) assignment

/-- The finite index type enumerating the literal decomposition summands is
nonempty. -/
theorem partitionDecompositionIndex_card_pos (pieceTail : ℕ) :
    0 < Fintype.card (PartitionDecompositionIndex pieceTail) := by
  rw [Fintype.card_pos_iff]
  exact ⟨Sum.inl ()⟩

/-- Every literal decomposition norm summand on the canonical indicator
assignment is bounded by the outer positivity defect. -/
theorem standard_partitionDecompositionNormTerm_le
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (sumBound : BanachLatticeTerm.sumRadius
      (partitionPieceTail parameters interval scales epsilon) n ≤ N)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n))
    (index : Fin (Fintype.card (PartitionDecompositionIndex
      (partitionPieceTail parameters interval scales epsilon)))) :
    rawNormValue parameters
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        (partitionDecompositionNormTerm parameters sumBound index).1
        ((partitionDecompositionNormTerm parameters sumBound index).2.realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          (standardPartitionTargetAssignment parameters interval p μ hparameters
            scales epsilon assignment)) ≤
      ‖|(assignment 0).1| - (assignment 0).1‖ := by
  rw [standard_rawNormValue]
  let pieceTail := partitionPieceTail parameters interval scales epsilon
  let targetAssignment :=
    standardPartitionTargetAssignment parameters interval p μ hparameters
      scales epsilon assignment
  let x : p.Space μ := (assignment 0).1
  generalize hindex :
      partitionDecompositionIndexEquivFin pieceTail index = rawIndex
  dsimp [pieceTail] at hindex
  rcases rawIndex with (_ | (pieceKind | pair))
  · unfold partitionDecompositionNormTerm
    rw [hindex]
    dsimp only
    rw [standard_partitionReconstructionDifferenceTerm_realize parameters p μ
      hparameters]
    simp_rw [standard_partitionInclusionTerm_realize parameters p μ hparameters,
      standard_partitionWholeTerm_realize,
      standard_partitionPieceTerm_realize]
    rw [Analysis.Exponent.sum_uniformPiece_eq p |x| hinterval.1 hinterval.2]
    change ‖x - |x|‖ ≤ ‖|x| - x‖
    rw [show x - |x| = -(|x| - x) by abel, norm_neg]
  · rcases pieceKind with ⟨piece, kind⟩
    fin_cases kind
    · unfold partitionDecompositionNormTerm
      rw [hindex]
      dsimp only
      change ‖((partitionPositivityDifferenceTerm
        (partitionWholeTerm parameters n pieceTail)).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          targetAssignment).1‖ ≤ _
      rw [standard_partitionPositivityDifferenceTerm_realize parameters p μ
        hparameters, standard_partitionWholeTerm_realize]
    · unfold partitionDecompositionNormTerm
      rw [hindex]
      dsimp only
      change ‖((partitionPositivityDifferenceTerm
        (partitionPieceTerm parameters n pieceTail piece)).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          targetAssignment).1‖ ≤ _
      rw [standard_partitionPositivityDifferenceTerm_realize parameters p μ
        hparameters, standard_partitionPieceTerm_realize]
      rw [abs_of_nonneg (Analysis.Exponent.uniformPiece_abs_nonneg p x
        interval.lower interval.upper pieceTail piece), sub_self, norm_zero]
      exact norm_nonneg _
    · unfold partitionDecompositionNormTerm
      rw [hindex]
      dsimp only
      change ‖((partitionComponentOrderDifferenceTerm
        (partitionPieceTerm parameters n pieceTail piece)
        (partitionWholeTerm parameters n pieceTail)).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          targetAssignment).1‖ ≤ _
      rw [standard_partitionComponentOrderDifferenceTerm_realize parameters p μ
        hparameters, standard_partitionPieceTerm_realize,
        standard_partitionWholeTerm_realize]
      simpa [Analysis.Exponent.uniformPiece] using
        (Analysis.Exponent.Space.norm_indicatorPart_abs_componentOrder_le p x
          (Analysis.Exponent.uniformCell p interval.lower interval.upper
            pieceTail piece)
          (Analysis.Exponent.measurableSet_uniformCell p interval.lower
            interval.upper pieceTail piece))
    · unfold partitionDecompositionNormTerm
      rw [hindex]
      dsimp only
      change ‖((partitionComponentDisjointnessTerm
        (partitionPieceTerm parameters n pieceTail piece)
        (partitionWholeTerm parameters n pieceTail)).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          targetAssignment).1‖ ≤ _
      rw [standard_partitionComponentDisjointnessTerm_realize parameters p μ
        hparameters, standard_partitionPieceTerm_realize,
        standard_partitionWholeTerm_realize]
      simpa [Analysis.Exponent.uniformPiece] using
        (Analysis.Exponent.Space.norm_indicatorPart_abs_componentDisjointness_le
          p x (Analysis.Exponent.uniformCell p interval.lower interval.upper
            pieceTail piece)
          (Analysis.Exponent.measurableSet_uniformCell p interval.lower
            interval.upper pieceTail piece))
  · unfold partitionDecompositionNormTerm
    rw [hindex]
    dsimp only
    change ‖((partitionInfTerm
      (partitionPieceTerm parameters n pieceTail pair.1.1)
      (partitionPieceTerm parameters n pieceTail pair.1.2)).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        targetAssignment).1‖ ≤ _
    rw [standard_partitionInfTerm_realize parameters p μ hparameters,
      standard_partitionPieceTerm_realize,
      standard_partitionPieceTerm_realize,
      Analysis.Exponent.uniformPiece_abs_inf_eq_zero p x
        interval.lower_le_upper pieceTail pair.2.ne]
    simp
    simpa [x] using p.luxemburgGauge_nonneg μ (|x| - x)

/-- The complete literal decomposition sum on the canonical assignment is
bounded by its number of summands times the outer positivity defect. -/
theorem standard_rawPartitionDecompositionValue_le
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (sumBound : BanachLatticeTerm.sumRadius
      (partitionPieceTail parameters interval scales epsilon) n ≤ N)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n)) :
    rawPartitionDecompositionValue parameters sumBound
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        (standardPartitionTargetAssignment parameters interval p μ hparameters
          scales epsilon assignment) ≤
      (Fintype.card (PartitionDecompositionIndex
          (partitionPieceTail parameters interval scales epsilon)) : ℝ) *
        ‖|(assignment 0).1| - (assignment 0).1‖ := by
  unfold rawPartitionDecompositionValue
  calc
    _ ≤ ∑ _index : Fin (Fintype.card (PartitionDecompositionIndex
          (partitionPieceTail parameters interval scales epsilon))),
        ‖|(assignment 0).1| - (assignment 0).1‖ := by
      apply Finset.sum_le_sum
      intro index _hindex
      exact standard_partitionDecompositionNormTerm_le parameters interval
        p μ hparameters hinterval scales epsilon sumBound assignment index
    _ = _ := by simp

/-! ## Explicit partition schedule and canonical satisfaction -/

/-- The canonical partition guard radius divides the requested residual
tolerance by the number of literal decomposition summands. -/
def standardPartitionGuardRadius
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon rho : PositiveRational) : PositiveRational where
  value := rho.value /
    Fintype.card (PartitionDecompositionIndex
      (partitionPieceTail parameters interval scales epsilon))
  positive := div_pos rho.positive (by
    exact_mod_cast partitionDecompositionIndex_card_pos
      (partitionPieceTail parameters interval scales epsilon))

/-- The explicit `Sigma_PD` guard schedule used by canonical Nakano
structures. -/
def standardPartitionGuardSchedule
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) : PartitionGuardSchedule :=
  fun _n _N _scaleCount scales epsilon rho ↦
    standardPartitionGuardRadius parameters interval scales epsilon rho

@[simp]
theorem standardPartitionGuardRadius_realValue
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon rho : PositiveRational) :
    ((standardPartitionGuardRadius parameters interval scales epsilon rho).value : ℝ) =
      (rho.value : ℝ) /
        Fintype.card (PartitionDecompositionIndex
          (partitionPieceTail parameters interval scales epsilon)) := by
  rw [standardPartitionGuardRadius, Rat.cast_div]
  norm_cast

/-- Multiplying the standard guard radius by the number of decomposition
summands recovers the requested residual tolerance. -/
theorem card_mul_standardPartitionGuardRadius
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon rho : PositiveRational) :
    (Fintype.card (PartitionDecompositionIndex
        (partitionPieceTail parameters interval scales epsilon)) : ℝ) *
      ((standardPartitionGuardRadius parameters interval scales epsilon rho).value : ℝ) =
        (rho.value : ℝ) := by
  rw [standardPartitionGuardRadius_realValue]
  field_simp [ne_of_gt (partitionDecompositionIndex_card_pos
    (partitionPieceTail parameters interval scales epsilon))]

/-- The literal partition target on the canonical assignment is controlled
entirely by the outer positivity defect: the partition-defect excess is zero. -/
theorem standard_rawPartitionTargetValue_le
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount)
    (epsilon : PositiveRational)
    (sumBound : BanachLatticeTerm.sumRadius
      (partitionPieceTail parameters interval scales epsilon) n ≤ N)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (partitionOuterContext parameters n)) :
    rawPartitionTargetValue parameters interval scales sumBound epsilon
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        (standardPartitionTargetAssignment parameters interval p μ hparameters
          scales epsilon assignment) ≤
      (Fintype.card (PartitionDecompositionIndex
          (partitionPieceTail parameters interval scales epsilon)) : ℝ) *
        ‖|(assignment 0).1| - (assignment 0).1‖ := by
  unfold rawPartitionTargetValue
  rw [max_eq_right]
  · simpa using standard_rawPartitionDecompositionValue_le parameters
      interval p μ hparameters hinterval scales epsilon sumBound assignment
  · apply sub_nonpos.2
    exact standard_rawExactPartitionDefectValue_le parameters interval p μ
      hparameters hinterval scales epsilon assignment

/-- Every canonical Nakano structure models the scheduled partition-defect
theory for the explicit finite-summand schedule. -/
theorem standard_models_partitionTheory
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models
      (partitionTheory parameters interval
        (standardPartitionGuardSchedule parameters interval))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atTolerance n N scaleCount scales epsilon rho sumBound =>
      rw [PartitionAxiom.condition_satisfiedBy_iff]
      intro assignment hguard
      simp only [standardPartitionGuardSchedule] at hguard
      rw [standard_rawNormValue,
        standard_fragmentationPositivityGuardTerm_val] at hguard
      let targetAssignment :=
        standardPartitionTargetAssignment parameters interval p μ hparameters
          scales epsilon assignment
      have htargetRho :
          rawPartitionTargetValue parameters interval scales sumBound epsilon
              (standardNakanoStructure parameters p μ hparameters).toPrestructure
              targetAssignment ≤ (rho.value : ℝ) := by
        apply le_of_lt
        calc
          rawPartitionTargetValue parameters interval scales sumBound epsilon
                (standardNakanoStructure parameters p μ hparameters).toPrestructure
                targetAssignment ≤
              (Fintype.card (PartitionDecompositionIndex
                (partitionPieceTail parameters interval scales epsilon)) : ℝ) *
                ‖|(assignment 0).1| - (assignment 0).1‖ :=
            standard_rawPartitionTargetValue_le parameters interval p μ
              hparameters hinterval scales epsilon sumBound assignment
          _ < (Fintype.card (PartitionDecompositionIndex
                (partitionPieceTail parameters interval scales epsilon)) : ℝ) *
              ((standardPartitionGuardRadius parameters interval scales
                epsilon rho).value : ℝ) :=
            mul_lt_mul_of_pos_left hguard (by
              exact_mod_cast partitionDecompositionIndex_card_pos
                (partitionPieceTail parameters interval scales epsilon))
          _ = (rho.value : ℝ) :=
            card_mul_standardPartitionGuardRadius parameters interval
              scales epsilon rho
      unfold partitionResidualFormula
      have hle := Formula.iInfList_realize_le
        (partitionWitnessSorts parameters n
          (partitionPieceTail parameters interval scales epsilon))
        (partitionOuterContext parameters n)
        (Formula.rawExcess
          (Connective.rawSumBound
            (partitionTargetBounds parameters interval scales sumBound epsilon))
          rho.value
          (partitionTargetFormula parameters interval scales sumBound epsilon))
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        targetAssignment
      rw [standardPartitionTargetAssignment_drop] at hle
      have hexcess :
          (Formula.rawExcess
            (Connective.rawSumBound
              (partitionTargetBounds parameters interval scales sumBound epsilon))
            rho.value
            (partitionTargetFormula parameters interval scales sumBound epsilon)).realize
              (standardNakanoStructure parameters p μ hparameters).toPrestructure
              targetAssignment = trueValue := by
        rw [Formula.realize_rawExcess,
          Connective.rawExcess_eq_trueValue_iff]
        simp only [Matrix.cons_val_zero]
        rw [partitionTargetFormula_scaledValue]
        exact htargetRho
      apply le_antisymm
      · exact hle.trans_eq hexcess
      · exact bot_le

/-- The canonical finite atomless Nakano structure with the prescribed
essential range models the complete seven-fragment scheduled core. -/
theorem standard_models_sigmaNakanoScheduledCore
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ
      (Set.Icc interval.lower interval.upper)) :
    Theory.Models
      (sigmaNakanoScheduledCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters)
        (standardLuxemburgGuardSchedule parameters)
        standardFragmentationGuardSchedule
        standardLogConvexityGuardSchedule
        (standardPartitionGuardSchedule parameters interval))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledCore_iff]
  exact ⟨standard_models_sigmaNakanoScheduledLogConvexityCore parameters interval
      p μ hμ hparameters hinterval hessential,
    standard_models_partitionTheory parameters interval p μ hparameters
      hinterval⟩

end NakanoTheory
end
end Nakano.ContinuousLogic
