import Nakano.ContinuousLogic.DecompositionType
import Nakano.ContinuousLogic.PartitionDefect
import ContinuousLogic.Elementary.ConditionApproximation

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace PartitionDecompositionType

universe x z p

/-- The decomposition-piece variables inside the formula context whose first
coordinate is the named whole. -/
def pieceTerms (parameters : LanguageParameters) {n N : BallRadius} {k : ℕ} :
    Fin (k + 1) → Term (nakanoSignature parameters)
      (DecompositionType.formulaContext (parameters := parameters) N k n) n :=
  fun i ↦ .variable (.ofIndex i.succ)

/-- The finite weighted partition defect of the decomposition pieces. -/
def partitionFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} : Formula (nakanoSignature parameters)
      (DecompositionType.formulaContext (parameters := parameters) N k n) :=
  PartitionDefect.formula parameters interval scales
    (pieceTerms parameters)

/-- The manuscript condition `PDef ≤ epsilon` on the decomposition pieces. -/
def partitionCondition (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (threshold : RationalTruthValue) :
    FormulaCondition (nakanoSignature parameters)
      (DecompositionType.formulaContext (parameters := parameters) N k n) :=
  .upper (partitionFormula parameters interval scales) threshold

/-- View a rational condition threshold as a truth value. -/
def thresholdTruthValue (threshold : RationalTruthValue) : TruthValue :=
  ⟨((threshold : ℚ) : ℝ), by
    constructor
    · exact_mod_cast threshold.2.1
    · exact_mod_cast threshold.2.2⟩

@[simp]
theorem thresholdTruthValue_coe (threshold : RationalTruthValue) :
    (thresholdTruthValue threshold : ℝ) = ((threshold : ℚ) : ℝ) :=
  rfl

/-- At a strictly subunit rational threshold, the formal upper condition is
exactly the raw finite family of manuscript inequalities. -/
theorem partitionCondition_satisfiedBy_iff_raw
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (threshold : RationalTruthValue)
    (hthreshold : ((threshold : ℚ) : ℝ) < 1)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (DecompositionType.formulaContext (parameters := parameters) N k n)) :
    (partitionCondition parameters interval scales threshold).SatisfiedBy M assignment ↔
      ∀ scaleIndex, ∑ pieceIndex,
        PartitionDefect.rawWeightedValue parameters interval scales scaleIndex M
          (pieceTerms parameters pieceIndex) assignment ≤
            ((threshold : ℚ) : ℝ) := by
  change (partitionFormula parameters interval scales).realize M assignment ≤
      thresholdTruthValue threshold ↔ _
  exact PartitionDefect.formula_realize_le_iff parameters interval scales
    (pieceTerms parameters) M assignment (thresholdTruthValue threshold) hthreshold

/-- The maximum of the decomposition defect and the positive-part violation
of `PDef ≤ epsilon`.  Its zero locus is their conjunction. -/
def combinedFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue) :
    Formula (nakanoSignature parameters)
      (DecompositionType.formulaContext (parameters := parameters) N k n) :=
  .connective (Connective.finiteSup 2) ![
    DecompositionType.formula parameters h,
    (partitionCondition parameters interval scales threshold).violationFormula]

theorem combinedFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment
      (DecompositionType.formulaContext (parameters := parameters) N k n)) :
    (combinedFormula parameters interval scales h threshold).realize M assignment =
        trueValue ↔
      (DecompositionType.formula parameters h).realize M assignment = trueValue ∧
        (partitionCondition parameters interval scales threshold).SatisfiedBy
          M assignment := by
  change Connective.finiteSup 2 ![
      (DecompositionType.formula parameters h).realize M assignment,
      ((partitionCondition parameters interval scales threshold).violationFormula).realize
        M assignment] = trueValue ↔ _
  rw [Connective.finiteSup_eq_trueValue_iff]
  constructor
  · intro hall
    exact ⟨hall 0,
      (FormulaCondition.violationFormula_realize_eq_trueValue_iff
        (partitionCondition parameters interval scales threshold) M assignment).mp
          (hall 1)⟩
  · rintro ⟨hdecomposition, hpartition⟩ i
    fin_cases i
    · exact hdecomposition
    · exact (FormulaCondition.violationFormula_realize_eq_trueValue_iff
        (partitionCondition parameters interval scales threshold) M assignment).mpr
          hpartition

/-- The combined formula as a parameterized formula over the fixed whole. -/
def parameterizedFormula (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue) :
    ParameterizedFormula (nakanoSignature parameters)
      (DecompositionType.WholeParameter.{p} N)
      (DecompositionType.pieceContext (parameters := parameters) k n) where
  formulaArity := k + 2
  formulaDomain :=
    DecompositionType.formulaContext (parameters := parameters) N k n
  source := DecompositionType.source.{p} parameters k
  formula := combinedFormula parameters interval scales h threshold

/-- The reciprocal approximations to exact simultaneous decomposition and
partition-defect satisfaction. -/
def reciprocalCondition (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue) (q : ℕ) :
    ParameterizedFormulaCondition (nakanoSignature parameters)
      (DecompositionType.WholeParameter.{p} N)
      (DecompositionType.pieceContext (parameters := parameters) k n) :=
  (parameterizedFormula.{p} parameters interval scales h threshold).upperReciprocal q

@[simp]
theorem parameterizedFormula_assignment
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue)
    (M : Prestructure (nakanoSignature parameters)) (whole : M.Carrier N)
    (pieces : M.Assignment
      (DecompositionType.pieceContext (parameters := parameters) k n)) :
    (parameterizedFormula.{p} parameters interval scales h threshold).exact.assignment M
        (DecompositionType.wholeParameterInterpretation M whole) pieces =
      Fin.cons whole pieces := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rfl
  · rfl

theorem exact_satisfiedBy_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue)
    (M : Prestructure (nakanoSignature parameters)) (whole : M.Carrier N)
    (pieces : M.Assignment
      (DecompositionType.pieceContext (parameters := parameters) k n)) :
    (parameterizedFormula.{p} parameters interval scales h threshold).exact.SatisfiedBy M
        (DecompositionType.wholeParameterInterpretation M whole) pieces ↔
      (DecompositionType.formula parameters h).realize M (Fin.cons whole pieces) =
          trueValue ∧
        (partitionCondition (k := k) parameters interval scales threshold).SatisfiedBy M
          (Fin.cons whole pieces) := by
  change (FormulaCondition.exact
      (combinedFormula parameters interval scales h threshold)).SatisfiedBy M
      ((parameterizedFormula.{p} parameters interval scales h threshold).exact.assignment M
        (DecompositionType.wholeParameterInterpretation M whole) pieces) ↔ _
  rw [FormulaCondition.exact_satisfiedBy_iff,
    parameterizedFormula_assignment,
    combinedFormula_realize_eq_trueValue_iff]
  rfl

theorem sequenceFinitelySatisfiable_iff_forall
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue)
    (M : Prestructure (nakanoSignature parameters)) (whole : M.Carrier N) :
    TuplePartialType.SequenceFinitelySatisfiableIn
        (reciprocalCondition.{p} parameters interval scales h threshold) M
        (DecompositionType.wholeParameterInterpretation M whole) ↔
      ∀ q, ∃ pieces : M.Assignment
          (DecompositionType.pieceContext (parameters := parameters) k n),
        (reciprocalCondition.{p} parameters interval scales h threshold q).SatisfiedBy M
          (DecompositionType.wholeParameterInterpretation M whole) pieces := by
  constructor
  · intro hfinite q
    obtain ⟨pieces, hpieces⟩ := hfinite {q}
    exact ⟨pieces, hpieces q (by simp)⟩
  · intro hall indices
    obtain ⟨pieces, hpieces⟩ := hall (indices.sup id)
    refine ⟨pieces, ?_⟩
    intro index hindex
    apply ParameterizedFormula.upperReciprocal_satisfiedBy_of_le
      (parameterizedFormula.{p} parameters interval scales h threshold) M
      (DecompositionType.wholeParameterInterpretation M whole) pieces
      (Finset.le_sup (f := id) hindex)
    exact hpieces

theorem AlephOneSaturatedExtension.realizes_exact
    {M : Structure.{0, 0, 0, x} (nakanoSignature parameters)}
    (extension : AlephOneSaturatedExtension.{0, 0, 0, x, z} M)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue) (whole : M.Carrier N)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (reciprocalCondition.{z} parameters interval scales h threshold) M.toPrestructure
      (DecompositionType.wholeParameterInterpretation M.toPrestructure whole)) :
    ∃ pieces : extension.target.toPrestructure.Assignment
        (DecompositionType.pieceContext (parameters := parameters) k n),
      (parameterizedFormula.{z} parameters interval scales h threshold).exact.SatisfiedBy
        extension.target.toPrestructure
        (fun sort name ↦ extension.embedding sort
          (DecompositionType.wholeParameterInterpretation M.toPrestructure whole sort name))
        pieces := by
  letI : Countable
      (Σ sort : (nakanoSignature parameters).SortType,
        DecompositionType.WholeParameter.{z} N sort) := by
    change Countable
      (Σ sort : BallRadius, DecompositionType.WholeParameter.{z} N sort)
    exact DecompositionType.wholeParameterSigmaCountable N
  exact extension.realizes_source_exact_of_reciprocal
    (DecompositionType.wholeParameterInterpretation M.toPrestructure whole)
    (parameterizedFormula.{z} parameters interval scales h threshold) hfinite

theorem AlephOneSaturatedExtension.realizes_decomposition_and_partition
    {M : Structure.{0, 0, 0, x} (nakanoSignature parameters)}
    (extension : AlephOneSaturatedExtension.{0, 0, 0, x, z} M)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue) (whole : M.Carrier N)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (reciprocalCondition.{z} parameters interval scales h threshold) M.toPrestructure
      (DecompositionType.wholeParameterInterpretation M.toPrestructure whole)) :
    ∃ pieces : extension.target.toPrestructure.Assignment
        (DecompositionType.pieceContext (parameters := parameters) k n),
      (DecompositionType.formula parameters h).realize extension.target.toPrestructure
          (Fin.cons (extension.embedding N whole) pieces) = trueValue ∧
        (partitionCondition (k := k) parameters interval scales threshold).SatisfiedBy
          extension.target.toPrestructure
          (Fin.cons (extension.embedding N whole) pieces) := by
  obtain ⟨pieces, hpieces⟩ :=
    Nakano.ContinuousLogic.PartitionDecompositionType.AlephOneSaturatedExtension.realizes_exact
      extension interval scales h threshold whole hfinite
  refine ⟨pieces, (exact_satisfiedBy_iff parameters interval scales h threshold
    extension.target.toPrestructure (extension.embedding N whole) pieces).mp ?_⟩
  have hparameter :
      (fun sort name ↦ extension.embedding sort
        (DecompositionType.wholeParameterInterpretation M.toPrestructure whole sort name)) =
      DecompositionType.wholeParameterInterpretation extension.target.toPrestructure
        (extension.embedding N whole) := by
    funext sort name
    rcases name with ⟨⟨hsort⟩⟩
    cases hsort
    rfl
  rw [← hparameter]
  exact hpieces

/-- Raw manuscript-value form of the combined saturation theorem. -/
theorem AlephOneSaturatedExtension.realizes_decomposition_and_raw_partition
    {M : Structure.{0, 0, 0, x} (nakanoSignature parameters)}
    (extension : AlephOneSaturatedExtension.{0, 0, 0, x, z} M)
    (interval : WeightedDefect.ExponentInterval) {n N : BallRadius}
    {scaleCount : ℕ} (scales : PartitionDefect.ScaleFamily n N scaleCount)
    {k : ℕ} (h : BanachLatticeTerm.sumRadius k n ≤ N)
    (threshold : RationalTruthValue)
    (hthreshold : ((threshold : ℚ) : ℝ) < 1) (whole : M.Carrier N)
    (hfinite : TuplePartialType.SequenceFinitelySatisfiableIn
      (reciprocalCondition.{z} parameters interval scales h threshold) M.toPrestructure
      (DecompositionType.wholeParameterInterpretation M.toPrestructure whole)) :
    ∃ pieces : extension.target.toPrestructure.Assignment
        (DecompositionType.pieceContext (parameters := parameters) k n),
      (DecompositionType.formula parameters h).realize extension.target.toPrestructure
          (Fin.cons (extension.embedding N whole) pieces) = trueValue ∧
        ∀ scaleIndex, ∑ pieceIndex,
          PartitionDefect.rawWeightedValue parameters interval scales scaleIndex
            extension.target.toPrestructure
            (pieceTerms (n := n) (N := N) (k := k) parameters pieceIndex)
            (Fin.cons (extension.embedding N whole) pieces) ≤
              ((threshold : ℚ) : ℝ) := by
  obtain ⟨pieces, hdecomposition, hpartition⟩ :=
    Nakano.ContinuousLogic.PartitionDecompositionType.AlephOneSaturatedExtension.realizes_decomposition_and_partition
      extension interval scales h threshold whole hfinite
  refine ⟨pieces, hdecomposition, ?_⟩
  exact (partitionCondition_satisfiedBy_iff_raw (k := k) parameters interval scales threshold
    hthreshold extension.target.toPrestructure
    (Fin.cons (extension.embedding N whole) pieces)).mp hpartition

end PartitionDecompositionType

end

end Nakano.ContinuousLogic
