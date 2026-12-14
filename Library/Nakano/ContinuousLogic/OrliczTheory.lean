import Nakano.ContinuousLogic.NakanoTheory

/-!
# The remaining scheduled Orlicz-lattice clauses

This module compiles guarded disjoint additivity `(OL4)` and both directions
of the Luxemburg-gauge relation `(OL5)`.  Every guard schedule is explicit
syntax data.  No theorem asserting that a schedule works in a concrete
Nakano lattice is assumed here.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

/-- A uniform raw bound for
`|Theta(f + g) - Theta(f) - Theta(g)|` when the two source modular values
have bound `sourceBound` and the sum has bound `targetBound`. -/
def rawAdditivityDefectBound (sourceBound targetBound : ℝ) : ℝ :=
  targetBound + 2 * sourceBound

/-- The normalized absolute modular-additivity defect. -/
def rawAdditivityDefectConnective
    (sourceBound targetBound : ℝ) : Connective 3 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (|targetBound * (values 2 : ℝ) -
          sourceBound * (values 0 : ℝ) -
          sourceBound * (values 1 : ℝ)| /
        rawAdditivityDefectBound sourceBound targetBound))
    (continuous_clampTruthValue.comp <| by
      have htarget : Continuous (fun values : Fin 3 → TruthValue ↦
          targetBound * (values 2 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 2))
      have hfirst : Continuous (fun values : Fin 3 → TruthValue ↦
          sourceBound * (values 0 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0))
      have hsecond : Continuous (fun values : Fin 3 → TruthValue ↦
          sourceBound * (values 1 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 1))
      exact ((htarget.sub hfirst).sub hsecond).abs.div_const _)

@[simp]
theorem rawAdditivityDefectConnective_apply
    (sourceBound targetBound : ℝ) (values : Fin 3 → TruthValue) :
    rawAdditivityDefectConnective sourceBound targetBound values =
      clampTruthValue
        (|targetBound * (values 2 : ℝ) -
            sourceBound * (values 0 : ℝ) -
            sourceBound * (values 1 : ℝ)| /
          rawAdditivityDefectBound sourceBound targetBound) :=
  rfl

theorem rawAdditivityDefectBound_pos {sourceBound targetBound : ℝ}
    (hsource : 0 < sourceBound) (htarget : 0 < targetBound) :
    0 < rawAdditivityDefectBound sourceBound targetBound := by
  unfold rawAdditivityDefectBound
  positivity

/-- The normalizing clamp in the additivity connective loses no information:
multiplying its value by the declared raw bound recovers the absolute defect
exactly. -/
theorem rawAdditivityDefectConnective_scaledValue
    (sourceBound targetBound : ℝ)
    (hsource : 0 < sourceBound) (htarget : 0 < targetBound)
    (values : Fin 3 → TruthValue) :
    rawAdditivityDefectBound sourceBound targetBound *
        (rawAdditivityDefectConnective sourceBound targetBound values : ℝ) =
      |targetBound * (values 2 : ℝ) -
        sourceBound * (values 0 : ℝ) -
        sourceBound * (values 1 : ℝ)| := by
  let raw := targetBound * (values 2 : ℝ) -
    sourceBound * (values 0 : ℝ) - sourceBound * (values 1 : ℝ)
  let bound := rawAdditivityDefectBound sourceBound targetBound
  have hbound : 0 < bound := rawAdditivityDefectBound_pos hsource htarget
  have ht0 : 0 ≤ targetBound * (values 2 : ℝ) :=
    mul_nonneg htarget.le (values 2).property.1
  have ht1 : targetBound * (values 2 : ℝ) ≤ targetBound :=
    mul_le_of_le_one_right htarget.le (values 2).property.2
  have hs00 : 0 ≤ sourceBound * (values 0 : ℝ) :=
    mul_nonneg hsource.le (values 0).property.1
  have hs01 : sourceBound * (values 0 : ℝ) ≤ sourceBound :=
    mul_le_of_le_one_right hsource.le (values 0).property.2
  have hs10 : 0 ≤ sourceBound * (values 1 : ℝ) :=
    mul_nonneg hsource.le (values 1).property.1
  have hs11 : sourceBound * (values 1 : ℝ) ≤ sourceBound :=
    mul_le_of_le_one_right hsource.le (values 1).property.2
  have hraw : |raw| ≤ bound := by
    rw [abs_le]
    constructor <;> unfold raw bound rawAdditivityDefectBound <;> linarith
  have hratio0 : 0 ≤ |raw| / bound := div_nonneg (abs_nonneg _) hbound.le
  have hratio1 : |raw| / bound ≤ 1 := (div_le_one hbound).2 hraw
  rw [rawAdditivityDefectConnective_apply]
  change bound * (clampTruthValue (|raw| / bound) : ℝ) = |raw|
  rw [PartitionDefect.coe_clampTruthValue_eq_self hratio0 hratio1]
  exact (mul_div_cancel₀ _ hbound.ne').trans rfl

/-- The literal `|| |f| inf |g| ||` guard term in `B_(2n)`. -/
def disjointnessGuardTerm (parameters : LanguageParameters) (n : BallRadius) :
    Term (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n)
      (n + n) :=
  BanachLatticeTerm.toNakano parameters
    (BanachLatticeTerm.inf
      (BanachLatticeTerm.abs
        (.variable (.ofIndex 0) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n))
      (BanachLatticeTerm.abs
        (.variable (.ofIndex 1) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n)))

/-- The normalized norm of the `(OL4)` disjointness guard. -/
def disjointnessGuardFormula (parameters : LanguageParameters) (n : BallRadius) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  BanachLatticeFormula.toNakano parameters
    (BanachLatticeFormula.norm
      (BanachLatticeTerm.inf
        (BanachLatticeTerm.abs
          (.variable (.ofIndex 0) : Term banachLatticeSignature
            (BanachLatticeTheory.binaryContext n) n))
        (BanachLatticeTerm.abs
          (.variable (.ofIndex 1) : Term banachLatticeSignature
            (BanachLatticeTheory.binaryContext n) n))))

@[simp]
theorem disjointnessGuardFormula_realize
    (parameters : LanguageParameters) (n : BallRadius)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    (disjointnessGuardFormula parameters n).realize M assignment =
      M.predicateInterpretation (.norm (n + n))
        (fun _ ↦ (disjointnessGuardTerm parameters n).realize M assignment) := by
  simp only [disjointnessGuardFormula,
    BanachLatticeFormula.realize_toNakano, BanachLatticeFormula.norm,
    Formula.realize, banachLatticeReduct, disjointnessGuardTerm,
    BanachLatticeTerm.realize_toNakano]

/-- The sum term `f + g`, included into the manuscript's selected ambient
sort `B_m`. -/
def disjointAdditivitySumTerm (parameters : LanguageParameters)
    {n m : BallRadius} (h : n + n ≤ m) :
    Term (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) m :=
  BanachLatticeTerm.toNakano parameters
    (BanachLatticeTerm.inclusion h
      (BanachLatticeTerm.add
        (.variable (.ofIndex 0) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n)
        (.variable (.ofIndex 1) : Term banachLatticeSignature
          (BanachLatticeTheory.binaryContext n) n)))

/-- The normalized three-value modular-additivity defect. -/
def disjointAdditivityTargetFormula (parameters : LanguageParameters)
    {n m : BallRadius} (h : n + n ≤ m) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  let left : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 0)
  let right : Term (nakanoSignature parameters)
      (BanachLatticeTheory.binaryContext n) n := .variable (.ofIndex 1)
  .connective
    (rawAdditivityDefectConnective (modularBound parameters n)
      (modularBound parameters m))
    ![modularFormula left, modularFormula right,
      modularFormula (disjointAdditivitySumTerm parameters h)]

theorem disjointAdditivityTargetFormula_scaledValue
    (parameters : LanguageParameters) {n m : BallRadius} (h : n + n ≤ m)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    rawAdditivityDefectBound (modularBound parameters n)
        (modularBound parameters m) *
      ((disjointAdditivityTargetFormula parameters h).realize M assignment : ℝ) =
        |rawModularValue parameters M m
            ((disjointAdditivitySumTerm parameters h).realize M assignment) -
          rawModularValue parameters M n (assignment 0) -
          rawModularValue parameters M n (assignment 1)| := by
  rw [disjointAdditivityTargetFormula]
  change rawAdditivityDefectBound _ _ *
      (rawAdditivityDefectConnective _ _ ![
        M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0),
        M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1),
        M.predicateInterpretation (.modular m) (fun _ ↦
          (disjointAdditivitySumTerm parameters h).realize M assignment)] : ℝ) = _
  have hscaled := rawAdditivityDefectConnective_scaledValue
    (modularBound parameters n : ℝ) (modularBound parameters m : ℝ)
    (by exact_mod_cast modularBound_pos parameters n)
    (by exact_mod_cast modularBound_pos parameters m)
    ![M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0),
      M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1),
      M.predicateInterpretation (.modular m) (fun _ ↦
        (disjointAdditivitySumTerm parameters h).realize M assignment)]
  rw [hscaled]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change |(modularBound parameters m : ℝ) *
      (M.predicateInterpretation (.modular m) (fun _ ↦
        (disjointAdditivitySumTerm parameters h).realize M assignment) : ℝ) -
      (modularBound parameters n : ℝ) *
        (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0) : ℝ) -
      (modularBound parameters n : ℝ) *
        (M.predicateInterpretation (.modular n) (fun _ ↦ assignment 1) : ℝ)| = _
  rfl

/-- One scheduled `(OL4)` clause. -/
def disjointAdditivityFormula (parameters : LanguageParameters)
    {n m : BallRadius} (h : n + n ≤ m) (rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.binaryContext n) :=
  Formula.scheduledMultiGuard (L := nakanoSignature parameters)
    (BanachLatticeTheory.binaryContext n) []
    (fun _ : Fin 1 ↦ (((n + n : BallRadius) : ℕ) : ℝ)) sigma.value
    ![disjointnessGuardFormula parameters n]
    (rawAdditivityDefectBound (modularBound parameters n)
      (modularBound parameters m)) rho.value
    (disjointAdditivityTargetFormula parameters h)

theorem disjointAdditivityFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters) {n m : BallRadius} (h : n + n ≤ m)
    (rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.binaryContext n)) :
    (disjointAdditivityFormula parameters h rho sigma).realize M assignment =
        trueValue ↔
      rawNormValue parameters M (n + n)
          ((disjointnessGuardTerm parameters n).realize M assignment) <
          (sigma.value : ℝ) →
        |rawModularValue parameters M m
            ((disjointAdditivitySumTerm parameters h).realize M assignment) -
          rawModularValue parameters M n (assignment 0) -
          rawModularValue parameters M n (assignment 1)| ≤
            (rho.value : ℝ) := by
  rw [disjointAdditivityFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_one, Matrix.cons_val_zero, List.length_nil,
    Context.prepend, Formula.iInfList, Formula.realize_rawExcess,
    Connective.rawExcess_eq_trueValue_iff,
    disjointnessGuardFormula_realize]
  rw [← disjointAdditivityTargetFormula_scaledValue parameters h M assignment]
  rfl

/-- Syntactic guard schedules for `(OL4)`. -/
abbrev DisjointAdditivityGuardSchedule :=
  BallRadius → BallRadius → PositiveRational → PositiveRational

/-- Countable codes for all scheduled `(OL4)` clauses. -/
inductive DisjointAdditivityAxiom : Type
  | atTolerance (n m : BallRadius) (h : n + n ≤ m)
      (rho : PositiveRational)
  deriving Countable

def DisjointAdditivityAxiom.condition (parameters : LanguageParameters)
    (schedule : DisjointAdditivityGuardSchedule) :
    DisjointAdditivityAxiom → ClosedCondition (nakanoSignature parameters)
  | .atTolerance n m h rho =>
      universalExactCondition (BanachLatticeTheory.binaryContext n)
        (disjointAdditivityFormula parameters h rho (schedule n m rho))

def disjointAdditivityTheory (parameters : LanguageParameters)
    (schedule : DisjointAdditivityGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  Set.range (DisjointAdditivityAxiom.condition parameters schedule)

theorem disjointAdditivityTheory_countable (parameters : LanguageParameters)
    (schedule : DisjointAdditivityGuardSchedule) :
    Set.Countable (disjointAdditivityTheory parameters schedule) :=
  Set.countable_range _

theorem DisjointAdditivityAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (schedule : DisjointAdditivityGuardSchedule)
    (n m : BallRadius) (h : n + n ≤ m) (rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters)) :
    (DisjointAdditivityAxiom.condition parameters schedule
      (.atTolerance n m h rho)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.binaryContext n),
        rawNormValue parameters M (n + n)
            ((disjointnessGuardTerm parameters n).realize M assignment) <
            ((schedule n m rho).value : ℝ) →
          |rawModularValue parameters M m
              ((disjointAdditivitySumTerm parameters h).realize M assignment) -
            rawModularValue parameters M n (assignment 0) -
            rawModularValue parameters M n (assignment 1)| ≤
              (rho.value : ℝ) := by
  rw [DisjointAdditivityAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    disjointAdditivityFormula_realize_eq_trueValue_iff parameters h rho
      (schedule n m rho) M assignment

/-- A positive normalizing bound for the raw threshold defect
`(bound * value - threshold)_+`. -/
def rawThresholdDefectBound (bound threshold : ℝ) : ℝ :=
  bound + |threshold| + 1

/-- A normalized raw threshold defect.  The extra `|threshold| + 1` in the
normalizer makes the construction valid for every real threshold; the Orlicz
applications use positive thresholds. -/
def rawThresholdDefectConnective (bound threshold : ℝ) : Connective 1 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (max (bound * (values 0 : ℝ) - threshold) 0 /
        rawThresholdDefectBound bound threshold))
    (continuous_clampTruthValue.comp <| by
      exact (((continuous_const.mul
        (continuous_subtype_val.comp (continuous_apply 0))).sub
          continuous_const).max continuous_const).div_const _)

@[simp]
theorem rawThresholdDefectConnective_apply (bound threshold : ℝ)
    (values : Fin 1 → TruthValue) :
    rawThresholdDefectConnective bound threshold values =
      clampTruthValue
        (max (bound * (values 0 : ℝ) - threshold) 0 /
          rawThresholdDefectBound bound threshold) :=
  rfl

theorem rawThresholdDefectBound_pos {bound threshold : ℝ}
    (hbound : 0 ≤ bound) : 0 < rawThresholdDefectBound bound threshold := by
  unfold rawThresholdDefectBound
  positivity

theorem rawThresholdDefectConnective_scaledValue
    (bound threshold : ℝ) (hbound : 0 ≤ bound)
    (values : Fin 1 → TruthValue) :
    rawThresholdDefectBound bound threshold *
        (rawThresholdDefectConnective bound threshold values : ℝ) =
      max (bound * (values 0 : ℝ) - threshold) 0 := by
  let defect := max (bound * (values 0 : ℝ) - threshold) 0
  let normalizer := rawThresholdDefectBound bound threshold
  have hnormalizer : 0 < normalizer :=
    rawThresholdDefectBound_pos hbound
  have hmul : bound * (values 0 : ℝ) ≤ bound :=
    mul_le_of_le_one_right hbound (values 0).property.2
  have hdefect0 : 0 ≤ defect := le_max_right _ _
  have hdefect : defect ≤ normalizer := by
    apply max_le
    · unfold normalizer rawThresholdDefectBound
      linarith [neg_le_abs threshold]
    · exact hnormalizer.le
  have hratio0 : 0 ≤ defect / normalizer :=
    div_nonneg hdefect0 hnormalizer.le
  have hratio1 : defect / normalizer ≤ 1 :=
    (div_le_one hnormalizer).2 hdefect
  rw [rawThresholdDefectConnective_apply]
  change normalizer * (clampTruthValue (defect / normalizer) : ℝ) = defect
  rw [PartitionDefect.coe_clampTruthValue_eq_self hratio0 hratio1]
  exact mul_div_cancel₀ _ hnormalizer.ne'

/-- Apply a normalized raw threshold defect to a formula. -/
def rawThresholdDefectFormula {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (bound threshold : ℝ)
    (formula : Formula (nakanoSignature parameters) domain) :
    Formula (nakanoSignature parameters) domain :=
  .connective (rawThresholdDefectConnective bound threshold) ![formula]

theorem rawThresholdDefectFormula_scaledValue
    {parameters : LanguageParameters} {arity : ℕ}
    {domain : Context (nakanoSignature parameters) arity}
    (bound threshold : ℝ) (hbound : 0 ≤ bound)
    (formula : Formula (nakanoSignature parameters) domain)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment domain) :
    rawThresholdDefectBound bound threshold *
        ((rawThresholdDefectFormula bound threshold formula).realize
          M assignment : ℝ) =
      max (bound * (formula.realize M assignment : ℝ) - threshold) 0 := by
  change rawThresholdDefectBound bound threshold *
      (rawThresholdDefectConnective bound threshold
        ![formula.realize M assignment] : ℝ) = _
  exact rawThresholdDefectConnective_scaledValue bound threshold hbound _

private theorem max_sub_zero_lt_iff {left right error : ℝ}
    (herror : 0 < error) :
    max (left - right) 0 < error ↔ left < right + error := by
  rw [max_lt_iff]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    exact ⟨by linarith, herror⟩

private theorem max_sub_zero_le_iff {left right error : ℝ}
    (herror : 0 ≤ error) :
    max (left - right) 0 ≤ error ↔ left ≤ right + error := by
  rw [max_le_iff]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    exact ⟨by linarith, herror⟩

/-- The literal scalar term `lambda⁻¹ f` used in both `(OL5)` directions. -/
def luxemburgScaledTerm (parameters : LanguageParameters)
    (scale : PositiveDyadic) {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) :
    Term (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) m :=
  NakanoTerm.smul scale.value⁻¹ n m hscale (.variable (.ofIndex 0))

/-- The normalized source norm formula in the full language. -/
def sourceNormFormula (parameters : LanguageParameters) (n : BallRadius) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  BanachLatticeFormula.toNakano parameters
    (BanachLatticeFormula.norm
      (.variable (.ofIndex 0) : Term banachLatticeSignature
        (BanachLatticeTheory.unaryContext n) n))

@[simp]
theorem sourceNormFormula_realize (parameters : LanguageParameters)
    (n : BallRadius) (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    (sourceNormFormula parameters n).realize M assignment =
      M.predicateInterpretation (.norm n) (fun _ ↦ assignment 0) := by
  rw [sourceNormFormula, BanachLatticeFormula.realize_toNakano]
  rfl

/-- The normalized defect `(||f|| - lambda)_+`. -/
def luxemburgNormDefectFormula (parameters : LanguageParameters)
    (scale : PositiveDyadic) (n : BallRadius) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  rawThresholdDefectFormula (n : ℕ) scale.value
    (sourceNormFormula parameters n)

/-- The normalized defect `(Theta(lambda⁻¹ f) - 1)_+`. -/
def luxemburgModularDefectFormula (parameters : LanguageParameters)
    (scale : PositiveDyadic) {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  rawThresholdDefectFormula (modularBound parameters m) 1
    (modularFormula (luxemburgScaledTerm parameters scale hscale))

theorem luxemburgNormDefectFormula_scaledValue
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    (n : BallRadius) (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    rawThresholdDefectBound (n : ℕ) scale.value *
        ((luxemburgNormDefectFormula parameters scale n).realize
          M assignment : ℝ) =
      max (rawNormValue parameters M n (assignment 0) -
        (scale.value : ℝ)) 0 := by
  rw [luxemburgNormDefectFormula,
    rawThresholdDefectFormula_scaledValue]
  · simp only [sourceNormFormula_realize, rawNormValue]
  · positivity

theorem luxemburgModularDefectFormula_scaledValue
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    rawThresholdDefectBound (modularBound parameters m) 1 *
        ((luxemburgModularDefectFormula parameters scale hscale).realize
          M assignment : ℝ) =
      max (rawModularValue parameters M m
        ((luxemburgScaledTerm parameters scale hscale).realize M assignment) - 1) 0 := by
  rw [luxemburgModularDefectFormula,
    rawThresholdDefectFormula_scaledValue]
  · simp only [modularFormula, Formula.realize, rawModularValue]
  · positivity

/-- The scheduled forward implication in `(OL5)`. -/
def luxemburgForwardFormula (parameters : LanguageParameters)
    (scale : PositiveDyadic) {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) (rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  Formula.scheduledMultiGuard (L := nakanoSignature parameters)
    (BanachLatticeTheory.unaryContext n) []
    (fun _ : Fin 1 ↦ rawThresholdDefectBound (n : ℕ) scale.value)
    sigma.value ![luxemburgNormDefectFormula parameters scale n]
    (rawThresholdDefectBound (modularBound parameters m) 1) rho.value
    (luxemburgModularDefectFormula parameters scale hscale)

/-- The scheduled reverse implication in `(OL5)`. -/
def luxemburgReverseFormula (parameters : LanguageParameters)
    (scale : PositiveDyadic) {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) (rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters) (BanachLatticeTheory.unaryContext n) :=
  Formula.scheduledMultiGuard (L := nakanoSignature parameters)
    (BanachLatticeTheory.unaryContext n) []
    (fun _ : Fin 1 ↦
      rawThresholdDefectBound (modularBound parameters m) 1)
    sigma.value ![luxemburgModularDefectFormula parameters scale hscale]
    (rawThresholdDefectBound (n : ℕ) scale.value) rho.value
    (luxemburgNormDefectFormula parameters scale n)

theorem luxemburgForwardFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) (rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    (luxemburgForwardFormula parameters scale hscale rho sigma).realize
        M assignment = trueValue ↔
      rawNormValue parameters M n (assignment 0) <
          (scale.value : ℝ) + (sigma.value : ℝ) →
        rawModularValue parameters M m
            ((luxemburgScaledTerm parameters scale hscale).realize M assignment) ≤
          1 + (rho.value : ℝ) := by
  rw [luxemburgForwardFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_one, Matrix.cons_val_zero, List.length_nil,
    Context.prepend, Formula.iInfList, Formula.realize_rawExcess,
    Connective.rawExcess_eq_trueValue_iff]
  rw [luxemburgNormDefectFormula_scaledValue,
    luxemburgModularDefectFormula_scaledValue]
  constructor
  · intro h hguard
    exact (max_sub_zero_le_iff rho.realValue_pos.le).mp
      (h ((max_sub_zero_lt_iff sigma.realValue_pos).mpr hguard))
  · intro h hguard
    exact (max_sub_zero_le_iff rho.realValue_pos.le).mpr
      (h ((max_sub_zero_lt_iff sigma.realValue_pos).mp hguard))

theorem luxemburgReverseFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) (rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (BanachLatticeTheory.unaryContext n)) :
    (luxemburgReverseFormula parameters scale hscale rho sigma).realize
        M assignment = trueValue ↔
      rawModularValue parameters M m
          ((luxemburgScaledTerm parameters scale hscale).realize M assignment) <
          1 + (sigma.value : ℝ) →
        rawNormValue parameters M n (assignment 0) ≤
          (scale.value : ℝ) + (rho.value : ℝ) := by
  rw [luxemburgReverseFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_one, Matrix.cons_val_zero, List.length_nil,
    Context.prepend, Formula.iInfList, Formula.realize_rawExcess,
    Connective.rawExcess_eq_trueValue_iff]
  rw [luxemburgModularDefectFormula_scaledValue,
    luxemburgNormDefectFormula_scaledValue]
  constructor
  · intro h hguard
    exact (max_sub_zero_le_iff rho.realValue_pos.le).mp
      (h ((max_sub_zero_lt_iff sigma.realValue_pos).mpr hguard))
  · intro h hguard
    exact (max_sub_zero_le_iff rho.realValue_pos.le).mpr
      (h ((max_sub_zero_lt_iff sigma.realValue_pos).mp hguard))

/-- The two directions of `(OL5)`. -/
inductive LuxemburgDirection : Type
  | forward
  | reverse
  deriving Countable

/-- Explicit syntax-level schedules for both `(OL5)` directions. -/
abbrev LuxemburgGuardSchedule :=
  LuxemburgDirection → PositiveDyadic → BallRadius → BallRadius →
    PositiveRational → PositiveRational

/-- Countable codes for the scheduled Luxemburg-gauge clauses. -/
inductive LuxemburgGaugeAxiom : Type
  | atTolerance (direction : LuxemburgDirection) (scale : PositiveDyadic)
      (n m : BallRadius)
      (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
        ((m : ℕ) : ℚ≥0))
      (rho : PositiveRational)
  deriving Countable

def LuxemburgGaugeAxiom.condition (parameters : LanguageParameters)
    (schedule : LuxemburgGuardSchedule) :
    LuxemburgGaugeAxiom → ClosedCondition (nakanoSignature parameters)
  | .atTolerance .forward scale n m hscale rho =>
      universalExactCondition (BanachLatticeTheory.unaryContext n)
        (luxemburgForwardFormula parameters scale hscale rho
          (schedule .forward scale n m rho))
  | .atTolerance .reverse scale n m hscale rho =>
      universalExactCondition (BanachLatticeTheory.unaryContext n)
        (luxemburgReverseFormula parameters scale hscale rho
          (schedule .reverse scale n m rho))

def luxemburgGaugeTheory (parameters : LanguageParameters)
    (schedule : LuxemburgGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  Set.range (LuxemburgGaugeAxiom.condition parameters schedule)

theorem luxemburgGaugeTheory_countable (parameters : LanguageParameters)
    (schedule : LuxemburgGuardSchedule) :
    Set.Countable (luxemburgGaugeTheory parameters schedule) :=
  Set.countable_range _

theorem LuxemburgGaugeAxiom.forward_condition_satisfiedBy_iff
    (parameters : LanguageParameters) (schedule : LuxemburgGuardSchedule)
    (scale : PositiveDyadic) (n m : BallRadius)
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) (rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters)) :
    (LuxemburgGaugeAxiom.condition parameters schedule
      (.atTolerance .forward scale n m hscale rho)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.unaryContext n),
        rawNormValue parameters M n (assignment 0) <
            (scale.value : ℝ) +
              ((schedule .forward scale n m rho).value : ℝ) →
          rawModularValue parameters M m
              ((luxemburgScaledTerm parameters scale hscale).realize
                M assignment) ≤
            1 + (rho.value : ℝ) := by
  rw [LuxemburgGaugeAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    luxemburgForwardFormula_realize_eq_trueValue_iff parameters scale hscale
      rho (schedule .forward scale n m rho) M assignment

theorem LuxemburgGaugeAxiom.reverse_condition_satisfiedBy_iff
    (parameters : LanguageParameters) (schedule : LuxemburgGuardSchedule)
    (scale : PositiveDyadic) (n m : BallRadius)
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0)) (rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters)) :
    (LuxemburgGaugeAxiom.condition parameters schedule
      (.atTolerance .reverse scale n m hscale rho)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (BanachLatticeTheory.unaryContext n),
        rawModularValue parameters M m
            ((luxemburgScaledTerm parameters scale hscale).realize M assignment) <
            1 + ((schedule .reverse scale n m rho).value : ℝ) →
          rawNormValue parameters M n (assignment 0) ≤
            (scale.value : ℝ) + (rho.value : ℝ) := by
  rw [LuxemburgGaugeAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    luxemburgReverseFormula_realize_eq_trueValue_iff parameters scale hscale
      rho (schedule .reverse scale n m rho) M assignment

/-- The proper intermediate core through scheduled disjoint additivity
`(OL4)`.  Both schedules remain explicit syntax data. -/
def sigmaNakanoScheduledAdditivityCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoScheduledMonotonicityCore parameters interval
      monotonicitySchedule ∪
    disjointAdditivityTheory parameters additivitySchedule

theorem sigmaNakanoScheduledAdditivityCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule) :
    Set.Countable (sigmaNakanoScheduledAdditivityCore parameters interval
      monotonicitySchedule additivitySchedule) :=
  (sigmaNakanoScheduledMonotonicityCore_countable parameters interval
    monotonicitySchedule).union
      (disjointAdditivityTheory_countable parameters additivitySchedule)

theorem models_sigmaNakanoScheduledAdditivityCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoScheduledAdditivityCore parameters interval
        monotonicitySchedule additivitySchedule) M ↔
      Theory.Models (sigmaNakanoScheduledMonotonicityCore parameters interval
        monotonicitySchedule) M ∧
      Theory.Models (disjointAdditivityTheory parameters additivitySchedule) M := by
  simp only [sigmaNakanoScheduledAdditivityCore, Theory.Models]
  aesop

/-- The currently compiled scheduled Orlicz core.  It combines the proper
core through `(OL4)` with both explicit scheduled directions of `(OL5)`.
The three schedules are syntax data and carry no hidden canonical-model
correctness assumptions. -/
def sigmaNakanoScheduledOrliczCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoScheduledAdditivityCore parameters interval
      monotonicitySchedule additivitySchedule ∪
    luxemburgGaugeTheory parameters luxemburgSchedule

theorem sigmaNakanoScheduledOrliczCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule) :
    Set.Countable (sigmaNakanoScheduledOrliczCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule) :=
  (sigmaNakanoScheduledAdditivityCore_countable parameters interval
    monotonicitySchedule additivitySchedule).union
    (luxemburgGaugeTheory_countable parameters luxemburgSchedule)

theorem models_sigmaNakanoScheduledOrliczCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoScheduledOrliczCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule) M ↔
      Theory.Models (sigmaNakanoScheduledMonotonicityCore parameters interval
        monotonicitySchedule) M ∧
      Theory.Models (disjointAdditivityTheory parameters additivitySchedule) M ∧
      Theory.Models (luxemburgGaugeTheory parameters luxemburgSchedule) M := by
  simp only [sigmaNakanoScheduledOrliczCore,
    sigmaNakanoScheduledAdditivityCore, Theory.Models]
  aesop

end NakanoTheory

end

end Nakano.ContinuousLogic
