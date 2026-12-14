import Nakano.ContinuousLogic.WindowPinningTheory

/-!
# Scheduled logarithmic convexity

This module compiles the manuscript's `Sigma_logcvx` family.  The rational
scale triple carries proof-only evidence of its exact logarithmic interpolation
relation.  Guard schedules remain syntax data and do not assert the analytic
Hölder or guard-stability argument for canonical Nakano lattices.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

@[simp]
private theorem vectorFour_get_two {α : Type*}
    (first second third fourth : α) :
    (![first, second, third, fourth] : Fin 4 → α) 2 = third :=
  rfl

@[simp]
private theorem vectorFour_get_three {α : Type*}
    (first second third fourth : α) :
    (![first, second, third, fourth] : Fin 4 → α) 3 = fourth :=
  rfl

/-- Three positive rational scales satisfying the manuscript's exact
logarithmic interpolation relation at one interior dyadic weight. -/
structure LogConvexityScaleTriple (weight : InteriorDyadicWeight) where
  left : PositiveRational
  middle : PositiveRational
  right : PositiveRational
  logarithmicRelation :
    Real.log (middle.value : ℝ) =
      (weight.1.value : ℝ) * Real.log (left.value : ℝ) +
        (1 - (weight.1.value : ℝ)) * Real.log (right.value : ℝ)
  deriving Countable

/-- The raw truncated logarithm `log(max(bound * value, delta))`. -/
def rawTruncatedLog (bound delta : ℝ) (value : TruthValue) : ℝ :=
  Real.log (max (bound * (value : ℝ)) delta)

/-- A positive uniform absolute-value bound for one raw truncated logarithm. -/
def rawTruncatedLogAbsBound (bound delta : ℝ) : ℝ :=
  |Real.log delta| + |Real.log (max bound delta)| + 1

theorem rawTruncatedLogAbsBound_pos (bound delta : ℝ) :
    0 < rawTruncatedLogAbsBound bound delta := by
  unfold rawTruncatedLogAbsBound
  positivity

theorem abs_rawTruncatedLog_le (bound delta : ℝ)
    (hbound : 0 ≤ bound) (hdelta : 0 < delta) (value : TruthValue) :
    |rawTruncatedLog bound delta value| ≤
      rawTruncatedLogAbsBound bound delta := by
  let raw := bound * (value : ℝ)
  let lower := Real.log delta
  let upper := Real.log (max bound delta)
  let logged := rawTruncatedLog bound delta value
  have hraw0 : 0 ≤ raw := mul_nonneg hbound value.property.1
  have hrawBound : raw ≤ bound :=
    mul_le_of_le_one_right hbound value.property.2
  have hmaxPos : 0 < max raw delta := hdelta.trans_le (le_max_right _ _)
  have hlower : lower ≤ logged := by
    exact Real.log_le_log hdelta (le_max_right _ _)
  have hupper : logged ≤ upper := by
    apply Real.log_le_log hmaxPos
    exact max_le (hrawBound.trans (le_max_left _ _)) (le_max_right _ _)
  rw [abs_le]
  constructor
  · calc
      -(rawTruncatedLogAbsBound bound delta) ≤ -|Real.log delta| := by
        unfold rawTruncatedLogAbsBound
        linarith [abs_nonneg (Real.log (max bound delta))]
      _ ≤ Real.log delta := neg_abs_le _
      _ = lower := rfl
      _ ≤ logged := hlower
  · calc
      logged ≤ upper := hupper
      _ ≤ |Real.log (max bound delta)| := le_abs_self _
      _ ≤ rawTruncatedLogAbsBound bound delta := by
        unfold rawTruncatedLogAbsBound
        linarith [abs_nonneg (Real.log delta)]

/-- The raw positive log-convexity violation on the normalized modular input
tuple ordered as base, left scale, middle scale, right scale. -/
def rawLogConvexityDefect
    (sourceBound targetBound delta weight : ℝ)
    (values : Fin 4 → TruthValue) : ℝ :=
  let base := rawTruncatedLog sourceBound delta (values 0)
  let left := rawTruncatedLog targetBound delta (values 1) - base
  let middle := rawTruncatedLog targetBound delta (values 2) - base
  let right := rawTruncatedLog targetBound delta (values 3) - base
  max (middle - weight * left - (1 - weight) * right) 0

/-- A safe bound for the raw log-convexity defect. -/
def rawLogConvexityDefectBound
    (sourceBound targetBound delta : ℝ) : ℝ :=
  3 * (rawTruncatedLogAbsBound sourceBound delta +
    rawTruncatedLogAbsBound targetBound delta)

theorem rawLogConvexityDefectBound_pos
    (sourceBound targetBound delta : ℝ) :
    0 < rawLogConvexityDefectBound sourceBound targetBound delta := by
  unfold rawLogConvexityDefectBound
  have hs := rawTruncatedLogAbsBound_pos sourceBound delta
  have ht := rawTruncatedLogAbsBound_pos targetBound delta
  positivity

theorem rawLogConvexityDefect_nonneg
    (sourceBound targetBound delta weight : ℝ)
    (values : Fin 4 → TruthValue) :
    0 ≤ rawLogConvexityDefect sourceBound targetBound delta weight values := by
  unfold rawLogConvexityDefect
  exact le_max_right _ _

theorem rawLogConvexityDefect_le
    (sourceBound targetBound delta weight : ℝ)
    (hsource : 0 ≤ sourceBound) (htarget : 0 ≤ targetBound)
    (hdelta : 0 < delta) (hweight0 : 0 ≤ weight)
    (hweight1 : weight ≤ 1) (values : Fin 4 → TruthValue) :
    rawLogConvexityDefect sourceBound targetBound delta weight values ≤
      rawLogConvexityDefectBound sourceBound targetBound delta := by
  let base := rawTruncatedLog sourceBound delta (values 0)
  let leftLog := rawTruncatedLog targetBound delta (values 1)
  let middleLog := rawTruncatedLog targetBound delta (values 2)
  let rightLog := rawTruncatedLog targetBound delta (values 3)
  let left := leftLog - base
  let middle := middleLog - base
  let right := rightLog - base
  let radius := rawTruncatedLogAbsBound sourceBound delta +
    rawTruncatedLogAbsBound targetBound delta
  have hbase : |base| ≤ rawTruncatedLogAbsBound sourceBound delta :=
    abs_rawTruncatedLog_le sourceBound delta hsource hdelta (values 0)
  have hleftLog : |leftLog| ≤ rawTruncatedLogAbsBound targetBound delta :=
    abs_rawTruncatedLog_le targetBound delta htarget hdelta (values 1)
  have hmiddleLog : |middleLog| ≤ rawTruncatedLogAbsBound targetBound delta :=
    abs_rawTruncatedLog_le targetBound delta htarget hdelta (values 2)
  have hrightLog : |rightLog| ≤ rawTruncatedLogAbsBound targetBound delta :=
    abs_rawTruncatedLog_le targetBound delta htarget hdelta (values 3)
  have hleft : |left| ≤ radius := by
    simpa only [radius, add_comm] using
      (abs_sub leftLog base).trans (add_le_add hleftLog hbase)
  have hmiddle : |middle| ≤ radius := by
    simpa only [radius, add_comm] using
      (abs_sub middleLog base).trans (add_le_add hmiddleLog hbase)
  have hright : |right| ≤ radius := by
    simpa only [radius, add_comm] using
      (abs_sub rightLog base).trans (add_le_add hrightLog hbase)
  have hradius0 : 0 ≤ radius := by
    unfold radius
    exact add_nonneg
      (rawTruncatedLogAbsBound_pos sourceBound delta).le
      (rawTruncatedLogAbsBound_pos targetBound delta).le
  have hweightAbs : |weight| ≤ 1 := by
    rw [abs_of_nonneg hweight0]
    exact hweight1
  have hcomplement0 : 0 ≤ 1 - weight := sub_nonneg.mpr hweight1
  have hcomplementAbs : |1 - weight| ≤ 1 := by
    rw [abs_of_nonneg hcomplement0]
    linarith
  have hweightedLeft : |weight * left| ≤ radius := by
    rw [abs_mul]
    exact (mul_le_mul hweightAbs hleft (abs_nonneg left) zero_le_one).trans_eq
      (one_mul radius)
  have hweightedRight : |(1 - weight) * right| ≤ radius := by
    rw [abs_mul]
    exact (mul_le_mul hcomplementAbs hright (abs_nonneg right) zero_le_one).trans_eq
      (one_mul radius)
  have hexpression : middle - weight * left - (1 - weight) * right ≤
      3 * radius := by
    linarith [le_abs_self middle, neg_le_abs (weight * left),
      neg_le_abs ((1 - weight) * right)]
  unfold rawLogConvexityDefect rawLogConvexityDefectBound
  apply max_le
  · simpa only [base, leftLog, middleLog, rightLog, left, middle, right,
      radius] using hexpression
  · positivity

/-- The normalized truncated-log convexity defect. -/
def rawLogConvexityDefectConnective
    (sourceBound targetBound delta weight : ℝ) (hdelta : 0 < delta) :
    Connective 4 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (rawLogConvexityDefect sourceBound targetBound delta weight values /
        rawLogConvexityDefectBound sourceBound targetBound delta))
    (continuous_clampTruthValue.comp <| by
      have truncatedLogContinuous (bound : ℝ) (i : Fin 4) :
          Continuous (fun values : Fin 4 → TruthValue ↦
            rawTruncatedLog bound delta (values i)) := by
        unfold rawTruncatedLog
        have hmax : Continuous (fun values : Fin 4 → TruthValue ↦
            max (bound * (values i : ℝ)) delta) :=
          (continuous_const.mul
            (continuous_subtype_val.comp (continuous_apply i))).max
              continuous_const
        exact hmax.log fun values ↦ ne_of_gt
          (hdelta.trans_le (le_max_right _ _))
      have hbase := truncatedLogContinuous sourceBound 0
      have hleft := (truncatedLogContinuous targetBound 1).sub hbase
      have hmiddle := (truncatedLogContinuous targetBound 2).sub hbase
      have hright := (truncatedLogContinuous targetBound 3).sub hbase
      exact (((hmiddle.sub (continuous_const.mul hleft)).sub
        (continuous_const.mul hright)).max continuous_const).div_const _)

@[simp]
theorem rawLogConvexityDefectConnective_apply
    (sourceBound targetBound delta weight : ℝ)
    (hdelta : 0 < delta)
    (values : Fin 4 → TruthValue) :
    rawLogConvexityDefectConnective sourceBound targetBound delta weight hdelta values =
      clampTruthValue
        (rawLogConvexityDefect sourceBound targetBound delta weight values /
          rawLogConvexityDefectBound sourceBound targetBound delta) :=
  rfl

theorem rawLogConvexityDefectConnective_scaledValue
    (sourceBound targetBound delta weight : ℝ)
    (hsource : 0 ≤ sourceBound) (htarget : 0 ≤ targetBound)
    (hdelta : 0 < delta) (hweight0 : 0 ≤ weight)
    (hweight1 : weight ≤ 1) (values : Fin 4 → TruthValue) :
    rawLogConvexityDefectBound sourceBound targetBound delta *
        (rawLogConvexityDefectConnective sourceBound targetBound delta weight hdelta
          values : ℝ) =
      rawLogConvexityDefect sourceBound targetBound delta weight values := by
  let raw := rawLogConvexityDefect sourceBound targetBound delta weight values
  let bound := rawLogConvexityDefectBound sourceBound targetBound delta
  have hraw0 : 0 ≤ raw :=
    rawLogConvexityDefect_nonneg sourceBound targetBound delta weight values
  have hrawBound : raw ≤ bound :=
    rawLogConvexityDefect_le sourceBound targetBound delta weight hsource
      htarget hdelta hweight0 hweight1 values
  have hbound : 0 < bound :=
    rawLogConvexityDefectBound_pos sourceBound targetBound delta
  have hratio0 : 0 ≤ raw / bound := div_nonneg hraw0 hbound.le
  have hratio1 : raw / bound ≤ 1 := (div_le_one hbound).2 hrawBound
  rw [rawLogConvexityDefectConnective_apply]
  change bound * (clampTruthValue (raw / bound) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1, max_eq_right hratio0]
  exact mul_div_cancel₀ _ hbound.ne'

namespace LogConvexityScaleTriple

/-- The three scales in manuscript order `lambda_0,lambda_1,lambda_2`. -/
def scale (scales : LogConvexityScaleTriple weight) :
    Fin 3 → PositiveRational :=
  ![scales.left, scales.middle, scales.right]

end LogConvexityScaleTriple

/-- Ambient-ball certificates for all three rational scalar terms. -/
structure LogConvexityAmbientBounds
    (scales : LogConvexityScaleTriple weight) (n N : BallRadius) where
  scaleBound : ∀ i,
    (scales.scale i).value.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((N : ℕ) : ℚ≥0)
  deriving Countable

/-- The outer context `e : B_n`. -/
def logConvexityContext (parameters : LanguageParameters) (n : BallRadius) :
    Context (nakanoSignature parameters) 1 :=
  BanachLatticeTheory.unaryContext n

/-- The tested element `e : B_n`. -/
def logConvexityWholeTerm (parameters : LanguageParameters) (n : BallRadius) :
    Term (nakanoSignature parameters) (logConvexityContext parameters n) n :=
  .variable (.ofIndex 0)

/-- One of the three certified rational scalar multiples in `B_N`. -/
def logConvexityScaledTerm (parameters : LanguageParameters)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N) (i : Fin 3) :
    Term (nakanoSignature parameters) (logConvexityContext parameters n) N :=
  NakanoTerm.smul (scales.scale i).value n N (ambient.scaleBound i)
    (logConvexityWholeTerm parameters n)

/-- The raw truncated profile increment `Gamma` at one certified scale. -/
def rawLogConvexityProfileValue (parameters : LanguageParameters)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta : PositiveRational) (i : Fin 3)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (logConvexityContext parameters n)) : ℝ :=
  Real.log (max
      (rawModularValue parameters M N
        ((logConvexityScaledTerm parameters scales ambient i).realize
          M assignment)) (delta.value : ℝ)) -
    Real.log (max (rawModularValue parameters M n (assignment 0))
      (delta.value : ℝ))

/-- The literal raw positive truncated-log convexity violation. -/
def rawLogConvexityTargetValue (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (logConvexityContext parameters n)) : ℝ :=
  max (rawLogConvexityProfileValue parameters scales ambient delta 1 M assignment -
      (weight.1.value : ℝ) *
        rawLogConvexityProfileValue parameters scales ambient delta 0 M assignment -
      (1 - (weight.1.value : ℝ)) *
        rawLogConvexityProfileValue parameters scales ambient delta 2 M assignment) 0

/-- The normalized literal log-convexity target. -/
def logConvexityTargetFormula (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta : PositiveRational) :
    Formula (nakanoSignature parameters) (logConvexityContext parameters n) :=
  .connective
    (rawLogConvexityDefectConnective
      (modularBound parameters n) (modularBound parameters N)
      delta.value weight.1.value delta.realValue_pos)
    ![modularFormula (logConvexityWholeTerm parameters n),
      modularFormula (logConvexityScaledTerm parameters scales ambient 0),
      modularFormula (logConvexityScaledTerm parameters scales ambient 1),
      modularFormula (logConvexityScaledTerm parameters scales ambient 2)]

theorem logConvexityTargetFormula_scaledValue
    (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (logConvexityContext parameters n)) :
    rawLogConvexityDefectBound (modularBound parameters n)
        (modularBound parameters N) delta.value *
      ((logConvexityTargetFormula parameters weight scales ambient delta).realize
        M assignment : ℝ) =
      rawLogConvexityTargetValue parameters weight scales ambient delta
        M assignment := by
  rw [logConvexityTargetFormula]
  change rawLogConvexityDefectBound _ _ _ *
      (rawLogConvexityDefectConnective _ _ _ _ delta.realValue_pos ![
        M.predicateInterpretation (.modular n) (fun _ ↦ assignment 0),
        M.predicateInterpretation (.modular N) (fun _ ↦
          (logConvexityScaledTerm parameters scales ambient 0).realize M assignment),
        M.predicateInterpretation (.modular N) (fun _ ↦
          (logConvexityScaledTerm parameters scales ambient 1).realize M assignment),
        M.predicateInterpretation (.modular N) (fun _ ↦
          (logConvexityScaledTerm parameters scales ambient 2).realize M assignment)] : ℝ) = _
  rw [rawLogConvexityDefectConnective_scaledValue]
  · simp only [rawLogConvexityDefect, rawTruncatedLog,
      rawLogConvexityTargetValue, rawLogConvexityProfileValue,
      rawModularValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      vectorFour_get_two, vectorFour_get_three]
  · exact_mod_cast (modularBound_pos parameters n).le
  · exact_mod_cast (modularBound_pos parameters N).le
  · exact_mod_cast DyadicWeight.value_nonneg weight.1
  · exact_mod_cast DyadicWeight.value_le_one weight.1

/-- One scheduled `Sigma_logcvx` clause. -/
def logConvexityFormula (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta rho sigma : PositiveRational) :
    Formula (nakanoSignature parameters) (logConvexityContext parameters n) :=
  Formula.scheduledMultiGuard (L := nakanoSignature parameters)
    (logConvexityContext parameters n) []
    ![(((n + n : BallRadius) : ℕ) : ℝ),
      rawLowerThresholdDefectBound (modularBound parameters n) delta.value]
    sigma.value
    ![fragmentationPositivityGuardFormula parameters n,
      fragmentationThresholdGuardFormula parameters delta n]
    (rawLogConvexityDefectBound (modularBound parameters n)
      (modularBound parameters N) delta.value)
    rho.value
    (logConvexityTargetFormula parameters weight scales ambient delta)

theorem logConvexityFormula_realize_eq_trueValue_iff
    (parameters : LanguageParameters)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta rho sigma : PositiveRational)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (logConvexityContext parameters n)) :
    (logConvexityFormula parameters weight scales ambient delta rho sigma).realize
        M assignment = trueValue ↔
      (rawNormValue parameters M (n + n)
            ((fragmentationPositivityGuardTerm parameters n).realize
              M assignment) < (sigma.value : ℝ) ∧
        max ((delta.value : ℝ) -
            rawModularValue parameters M n (assignment 0)) 0 <
          (sigma.value : ℝ)) →
        rawLogConvexityTargetValue parameters weight scales ambient delta
          M assignment ≤ (rho.value : ℝ) := by
  rw [logConvexityFormula,
    Formula.scheduledMultiGuard_realize_eq_trueValue_iff_implication]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.length_nil, Context.prepend, Formula.iInfList,
    Formula.realize_rawExcess, Connective.rawExcess_eq_trueValue_iff]
  rw [← fragmentationPositivityGuardFormula_scaledValue,
    ← fragmentationThresholdGuardFormula_scaledValue,
    ← logConvexityTargetFormula_scaledValue]
  rfl

/-- Explicit syntax-level guard schedules for logarithmic convexity. -/
abbrev LogConvexityGuardSchedule :=
  (weight : InteriorDyadicWeight) → LogConvexityScaleTriple weight →
    BallRadius → BallRadius → PositiveRational → PositiveRational →
      PositiveRational

/-- Countable codes for all scheduled logarithmic-convexity clauses. -/
inductive LogConvexityAxiom : Type
  | atTolerance (weight : InteriorDyadicWeight)
      (scales : LogConvexityScaleTriple weight) (n N : BallRadius)
      (ambient : LogConvexityAmbientBounds scales n N)
      (delta rho : PositiveRational)
  deriving Countable

def LogConvexityAxiom.condition (parameters : LanguageParameters)
    (schedule : LogConvexityGuardSchedule) :
    LogConvexityAxiom → ClosedCondition (nakanoSignature parameters)
  | .atTolerance weight scales n N ambient delta rho =>
      universalExactCondition (logConvexityContext parameters n)
        (logConvexityFormula parameters weight scales ambient delta rho
          (schedule weight scales n N delta rho))

def logConvexityTheory (parameters : LanguageParameters)
    (schedule : LogConvexityGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  Set.range (LogConvexityAxiom.condition parameters schedule)

theorem logConvexityTheory_countable (parameters : LanguageParameters)
    (schedule : LogConvexityGuardSchedule) :
    Set.Countable (logConvexityTheory parameters schedule) :=
  Set.countable_range _

theorem LogConvexityAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters) (schedule : LogConvexityGuardSchedule)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) (n N : BallRadius)
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta rho : PositiveRational)
    (M : Prestructure (nakanoSignature parameters)) :
    (LogConvexityAxiom.condition parameters schedule
      (.atTolerance weight scales n N ambient delta rho)).SatisfiedBy M ↔
      ∀ assignment : M.Assignment (logConvexityContext parameters n),
        (rawNormValue parameters M (n + n)
              ((fragmentationPositivityGuardTerm parameters n).realize
                M assignment) <
              ((schedule weight scales n N delta rho).value : ℝ) ∧
          max ((delta.value : ℝ) -
              rawModularValue parameters M n (assignment 0)) 0 <
            ((schedule weight scales n N delta rho).value : ℝ)) →
          rawLogConvexityTargetValue parameters weight scales ambient delta
            M assignment ≤ (rho.value : ℝ) := by
  rw [LogConvexityAxiom.condition,
    universalExactCondition_satisfiedBy_iff]
  exact forall_congr' fun assignment ↦
    logConvexityFormula_realize_eq_trueValue_iff parameters weight scales
      ambient delta rho (schedule weight scales n N delta rho) M assignment

/-- The proper core obtained by adjoining scheduled logarithmic convexity. -/
def sigmaNakanoScheduledLogConvexityCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (logConvexitySchedule : LogConvexityGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoScheduledWindowPinningCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule ∪
    logConvexityTheory parameters logConvexitySchedule

theorem sigmaNakanoScheduledLogConvexityCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (logConvexitySchedule : LogConvexityGuardSchedule) :
    Set.Countable (sigmaNakanoScheduledLogConvexityCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule logConvexitySchedule) :=
  (sigmaNakanoScheduledWindowPinningCore_countable parameters interval
    monotonicitySchedule additivitySchedule luxemburgSchedule
    fragmentationSchedule).union
      (logConvexityTheory_countable parameters logConvexitySchedule)

theorem models_sigmaNakanoScheduledLogConvexityCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (logConvexitySchedule : LogConvexityGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoScheduledLogConvexityCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule logConvexitySchedule) M ↔
      Theory.Models (sigmaNakanoScheduledWindowPinningCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule) M ∧
      Theory.Models (logConvexityTheory parameters logConvexitySchedule) M := by
  simp only [sigmaNakanoScheduledLogConvexityCore, Theory.Models]
  aesop

end NakanoTheory

end

end Nakano.ContinuousLogic
