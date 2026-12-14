import ContinuousLogic.Guarded
import Nakano.ContinuousLogic.FragmentationTheory

/-!
# Window pinning

This module compiles the manuscript's unguarded `Sigma_wp` family.  Finite
positive-dyadic test sets are represented by nonempty enumerations; duplicate
entries are harmless because the window aggregator is a maximum.  The inverse
ambient-radius certificate is retained even though each displayed window term
uses only the forward scalar multiple.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

/-- A rational interval whose interior meets the fixed exponent interval.
The witness is proof data only, so the code remains countable. -/
structure PinningInterval (interval : WeightedDefect.ExponentInterval) where
  lower : ℚ
  upper : ℚ
  lower_lt_upper : lower < upper
  meets : ∃ exponent : ℝ,
    interval.lower ≤ exponent ∧ exponent ≤ interval.upper ∧
      (lower : ℝ) < exponent ∧ exponent < (upper : ℝ)
  deriving Countable

/-- A nonempty finite positive-dyadic test family on `B_1`, together with
the manuscript's forward and inverse ambient-ball certificates.  The family
has `extraCount + 1` entries, making nonemptiness definitional. -/
structure WindowTestFamily (N : BallRadius) (extraCount : ℕ) where
  scale : Fin (extraCount + 1) → PositiveDyadic
  forwardBound : ∀ i,
    (scale i).value.nnabs * (((1 : BallRadius) : ℕ) : ℚ≥0) ≤
      ((N : ℕ) : ℚ≥0)
  inverseBound : ∀ i,
    (scale i).value⁻¹.nnabs * (((1 : BallRadius) : ℕ) : ℚ≥0) ≤
      ((N : ℕ) : ℚ≥0)
  deriving Countable

/-- The lower power-window coefficient for one tested scale. -/
def pinningLower (window : PinningInterval interval)
    (scale : PositiveDyadic) : ℝ :=
  min ((scale.value : ℝ) ^ (window.lower : ℝ))
    ((scale.value : ℝ) ^ (window.upper : ℝ))

/-- The upper power-window coefficient for one tested scale. -/
def pinningUpper (window : PinningInterval interval)
    (scale : PositiveDyadic) : ℝ :=
  max ((scale.value : ℝ) ^ (window.lower : ℝ))
    ((scale.value : ℝ) ^ (window.upper : ℝ))

theorem pinningLower_nonneg (window : PinningInterval interval)
    (scale : PositiveDyadic) : 0 ≤ pinningLower window scale := by
  unfold pinningLower
  exact (lt_min
    (Real.rpow_pos_of_pos (by exact_mod_cast scale.value_pos) _)
    (Real.rpow_pos_of_pos (by exact_mod_cast scale.value_pos) _)).le

theorem pinningUpper_nonneg (window : PinningInterval interval)
    (scale : PositiveDyadic) : 0 ≤ pinningUpper window scale := by
  unfold pinningUpper
  exact le_max_of_le_left
    (Real.rpow_nonneg (by exact_mod_cast scale.value_pos.le) _)

/-- A safe range bound for one raw two-sided modular window defect. -/
def normalizedWindowDefectBound
    (sourceBound targetBound lower upper : ℝ) : ℝ :=
  (|lower| + |upper|) * sourceBound + 2 * targetBound

/-- Normalize the literal raw two-sided window defect by its certified range
bound. -/
def normalizedWindowDefectConnective
    (sourceBound targetBound lower upper : ℝ) : Connective 2 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      ((max (lower * sourceBound * (values 0 : ℝ) -
            targetBound * (values 1 : ℝ)) 0 +
        max (targetBound * (values 1 : ℝ) -
            upper * sourceBound * (values 0 : ℝ)) 0) /
        normalizedWindowDefectBound sourceBound targetBound lower upper))
    (continuous_clampTruthValue.comp <| by
      have hsource : Continuous (fun values : Fin 2 → TruthValue ↦
          sourceBound * (values 0 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 0))
      have htarget : Continuous (fun values : Fin 2 → TruthValue ↦
          targetBound * (values 1 : ℝ)) :=
        continuous_const.mul
          (continuous_subtype_val.comp (continuous_apply 1))
      have hfirst : Continuous (fun values : Fin 2 → TruthValue ↦
          lower * (sourceBound * (values 0 : ℝ)) -
            targetBound * (values 1 : ℝ)) :=
        (continuous_const.mul hsource).sub htarget
      have hsecond : Continuous (fun values : Fin 2 → TruthValue ↦
          targetBound * (values 1 : ℝ) -
            upper * (sourceBound * (values 0 : ℝ))) :=
        htarget.sub (continuous_const.mul hsource)
      simpa only [mul_assoc] using
        ((hfirst.max continuous_const).add
          (hsecond.max continuous_const)).div_const
            (normalizedWindowDefectBound sourceBound targetBound lower upper))

@[simp]
theorem normalizedWindowDefectConnective_apply
    (sourceBound targetBound lower upper : ℝ)
    (values : Fin 2 → TruthValue) :
    normalizedWindowDefectConnective sourceBound targetBound lower upper values =
      clampTruthValue
        ((max (lower * sourceBound * (values 0 : ℝ) -
              targetBound * (values 1 : ℝ)) 0 +
          max (targetBound * (values 1 : ℝ) -
              upper * sourceBound * (values 0 : ℝ)) 0) /
          normalizedWindowDefectBound sourceBound targetBound lower upper) :=
  rfl

theorem normalizedWindowDefectBound_pos
    {sourceBound targetBound lower upper : ℝ}
    (hsource : 0 ≤ sourceBound) (htarget : 0 < targetBound) :
    0 < normalizedWindowDefectBound sourceBound targetBound lower upper := by
  unfold normalizedWindowDefectBound
  positivity

/-- Rescaling the normalized connective restores the literal sum of the two
positive window violations. -/
theorem normalizedWindowDefectConnective_scaledValue
    (sourceBound targetBound lower upper : ℝ)
    (hsource : 0 ≤ sourceBound) (htarget : 0 < targetBound)
    (values : Fin 2 → TruthValue) :
    normalizedWindowDefectBound sourceBound targetBound lower upper *
        (normalizedWindowDefectConnective sourceBound targetBound lower upper
          values : ℝ) =
      max (lower * sourceBound * (values 0 : ℝ) -
          targetBound * (values 1 : ℝ)) 0 +
        max (targetBound * (values 1 : ℝ) -
          upper * sourceBound * (values 0 : ℝ)) 0 := by
  let source := sourceBound * (values 0 : ℝ)
  let target := targetBound * (values 1 : ℝ)
  let first := max (lower * sourceBound * (values 0 : ℝ) -
    targetBound * (values 1 : ℝ)) 0
  let second := max (targetBound * (values 1 : ℝ) -
    upper * sourceBound * (values 0 : ℝ)) 0
  let raw := first + second
  let bound := normalizedWindowDefectBound sourceBound targetBound lower upper
  have hsource0 : 0 ≤ source :=
    mul_nonneg hsource (values 0).property.1
  have hsourceBound : source ≤ sourceBound :=
    mul_le_of_le_one_right hsource (values 0).property.2
  have htarget0 : 0 ≤ target :=
    mul_nonneg htarget.le (values 1).property.1
  have htargetBound : target ≤ targetBound :=
    mul_le_of_le_one_right htarget.le (values 1).property.2
  have hlowerSource : lower * source ≤ |lower| * sourceBound := by
    calc
      lower * source ≤ |lower| * source :=
        mul_le_mul_of_nonneg_right (le_abs_self lower) hsource0
      _ ≤ |lower| * sourceBound :=
        mul_le_mul_of_nonneg_left hsourceBound (abs_nonneg lower)
  have hnegUpperSource : -upper * source ≤ |upper| * sourceBound := by
    calc
      -upper * source ≤ |upper| * source :=
        mul_le_mul_of_nonneg_right (neg_le_abs upper) hsource0
      _ ≤ |upper| * sourceBound :=
        mul_le_mul_of_nonneg_left hsourceBound (abs_nonneg upper)
  have hfirst : first ≤ |lower| * sourceBound + targetBound := by
    apply max_le
    · have hrawFirst : lower * source - target ≤
          |lower| * sourceBound + targetBound := by
        linarith
      simpa only [source, target, mul_assoc] using hrawFirst
    · positivity
  have hsecond : second ≤ targetBound + |upper| * sourceBound := by
    apply max_le
    · have hrawSecond : target - upper * source ≤
          targetBound + |upper| * sourceBound := by
        have hrearrange : target - upper * source =
            target + (-upper) * source := by ring
        rw [hrearrange]
        exact add_le_add htargetBound hnegUpperSource
      simpa only [source, target, mul_assoc] using hrawSecond
    · positivity
  have hraw0 : 0 ≤ raw := by
    unfold raw first second
    positivity
  have hrawBound : raw ≤ bound := by
    unfold raw bound normalizedWindowDefectBound
    linarith
  have hbound : 0 < bound :=
    normalizedWindowDefectBound_pos hsource htarget
  have hratio0 : 0 ≤ raw / bound := div_nonneg hraw0 hbound.le
  have hratio1 : raw / bound ≤ 1 := (div_le_one hbound).2 hrawBound
  rw [normalizedWindowDefectConnective_apply]
  change bound * (clampTruthValue (raw / bound) : ℝ) = raw
  rw [clampTruthValue_coe, min_eq_right hratio1, max_eq_right hratio0]
  exact mul_div_cancel₀ _ hbound.ne'

/-- The one-variable context `x : B_1` used by every pinning sentence. -/
def pinningContext (parameters : LanguageParameters) :
    Context (nakanoSignature parameters) 1 :=
  BanachLatticeTheory.unaryContext 1

/-- The tested element `x : B_1`. -/
def pinningWholeTerm (parameters : LanguageParameters) :
    Term (nakanoSignature parameters) (pinningContext parameters)
      (1 : BallRadius) :=
  .variable (.ofIndex 0)

/-- The literal positivity defect `|| |x| - x ||`. -/
def pinningPositivityFormula (parameters : LanguageParameters) :
    Formula (nakanoSignature parameters) (pinningContext parameters) :=
  fragmentationPositivityGuardFormula parameters 1

theorem pinningPositivityFormula_scaledValue
    (parameters : LanguageParameters)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) :
    (2 : ℝ) * ((pinningPositivityFormula parameters).realize M assignment : ℝ) =
      rawNormValue parameters M 2
        ((fragmentationPositivityGuardTerm parameters 1).realize M assignment) := by
  exact fragmentationPositivityGuardFormula_scaledValue parameters 1 M assignment

/-- The literal norm-one defect `| ||x|| - 1 |`. -/
def pinningNormOneFormula (parameters : LanguageParameters) :
    Formula (nakanoSignature parameters) (pinningContext parameters) :=
  .connective (Connective.distanceFrom falseValue)
    ![normFormula (pinningWholeTerm parameters)]

theorem pinningNormOneFormula_realize
    (parameters : LanguageParameters)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) :
    ((pinningNormOneFormula parameters).realize M assignment : ℝ) =
      |rawNormValue parameters M 1 (assignment 0) - 1| := by
  rw [pinningNormOneFormula]
  change (TruthValue.metricDistance
      (M.predicateInterpretation (.norm 1) (fun _ ↦ assignment 0) : TruthValue)
      falseValue : ℝ) = _
  rw [TruthValue.metricDistance_coe]
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [falseValue_coe, rawNormValue]
  norm_num

/-- The raw defect range bound for one tested scale. -/
def pinningScaleDefectBound (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin (extraCount + 1)) : ℝ :=
  normalizedWindowDefectBound
    (modularBound parameters 1) (modularBound parameters N)
    (pinningLower window (tests.scale i))
    (pinningUpper window (tests.scale i))

/-- The normalized literal window defect at one tested scale. -/
def pinningScaleDefectFormula (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin (extraCount + 1)) :
    Formula (nakanoSignature parameters) (pinningContext parameters) :=
  .connective
    (normalizedWindowDefectConnective
      (modularBound parameters 1) (modularBound parameters N)
      (pinningLower window (tests.scale i))
      (pinningUpper window (tests.scale i)))
    ![modularFormula (pinningWholeTerm parameters),
      modularFormula
        (NakanoTerm.smul (tests.scale i).value 1 N
          (tests.forwardBound i) (pinningWholeTerm parameters))]

/-- The manuscript's raw two-sided window defect at one tested scale. -/
def rawPinningScaleDefectValue (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin (extraCount + 1))
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) : ℝ :=
  max (pinningLower window (tests.scale i) *
      rawModularValue parameters M 1 (assignment 0) -
    rawModularValue parameters M N
      ((NakanoTerm.smul (tests.scale i).value 1 N
        (tests.forwardBound i) (pinningWholeTerm parameters)).realize
          M assignment)) 0 +
  max (rawModularValue parameters M N
      ((NakanoTerm.smul (tests.scale i).value 1 N
        (tests.forwardBound i) (pinningWholeTerm parameters)).realize
          M assignment) -
    pinningUpper window (tests.scale i) *
      rawModularValue parameters M 1 (assignment 0)) 0

theorem pinningScaleDefectBound_pos (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin (extraCount + 1)) :
    0 < pinningScaleDefectBound parameters window tests i := by
  apply normalizedWindowDefectBound_pos
  · exact_mod_cast (modularBound_pos parameters 1).le
  · exact_mod_cast modularBound_pos parameters N

set_option maxHeartbeats 400000 in
theorem pinningScaleDefectFormula_scaledValue
    (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin (extraCount + 1))
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) :
    pinningScaleDefectBound parameters window tests i *
        ((pinningScaleDefectFormula parameters window tests i).realize
          M assignment : ℝ) =
      rawPinningScaleDefectValue parameters window tests i M assignment := by
  rw [pinningScaleDefectFormula]
  change normalizedWindowDefectBound _ _ _ _ *
      (normalizedWindowDefectConnective _ _ _ _ ![
        M.predicateInterpretation (.modular 1) (fun _ ↦ assignment 0),
        M.predicateInterpretation (.modular N) (fun _ ↦
          (NakanoTerm.smul (tests.scale i).value 1 N
            (tests.forwardBound i) (pinningWholeTerm parameters)).realize
              M assignment)] : ℝ) = _
  rw [normalizedWindowDefectConnective_scaledValue]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      rawPinningScaleDefectValue, rawModularValue, mul_assoc]
  · exact_mod_cast (modularBound_pos parameters 1).le
  · exact_mod_cast modularBound_pos parameters N

/-- The sum of the per-scale defect bounds, used to normalize their finite
maximum. -/
def pinningWindowBound (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) : ℝ :=
  Connective.rawSumBound (pinningScaleDefectBound parameters window tests)

theorem pinningWindowBound_pos (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) :
    0 < pinningWindowBound parameters window tests := by
  unfold pinningWindowBound Connective.rawSumBound
  have hzero := pinningScaleDefectBound_pos parameters window tests
    (0 : Fin (extraCount + 1))
  exact lt_of_lt_of_le hzero
    (Finset.single_le_sum
      (fun i _ ↦ (pinningScaleDefectBound_pos parameters window tests i).le)
      (Finset.mem_univ (0 : Fin (extraCount + 1))))

/-- The finite maximum `Win` over the nonempty test family. -/
def pinningWindowFormula (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) :
    Formula (nakanoSignature parameters) (pinningContext parameters) :=
  .connective
    (Connective.rawSup (pinningScaleDefectBound parameters window tests))
    (fun i ↦ pinningScaleDefectFormula parameters window tests i)

/-- The literal finite maximum of the raw tested window defects. -/
def rawPinningWindowValue (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ rawPinningScaleDefectValue parameters window tests i M assignment)

theorem pinningWindowFormula_scaledValue
    (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) :
    pinningWindowBound parameters window tests *
        ((pinningWindowFormula parameters window tests).realize
          M assignment : ℝ) =
      rawPinningWindowValue parameters window tests M assignment := by
  change Connective.rawSumBound
      (pinningScaleDefectBound parameters window tests) *
      (Connective.rawSup
        (pinningScaleDefectBound parameters window tests)
        (fun i ↦ (pinningScaleDefectFormula parameters window tests i).realize
          M assignment) : ℝ) = _
  rw [Connective.rawSup_scaledValue]
  · apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
    funext i
    exact pinningScaleDefectFormula_scaledValue parameters window tests i
      M assignment
  · exact fun i ↦ (pinningScaleDefectBound_pos parameters window tests i).le
  · exact pinningWindowBound_pos parameters window tests

/-- Bounds of `pos(x)`, `| ||x||-1 |`, and `Win`. -/
def pinningTargetBounds (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) : Fin 3 → ℝ :=
  ![2, 1, pinningWindowBound parameters window tests]

/-- The normalized literal target `pos(x) + | ||x||-1 | + Win(x)`. -/
def pinningTargetFormula (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) :
    Formula (nakanoSignature parameters) (pinningContext parameters) :=
  .connective (Connective.rawSum (pinningTargetBounds parameters window tests))
    ![pinningPositivityFormula parameters,
      pinningNormOneFormula parameters,
      pinningWindowFormula parameters window tests]

/-- The literal raw pinning target. -/
def rawPinningTargetValue (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) : ℝ :=
  rawNormValue parameters M 2
      ((fragmentationPositivityGuardTerm parameters 1).realize M assignment) +
    |rawNormValue parameters M 1 (assignment 0) - 1| +
    rawPinningWindowValue parameters window tests M assignment

theorem pinningTargetBounds_nonneg (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin 3) :
    0 ≤ pinningTargetBounds parameters window tests i := by
  unfold pinningTargetBounds
  fin_cases i
  · simp
  · simp
  · exact (pinningWindowBound_pos parameters window tests).le

theorem pinningTargetBound_pos (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) :
    0 < Connective.rawSumBound (pinningTargetBounds parameters window tests) := by
  unfold Connective.rawSumBound
  have hfirst : 0 < pinningTargetBounds parameters window tests (0 : Fin 3) := by
    norm_num [pinningTargetBounds]
  exact lt_of_lt_of_le hfirst
    (Finset.single_le_sum
      (fun i _ ↦ pinningTargetBounds_nonneg parameters window tests i)
      (Finset.mem_univ (0 : Fin 3)))

theorem pinningTargetFormula_scaledValue
    (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount)
    (M : Prestructure (nakanoSignature parameters))
    (assignment : M.Assignment (pinningContext parameters)) :
    Connective.rawSumBound (pinningTargetBounds parameters window tests) *
        ((pinningTargetFormula parameters window tests).realize
          M assignment : ℝ) =
      rawPinningTargetValue parameters window tests M assignment := by
  change Connective.rawSumBound (pinningTargetBounds parameters window tests) *
      (Connective.rawSum (pinningTargetBounds parameters window tests) ![
        (pinningPositivityFormula parameters).realize M assignment,
        (pinningNormOneFormula parameters).realize M assignment,
        (pinningWindowFormula parameters window tests).realize
          M assignment] : ℝ) = _
  rw [Connective.rawSum_scaledValue]
  · simp [Fin.sum_univ_succ, pinningTargetBounds, rawPinningTargetValue,
      add_assoc]
    rw [pinningPositivityFormula_scaledValue,
      pinningNormOneFormula_realize, pinningWindowFormula_scaledValue]
  · exact pinningTargetBounds_nonneg parameters window tests
  · exact pinningTargetBound_pos parameters window tests

/-- The closed existential sentence `inf_(x : B_1) target(x)`. -/
def pinningSentence (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) :
    Formula.Sentence (nakanoSignature parameters) :=
  (pinningTargetFormula parameters window tests).iInfAll
    (pinningContext parameters)

/-- One exact window-pinning condition. -/
def pinningCondition (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) :
    ClosedCondition (nakanoSignature parameters) :=
  ClosedCondition.exact (pinningSentence parameters window tests)

/-- Exact truth of the existential sentence is equivalent to the manuscript's
arbitrarily-small raw witness semantics. -/
theorem pinningCondition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount)
    (M : Prestructure (nakanoSignature parameters)) :
    (pinningCondition parameters window tests).SatisfiedBy M ↔
      ∀ eta : ℝ, 0 < eta →
        ∃ assignment : M.Assignment (pinningContext parameters),
          rawPinningTargetValue parameters window tests M assignment < eta := by
  let bound := Connective.rawSumBound
    (pinningTargetBounds parameters window tests)
  let body := pinningTargetFormula parameters window tests
  have hbound : 0 < bound :=
    pinningTargetBound_pos parameters window tests
  constructor
  · intro hsatisfied eta heta
    have hinf :
        ((pinningSentence parameters window tests).sentenceValue M : ℝ) = 0 := by
      have htrue := (ClosedCondition.exact_satisfiedBy_iff
        (pinningSentence parameters window tests) M).mp hsatisfied
      exact congrArg (fun value : TruthValue ↦ (value : ℝ)) htrue
    have herror : 0 < eta / bound := div_pos heta hbound
    obtain ⟨assignment, htarget⟩ :=
      Formula.exists_realize_lt_iInfAll_add
        (pinningContext parameters) body M (eta / bound) herror
    change (body.realize M assignment : ℝ) <
      ((pinningSentence parameters window tests).sentenceValue M : ℝ) +
        eta / bound at htarget
    rw [hinf, zero_add] at htarget
    refine ⟨assignment, ?_⟩
    calc
      rawPinningTargetValue parameters window tests M assignment =
          bound * (body.realize M assignment : ℝ) :=
        (pinningTargetFormula_scaledValue parameters window tests M assignment).symm
      _ < bound * (eta / bound) :=
        mul_lt_mul_of_pos_left htarget hbound
      _ = eta := by field_simp
  · intro hwitness
    rw [pinningCondition, ClosedCondition.exact_satisfiedBy_iff]
    apply Subtype.ext
    simp only [trueValue_coe]
    apply le_antisymm
    · by_contra hnot
      have hinfPos : 0 <
          ((pinningSentence parameters window tests).sentenceValue M : ℝ) :=
        lt_of_not_ge hnot
      let eta := bound *
        ((pinningSentence parameters window tests).sentenceValue M : ℝ) / 2
      have heta : 0 < eta := by
        unfold eta
        positivity
      obtain ⟨assignment, htarget⟩ := hwitness eta heta
      have hinfLe := Formula.iInfAll_sentenceValue_le
        (pinningContext parameters) body M assignment
      have hscaled :=
        pinningTargetFormula_scaledValue parameters window tests M assignment
      have hrawLower :
          bound *
              ((pinningSentence parameters window tests).sentenceValue M : ℝ) ≤
            rawPinningTargetValue parameters window tests M assignment := by
        calc
          bound *
                ((pinningSentence parameters window tests).sentenceValue M : ℝ) ≤
              bound * (body.realize M assignment : ℝ) :=
            mul_le_mul_of_nonneg_left hinfLe hbound.le
          _ = rawPinningTargetValue parameters window tests M assignment :=
            hscaled
      unfold eta at htarget
      nlinarith
    · exact (pinningSentence parameters window tests).sentenceValue M |>.property.1

/-- Countable syntax codes for the complete window-pinning family. -/
inductive WindowPinningAxiom
    (interval : WeightedDefect.ExponentInterval) : Type
  | atWindow (window : PinningInterval interval) (N : BallRadius)
      (extraCount : ℕ) (tests : WindowTestFamily N extraCount)
  deriving Countable

def WindowPinningAxiom.condition (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    WindowPinningAxiom interval → ClosedCondition (nakanoSignature parameters)
  | .atWindow window _ _ tests =>
      pinningCondition parameters window tests

def windowPinningTheory (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Theory (nakanoSignature parameters) :=
  Set.range (WindowPinningAxiom.condition parameters interval)

theorem windowPinningTheory_countable (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Set.Countable (windowPinningTheory parameters interval) :=
  Set.countable_range _

theorem WindowPinningAxiom.condition_satisfiedBy_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (window : PinningInterval interval) (N : BallRadius)
    (extraCount : ℕ) (tests : WindowTestFamily N extraCount)
    (M : Prestructure (nakanoSignature parameters)) :
    (WindowPinningAxiom.condition parameters interval
      (.atWindow window N extraCount tests)).SatisfiedBy M ↔
      ∀ eta : ℝ, 0 < eta →
        ∃ assignment : M.Assignment (pinningContext parameters),
          rawPinningTargetValue parameters window tests M assignment < eta := by
  exact pinningCondition_satisfiedBy_iff parameters window tests M

/-- The proper core obtained by adjoining the unguarded window-pinning
family to the scheduled fragmentation core. -/
def sigmaNakanoScheduledWindowPinningCore (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule) :
    Theory (nakanoSignature parameters) :=
  sigmaNakanoScheduledFragmentationCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule ∪
    windowPinningTheory parameters interval

theorem sigmaNakanoScheduledWindowPinningCore_countable
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule) :
    Set.Countable (sigmaNakanoScheduledWindowPinningCore parameters interval
      monotonicitySchedule additivitySchedule luxemburgSchedule
      fragmentationSchedule) :=
  (sigmaNakanoScheduledFragmentationCore_countable parameters interval
    monotonicitySchedule additivitySchedule luxemburgSchedule
    fragmentationSchedule).union
      (windowPinningTheory_countable parameters interval)

theorem models_sigmaNakanoScheduledWindowPinningCore_iff
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (monotonicitySchedule : MonotonicityGuardSchedule)
    (additivitySchedule : DisjointAdditivityGuardSchedule)
    (luxemburgSchedule : LuxemburgGuardSchedule)
    (fragmentationSchedule : FragmentationGuardSchedule)
    (M : Prestructure (nakanoSignature parameters)) :
    Theory.Models (sigmaNakanoScheduledWindowPinningCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule) M ↔
      Theory.Models (sigmaNakanoScheduledFragmentationCore parameters interval
        monotonicitySchedule additivitySchedule luxemburgSchedule
        fragmentationSchedule) M ∧
      Theory.Models (windowPinningTheory parameters interval) M := by
  simp only [sigmaNakanoScheduledWindowPinningCore, Theory.Models]
  aesop

end NakanoTheory

end

end Nakano.ContinuousLogic
