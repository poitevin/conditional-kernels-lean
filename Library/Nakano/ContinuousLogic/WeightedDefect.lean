import Nakano.ContinuousLogic.DecompositionType
import ContinuousLogic.Syntax.Countable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The weighted Nakano profile-defect connective

This file formalizes the analytic representation of the continuous connective
`Psi_lambda` from `axioms`, Remark `rem:formal-defect`.  The key issue is
continuity at zero modular mass: the clamped ratios need not converge there,
but their positive logarithm is uniformly bounded and is multiplied by the
mass.
-/

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace WeightedDefect

/-- The compact exponent interval `K = [r,s]` fixed by the manuscript. -/
structure ExponentInterval where
  lower : ℝ
  upper : ℝ
  one_le_lower : 1 ≤ lower
  lower_le_upper : lower ≤ upper

/-- The four positive clamping endpoints used for a scale and its inverse. -/
structure Window where
  forwardLower : ℝ
  forwardUpper : ℝ
  backwardLower : ℝ
  backwardUpper : ℝ
  forwardLower_pos : 0 < forwardLower
  forwardLower_le_upper : forwardLower ≤ forwardUpper
  backwardLower_pos : 0 < backwardLower
  backwardLower_le_upper : backwardLower ≤ backwardUpper

/-- The clamping window
`[min(lambda^r,lambda^s), max(lambda^r,lambda^s)]` and its inverse-scale
counterpart. -/
def Window.ofScale (interval : ExponentInterval) (scale : ℚ)
    (hscale : 0 < scale) : Window where
  forwardLower := min ((scale : ℝ) ^ interval.lower)
    ((scale : ℝ) ^ interval.upper)
  forwardUpper := max ((scale : ℝ) ^ interval.lower)
    ((scale : ℝ) ^ interval.upper)
  backwardLower := min (((scale⁻¹ : ℚ) : ℝ) ^ interval.lower)
    (((scale⁻¹ : ℚ) : ℝ) ^ interval.upper)
  backwardUpper := max (((scale⁻¹ : ℚ) : ℝ) ^ interval.lower)
    (((scale⁻¹ : ℚ) : ℝ) ^ interval.upper)
  forwardLower_pos := by
    apply lt_min
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hscale) _
    · exact Real.rpow_pos_of_pos (by exact_mod_cast hscale) _
  forwardLower_le_upper := min_le_max
  backwardLower_pos := by
    have hinverse : (0 : ℝ) < ((scale⁻¹ : ℚ) : ℝ) := by
      exact_mod_cast inv_pos.mpr hscale
    exact lt_min (Real.rpow_pos_of_pos hinverse _)
      (Real.rpow_pos_of_pos hinverse _)
  backwardLower_le_upper := min_le_max

/-- The clamped ratio `v/u`, with an arbitrary in-window value at `u = 0`.
The choice at zero disappears after multiplication by `u`. -/
def clampedRatio (lower upper u v : ℝ) : ℝ :=
  if u = 0 then lower else max lower (min (v / u) upper)

/-- Rescaling numerator and denominator by their predicate-range bounds is
exactly equivalent to correcting the normalized numerator before division. -/
theorem clampedRatio_normalization (lower upper massBound scaledBound x y : ℝ)
    (hmassBound : 0 < massBound) :
    clampedRatio lower upper x ((scaledBound / massBound) * y) =
      clampedRatio lower upper (massBound * x) (scaledBound * y) := by
  by_cases hx : x = 0
  · simp [clampedRatio, hx]
  · have hmx : massBound * x ≠ 0 := mul_ne_zero hmassBound.ne' hx
    simp only [clampedRatio, hx, hmx, if_false]
    congr 2
    field_simp

theorem lower_le_clampedRatio {lower upper u v : ℝ} :
    lower ≤ clampedRatio lower upper u v := by
  by_cases hu : u = 0
  · simp [clampedRatio, hu]
  · simp only [clampedRatio, hu, if_false]
    exact le_max_left _ _

theorem clampedRatio_le_upper {lower upper u v : ℝ}
    (h : lower ≤ upper) :
    clampedRatio lower upper u v ≤ upper := by
  by_cases hu : u = 0
  · simpa [clampedRatio, hu] using h
  · simp only [clampedRatio, hu, if_false]
    exact max_le h (min_le_right _ _)

theorem clampedRatio_pos {lower upper u v : ℝ}
    (hlower : 0 < lower) :
    0 < clampedRatio lower upper u v :=
  hlower.trans_le lower_le_clampedRatio

/-- The manuscript's raw weighted profile defect, before normalization to
the truth-value interval. -/
def raw (window : Window) (ratioScale : ℝ)
    (values : Fin 3 → TruthValue) : ℝ :=
  let u := (values 0 : ℝ)
  let forward := clampedRatio window.forwardLower window.forwardUpper u
    (ratioScale * (values 1 : ℝ))
  let backward := clampedRatio window.backwardLower window.backwardUpper u
    (ratioScale * (values 2 : ℝ))
  u * max (Real.log (forward * backward)) 0

/-- The literal real-valued `Psi_lambda(u,v,w)` on raw modular values. -/
def semanticRaw (window : Window) (u v w : ℝ) : ℝ :=
  u * max (Real.log
    (clampedRatio window.forwardLower window.forwardUpper u v *
      clampedRatio window.backwardLower window.backwardUpper u w)) 0

/-- Away from zero mass, clamping is inactive whenever the raw ratio already
lies in the prescribed interval. -/
theorem clampedRatio_eq_div {lower upper u v : ℝ}
    (hu : 0 < u) (hlower : lower ≤ v / u) (hupper : v / u ≤ upper) :
    clampedRatio lower upper u v = v / u := by
  simp [clampedRatio, hu.ne', min_eq_left hupper, max_eq_right hlower]

/-- If both positive-mass ratios lie in their clamping windows, the semantic
defect is the corresponding unclamped logarithmic expression. -/
theorem semanticRaw_eq_of_pos_of_ratio_mem (window : Window)
    {u v w : ℝ} (hu : 0 < u)
    (hvLower : window.forwardLower ≤ v / u)
    (hvUpper : v / u ≤ window.forwardUpper)
    (hwLower : window.backwardLower ≤ w / u)
    (hwUpper : w / u ≤ window.backwardUpper) :
    semanticRaw window u v w =
      u * max (Real.log ((v / u) * (w / u))) 0 := by
  rw [semanticRaw,
    clampedRatio_eq_div hu hvLower hvUpper,
    clampedRatio_eq_div hu hwLower hwUpper]

/-- The mass factor makes the raw semantic defect exactly zero at zero mass,
independently of the two scaled values. -/
@[simp]
theorem semanticRaw_zero (window : Window) (v w : ℝ) :
    semanticRaw window 0 v w = 0 := by
  simp [semanticRaw]

/-- The connective's normalization restores all three raw predicate ranges
before evaluating the manuscript's weighted defect. -/
theorem normalize_raw (window : Window) (massBound scaledBound : ℝ)
    (hmassBound : 0 < massBound) (values : Fin 3 → TruthValue) :
    massBound * raw window (scaledBound / massBound) values =
      semanticRaw window
        (massBound * (values 0 : ℝ))
        (scaledBound * (values 1 : ℝ))
        (scaledBound * (values 2 : ℝ)) := by
  simp only [raw, semanticRaw]
  rw [clampedRatio_normalization _ _ _ _ _ _ hmassBound,
    clampedRatio_normalization _ _ _ _ _ _ hmassBound]
  ring

/-- A uniform coefficient bounding the logarithmic factor. -/
def logBound (window : Window) : ℝ :=
  max (Real.log (window.forwardUpper * window.backwardUpper)) 0

theorem logBound_nonneg (window : Window) : 0 ≤ logBound window :=
  le_max_right _ _

theorem raw_nonneg (window : Window) (ratioScale : ℝ)
    (values : Fin 3 → TruthValue) :
    0 ≤ raw window ratioScale values := by
  exact mul_nonneg (values 0).property.1 (le_max_right _ _)

theorem logarithmicFactor_le_logBound (window : Window)
    (ratioScale : ℝ) (values : Fin 3 → TruthValue) :
    max (Real.log
      (clampedRatio window.forwardLower window.forwardUpper (values 0)
        (ratioScale * (values 1)) *
       clampedRatio window.backwardLower window.backwardUpper (values 0)
        (ratioScale * (values 2)))) 0 ≤ logBound window := by
  apply max_le_max_right
  apply Real.log_le_log
  · exact mul_pos
      (clampedRatio_pos window.forwardLower_pos)
      (clampedRatio_pos window.backwardLower_pos)
  · exact mul_le_mul
      (clampedRatio_le_upper window.forwardLower_le_upper)
      (clampedRatio_le_upper window.backwardLower_le_upper)
      (clampedRatio_pos window.backwardLower_pos).le
      (window.forwardLower_pos.trans_le
        window.forwardLower_le_upper).le

theorem raw_le (window : Window) (ratioScale : ℝ)
    (values : Fin 3 → TruthValue) :
    raw window ratioScale values ≤ logBound window * (values 0 : ℝ) := by
  change (values 0 : ℝ) * max (Real.log
      (clampedRatio window.forwardLower window.forwardUpper (values 0)
        (ratioScale * (values 1)) *
       clampedRatio window.backwardLower window.backwardUpper (values 0)
        (ratioScale * (values 2)))) 0 ≤ _
  calc
    _ ≤ (values 0 : ℝ) * logBound window :=
      mul_le_mul_of_nonneg_left
        (logarithmicFactor_le_logBound window ratioScale values)
        (values 0).property.1
    _ = _ := mul_comm _ _

theorem continuousAt_raw_of_mass_ne_zero (window : Window) (ratioScale : ℝ)
    (values : Fin 3 → TruthValue) (hmass : (values 0 : ℝ) ≠ 0) :
    ContinuousAt (raw window ratioScale) values := by
  let mass : (Fin 3 → TruthValue) → ℝ := fun x ↦ (x 0 : ℝ)
  let forwardValue : (Fin 3 → TruthValue) → ℝ := fun x ↦ (x 1 : ℝ)
  let backwardValue : (Fin 3 → TruthValue) → ℝ := fun x ↦ (x 2 : ℝ)
  have hmassContinuous : Continuous mass :=
    continuous_subtype_val.comp (continuous_apply 0)
  have hforwardContinuous : Continuous forwardValue :=
    continuous_subtype_val.comp (continuous_apply 1)
  have hbackwardContinuous : Continuous backwardValue :=
    continuous_subtype_val.comp (continuous_apply 2)
  let forwardRatio : (Fin 3 → TruthValue) → ℝ := fun x ↦
    max window.forwardLower
      (min (ratioScale * forwardValue x / mass x) window.forwardUpper)
  let backwardRatio : (Fin 3 → TruthValue) → ℝ := fun x ↦
    max window.backwardLower
      (min (ratioScale * backwardValue x / mass x) window.backwardUpper)
  have hforwardRatio : ContinuousAt forwardRatio values := by
    exact (continuousAt_const.max
      (((continuousAt_const.mul hforwardContinuous.continuousAt).div
        hmassContinuous.continuousAt hmass).min continuousAt_const))
  have hbackwardRatio : ContinuousAt backwardRatio values := by
    exact (continuousAt_const.max
      (((continuousAt_const.mul hbackwardContinuous.continuousAt).div
        hmassContinuous.continuousAt hmass).min continuousAt_const))
  have hproduct_pos : 0 < forwardRatio values * backwardRatio values := by
    apply mul_pos
    · exact window.forwardLower_pos.trans_le (le_max_left _ _)
    · exact window.backwardLower_pos.trans_le (le_max_left _ _)
  let ordinary : (Fin 3 → TruthValue) → ℝ := fun x ↦
    mass x * max (Real.log (forwardRatio x * backwardRatio x)) 0
  have hordinary : ContinuousAt ordinary values := by
    exact hmassContinuous.continuousAt.mul
      (((hforwardRatio.mul hbackwardRatio).log hproduct_pos.ne').max continuousAt_const)
  apply hordinary.congr_of_eventuallyEq
  filter_upwards [hmassContinuous.continuousAt.eventually_ne hmass] with x hx
  simp [ordinary, raw, forwardRatio, backwardRatio, mass, forwardValue,
    backwardValue, clampedRatio, hx]

theorem continuousAt_raw_of_mass_eq_zero (window : Window) (ratioScale : ℝ)
    (values : Fin 3 → TruthValue) (hmass : (values 0 : ℝ) = 0) :
    ContinuousAt (raw window ratioScale) values := by
  have hmassContinuous : Continuous
      (fun x : Fin 3 → TruthValue ↦ (x 0 : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply 0)
  have hlower : (fun _ : Fin 3 → TruthValue ↦ (0 : ℝ)) ≤
      raw window ratioScale :=
    fun x ↦ raw_nonneg window ratioScale x
  have hupper : raw window ratioScale ≤
      fun x ↦ logBound window * (x 0 : ℝ) :=
    fun x ↦ raw_le window ratioScale x
  have hboundContinuous : Continuous
      (fun x : Fin 3 → TruthValue ↦ logBound window * (x 0 : ℝ)) :=
    continuous_const.mul hmassContinuous
  have hboundTendsto : Filter.Tendsto
      (fun x : Fin 3 → TruthValue ↦ logBound window * (x 0 : ℝ))
      (nhds values) (nhds (logBound window * (values 0 : ℝ))) :=
    hboundContinuous.continuousAt
  have hsqueeze : Filter.Tendsto (raw window ratioScale) (nhds values) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (by simpa [hmass] using hboundTendsto)
      hlower hupper
  simpa [ContinuousAt, raw, hmass] using hsqueeze

theorem continuous_raw (window : Window) (ratioScale : ℝ) :
    Continuous (raw window ratioScale) := by
  rw [continuous_iff_continuousAt]
  intro values
  by_cases hmass : (values 0 : ℝ) = 0
  · exact continuousAt_raw_of_mass_eq_zero window ratioScale values hmass
  · exact continuousAt_raw_of_mass_ne_zero window ratioScale values hmass

/-- A directly usable truth-value connective.  The explicit final clamp
records the kernel normalization whose threshold semantics are proved at the
finite partition-defect layer. -/
noncomputable def connective (window : Window) (massBound scaledBound : ℝ) :
    Connective 3 :=
  Connective.ofContinuous
    (fun values ↦ clampTruthValue
      (massBound * raw window (scaledBound / massBound) values))
    (continuous_clampTruthValue.comp
      (continuous_const.mul (continuous_raw window (scaledBound / massBound))))

@[simp]
theorem connective_apply (window : Window) (massBound scaledBound : ℝ)
    (values : Fin 3 → TruthValue) :
    connective window massBound scaledBound values = clampTruthValue
      (massBound * raw window (scaledBound / massBound) values) :=
  rfl

end WeightedDefect

namespace NakanoTerm

variable {arity : ℕ}
variable {parameters : LanguageParameters}
variable {Γ : Context (nakanoSignature parameters) arity}

/-- Rational scalar multiplication directly in the full Nakano language. -/
def smul (q : ℚ) (n N : BallRadius)
    (h : q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0))
    (term : Term (nakanoSignature parameters) Γ n) :
    Term (nakanoSignature parameters) Γ N :=
  .func (.smul q n N h) (fun _ ↦ term)

end NakanoTerm

namespace NakanoFormula

variable {arity : ℕ}
variable {parameters : LanguageParameters}
variable {Γ : Context (nakanoSignature parameters) arity}

/-- Apply the normalized modular predicate to a full-language term. -/
def modular {n : BallRadius}
    (term : Term (nakanoSignature parameters) Γ n) :
    Formula (nakanoSignature parameters) Γ :=
  .predicate (.modular n) (fun _ ↦ term)

/-- The normalized truth-value formula denoting the manuscript's raw
weighted defect at a rational scale and its inverse. -/
def weightedDefect (parameters : LanguageParameters)
    {formulaArity : ℕ}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (window : WeightedDefect.Window) {n N : BallRadius} (scale : ℚ)
    (hforward : scale.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0))
    (hbackward : scale⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0))
    (term : Term (nakanoSignature parameters) formulaContext n) :
    Formula (nakanoSignature parameters) formulaContext :=
  .connective
    (WeightedDefect.connective window (modularBound parameters n)
      (modularBound parameters N))
    ![modular term,
      modular (NakanoTerm.smul scale n N hforward term),
      modular (NakanoTerm.smul scale⁻¹ n N hbackward term)]

@[simp]
theorem weightedDefect_realize
    {formulaArity : ℕ} {parameters : LanguageParameters}
    {formulaContext : Context (nakanoSignature parameters) formulaArity}
    (M : Prestructure (nakanoSignature parameters))
    (window : WeightedDefect.Window) {n N : BallRadius} (scale : ℚ)
    (hforward : scale.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0))
    (hbackward : scale⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0))
    (term : Term (nakanoSignature parameters) formulaContext n)
    (assignment : M.Assignment formulaContext) :
    ((weightedDefect parameters window scale hforward hbackward term).realize
      M assignment : ℝ) =
      max 0 (min 1 (WeightedDefect.semanticRaw window
        ((modularBound parameters n : ℝ) *
          (M.predicateInterpretation (.modular n)
            (fun _ ↦ term.realize M assignment) : ℝ))
        ((modularBound parameters N : ℝ) *
          (M.predicateInterpretation (.modular N)
            (fun _ ↦ (NakanoTerm.smul scale n N hforward term).realize
              M assignment) : ℝ))
        ((modularBound parameters N : ℝ) *
          (M.predicateInterpretation (.modular N)
            (fun _ ↦ (NakanoTerm.smul scale⁻¹ n N hbackward term).realize
              M assignment) : ℝ)))) := by
  have hmassBound : 0 < (modularBound parameters n : ℝ) := by
    exact_mod_cast modularBound_pos parameters n
  simp only [weightedDefect, Formula.realize,
    WeightedDefect.connective_apply, clampTruthValue_coe]
  rw [WeightedDefect.normalize_raw _ _ _ hmassBound]
  rfl

end NakanoFormula

end

end Nakano.ContinuousLogic
