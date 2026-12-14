import Nakano.ContinuousLogic.StandardModel
import Nakano.ContinuousLogic.NakanoTheory

/-!
# Canonical satisfaction of the unguarded Nakano theory

This file proves the first canonical-model theorem for the modular language.
It converts the extended modular scaling estimates to the finite real
modular, proves the quantitative faithfulness lower bound, and shows that the
canonical many-ball Nakano structure models every clause in
`sigmaNakanoNonanalyticCore` whenever the declared exponent interval contains
the pointwise exponent range.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace WeightedDefect.ExponentInterval

/-- The exponent interval contains the explicit lower and upper bounds carried
by a measurable exponent. -/
def Contains {Ω : Type*} [MeasurableSpace Ω]
    (interval : WeightedDefect.ExponentInterval) (p : Analysis.Exponent Ω) : Prop :=
  interval.lower ≤ p.lower ∧ p.upper ≤ interval.upper

end WeightedDefect.ExponentInterval

end

end Nakano.ContinuousLogic

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem realModular_scaling_of_one_le
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {r s c : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    c ^ r * p.realModular μ f ≤ p.realModular μ (c • f) ∧
      p.realModular μ (c • f) ≤ c ^ s * p.realModular μ f := by
  have hraw := Nakano.Analysis.modular_scaling_of_one_le μ p
    (f : Ω → ℝ) hc hr hs hrp hps
  have hmodScaled : p.modular μ ((c • f : p.Space μ) : Ω →ₘ[μ] ℝ) =
      Nakano.Analysis.modular μ p (c • (f : Ω → ℝ)) := by
    unfold Exponent.modular
    exact Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul c (f : Ω →ₘ[μ] ℝ))
  have hscaled : Nakano.Analysis.modular μ p (c • (f : Ω → ℝ)) ≠ ∞ := by
    rw [← Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul c (f : Ω →ₘ[μ] ℝ))]
    exact ne_of_lt (c • f).property
  have hleft : ENNReal.ofReal c ^ r * Nakano.Analysis.modular μ p f ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top)
      (ne_of_lt f.property)
  have hright : ENNReal.ofReal c ^ s * Nakano.Analysis.modular μ p f ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top)
      (ne_of_lt f.property)
  have hlower := (ENNReal.toReal_le_toReal hleft hscaled).2 hraw.1
  have hupper := (ENNReal.toReal_le_toReal hscaled hright).2 hraw.2
  constructor
  · unfold Exponent.realModular
    rw [hmodScaled]
    simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (zero_lt_one.trans_le hc).le] using hlower
  · unfold Exponent.realModular
    rw [hmodScaled]
    simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (zero_lt_one.trans_le hc).le] using hupper

theorem realModular_scaling_of_le_one
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {r s c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    c ^ s * p.realModular μ f ≤ p.realModular μ (c • f) ∧
      p.realModular μ (c • f) ≤ c ^ r * p.realModular μ f := by
  have hraw := Nakano.Analysis.modular_scaling_of_le_one μ p
    (f : Ω → ℝ) hc0 hc1 hr hs hrp hps
  have hmodScaled : p.modular μ ((c • f : p.Space μ) : Ω →ₘ[μ] ℝ) =
      Nakano.Analysis.modular μ p (c • (f : Ω → ℝ)) := by
    unfold Exponent.modular
    exact Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul c (f : Ω →ₘ[μ] ℝ))
  have hscaled : Nakano.Analysis.modular μ p (c • (f : Ω → ℝ)) ≠ ∞ := by
    rw [← Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul c (f : Ω →ₘ[μ] ℝ))]
    exact ne_of_lt (c • f).property
  have hleft : ENNReal.ofReal c ^ s * Nakano.Analysis.modular μ p f ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top)
      (ne_of_lt f.property)
  have hright : ENNReal.ofReal c ^ r * Nakano.Analysis.modular μ p f ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top)
      (ne_of_lt f.property)
  have hlower := (ENNReal.toReal_le_toReal hleft hscaled).2 hraw.1
  have hupper := (ENNReal.toReal_le_toReal hscaled hright).2 hraw.2
  constructor
  · unfold Exponent.realModular
    rw [hmodScaled]
    simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hc0.le] using hlower
  · unfold Exponent.realModular
    rw [hmodScaled]
    simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hc0.le] using hupper

/-- The real modular obeys the interval scaling window at every positive real
scale, independently of which side of one the scale lies on. -/
theorem realModular_scaling
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {r s c : ℝ} (hc0 : 0 < c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    min (c ^ r) (c ^ s) * p.realModular μ f ≤
        p.realModular μ (c • f) ∧
      p.realModular μ (c • f) ≤
        max (c ^ r) (c ^ s) * p.realModular μ f := by
  rcases le_total c 1 with hc1 | hc1
  · have hscale := p.realModular_scaling_of_le_one μ f hc0 hc1
      hr hs hrp hps
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (p.realModular_nonneg μ f)).trans hscale.1
    · exact hscale.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (p.realModular_nonneg μ f))
  · have hscale := p.realModular_scaling_of_one_le μ f hc1
      hr hs hrp hps
    constructor
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (p.realModular_nonneg μ f)).trans hscale.1
    · exact hscale.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (p.realModular_nonneg μ f))

/-- The compatible language constant gives the real-valued `Delta_2` estimate
used by the literal `(OL6)` clauses. -/
theorem realModular_deltaTwo
    (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p) (f : p.Space μ) :
    p.realModular μ ((2 : ℝ) • f) ≤
      (parameters.k₀ : ℝ) * p.realModular μ f := by
  have hraw := Nakano.Analysis.modular_deltaTwo μ p (f : Ω → ℝ)
    (s := p.upper) (k₀ := (parameters.k₀ : ℝ≥0∞))
    (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper))
    hparameters (ae_of_all μ p.nonneg) (ae_of_all μ p.le_upper)
  have hmodScaled : p.modular μ (((2 : ℝ) • f : p.Space μ) : Ω →ₘ[μ] ℝ) =
      Nakano.Analysis.modular μ p ((2 : ℝ) • (f : Ω → ℝ)) := by
    unfold Exponent.modular
    exact Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul 2 (f : Ω →ₘ[μ] ℝ))
  have hscaled : Nakano.Analysis.modular μ p ((2 : ℝ) • (f : Ω → ℝ)) ≠ ∞ := by
    rw [← Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul 2 (f : Ω →ₘ[μ] ℝ))]
    exact ne_of_lt ((2 : ℝ) • f).property
  have hright : (parameters.k₀ : ℝ≥0∞) *
      Nakano.Analysis.modular μ p f ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ne_of_lt f.property)
  have hreal := (ENNReal.toReal_le_toReal hscaled hright).2 hraw
  unfold Exponent.realModular
  rw [hmodScaled]
  simpa [Exponent.modular, ENNReal.toReal_mul] using hreal

/-- If the norm is above a positive threshold, interval scaling forces the
quantitative modular lower bound appearing in `(OL1)`. -/
theorem faithfulnessLowerBound_le_realModular_of_lt_norm
    (p : Exponent Ω) (μ : Measure Ω)
    (interval : ContinuousLogic.WeightedDefect.ExponentInterval)
    (hinterval : interval.Contains p)
    (epsilon : ContinuousLogic.NakanoTheory.PositiveRational) (f : p.Space μ)
    (hf : (epsilon.value : ℝ) < ‖f‖) :
    ContinuousLogic.NakanoTheory.faithfulnessLowerBound interval epsilon ≤
      p.realModular μ f := by
  let e : ℝ := epsilon.value
  have he : 0 < e := epsilon.realValue_pos
  let g : p.Space μ := e⁻¹ • f
  have hgNorm : 1 < ‖g‖ := by
    rw [show ‖g‖ = e⁻¹ * ‖f‖ by
      simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he)]]
    rw [inv_mul_eq_div, one_lt_div he]
    exact hf
  have hgMod : 1 < p.modular μ g := by
    apply lt_of_not_ge
    intro hmod
    have hgGauge := p.luxemburgGauge_le_one_of_modular_le_one μ g hmod
    have hgNormLe : ‖g‖ ≤ 1 := by
      simpa only [Space.norm_eq_luxemburgGauge] using hgGauge
    exact (not_le_of_gt hgNorm) hgNormLe
  have hgReal : 1 < p.realModular μ g := by
    unfold Exponent.realModular
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by simp) (ne_of_lt g.property)).2 hgMod
  have hscale := p.realModular_scaling μ g he
    (zero_le_one.trans interval.one_le_lower)
    (zero_le_one.trans (interval.one_le_lower.trans interval.lower_le_upper))
    (ae_of_all μ fun ω => hinterval.1.trans (p.lower_le ω))
    (ae_of_all μ fun ω => (p.le_upper ω).trans hinterval.2)
  have hcoefficient : 0 ≤ min (e ^ interval.lower) (e ^ interval.upper) :=
    le_min (Real.rpow_nonneg he.le _) (Real.rpow_nonneg he.le _)
  have hesmul : e • g = f := by
    dsimp [g]
    rw [← mul_smul, mul_inv_cancel₀ he.ne', one_smul]
  change min (e ^ interval.lower) (e ^ interval.upper) ≤ p.realModular μ f
  calc
    min (e ^ interval.lower) (e ^ interval.upper) =
        min (e ^ interval.lower) (e ^ interval.upper) * 1 := by ring
    _ ≤ min (e ^ interval.lower) (e ^ interval.upper) * p.realModular μ g :=
      mul_le_mul_of_nonneg_left hgReal.le hcoefficient
    _ ≤ p.realModular μ (e • g) := hscale.1
    _ = p.realModular μ f := by rw [hesmul]

end

end Nakano.Analysis.Exponent

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Banach-lattice reduct of the canonical Nakano structure is
definitionally the canonical Banach-lattice structure. -/
theorem banachLatticeReduct_standardNakanoStructure
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    banachLatticeReduct parameters
        (standardNakanoStructure parameters p μ hparameters).toPrestructure =
      (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure := by
  rfl

theorem standard_models_sigmaBL
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models (sigmaBL parameters)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaBL_iff]
  exact BanachLatticeTheory.standard_models_closedBallCoreTheory

@[simp]
theorem standard_rawModularValue
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (x : ClosedBall (p.Space μ) n) :
    rawModularValue parameters
        (standardNakanoStructure parameters p μ hparameters).toPrestructure n x =
      p.realModular μ x := by
  exact standardNakanoStructure_rawModularValue parameters p μ hparameters n
    (fun _ => x)

@[simp]
theorem standard_rawNormValue
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (x : ClosedBall (p.Space μ) n) :
    rawNormValue parameters
        (standardNakanoStructure parameters p μ hparameters).toPrestructure n x =
      ‖x.1‖ := by
  unfold rawNormValue
  rw [standardNakanoStructure_normPredicate]
  field_simp

theorem standard_models_modularZeroTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models (modularZeroTheory parameters)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atRadius n =>
      rw [ModularZeroAxiom.condition_satisfiedBy_iff]
      rw [standard_rawModularValue]
      change p.realModular μ (0 : p.Space μ) = 0
      simp [Analysis.Exponent.realModular, p.modular_zero]

theorem standard_models_faithfulnessTheory
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models (faithfulnessTheory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atThreshold epsilon n =>
      rw [FaithfulnessAxiom.condition_satisfiedBy_iff]
      intro assignment
      rw [standard_rawNormValue, standard_rawModularValue]
      by_cases hnorm : ‖(assignment 0).1‖ ≤ (epsilon.value : ℝ)
      · exact Or.inl hnorm
      · exact Or.inr (p.faithfulnessLowerBound_le_realModular_of_lt_norm μ
          interval hinterval epsilon (assignment 0).1 (lt_of_not_ge hnorm))

theorem standard_models_convexityTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models (convexityTheory parameters)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atWeight weight n m hleft hright =>
      rw [ConvexityAxiom.condition_satisfiedBy_iff]
      intro assignment
      simp only [standard_rawModularValue]
      change p.realModular μ
          (((1 - (weight.value : ℚ) : ℚ) : ℝ) • (assignment 0).1 +
            ((weight.value : ℚ) : ℝ) • (assignment 1).1) ≤
        (1 - (weight.value : ℝ)) * p.realModular μ (assignment 0).1 +
          (weight.value : ℝ) * p.realModular μ (assignment 1).1
      have hweight0 : 0 ≤ (weight.value : ℝ) := by
        exact_mod_cast weight.value_nonneg
      have hweight1 : 0 ≤ 1 - (weight.value : ℝ) := by
        exact sub_nonneg.mpr (by exact_mod_cast weight.value_le_one)
      have hconv := p.realModular_convex μ (assignment 0).1 (assignment 1).1
        (a := 1 - (weight.value : ℝ)) (b := (weight.value : ℝ))
        hweight1 hweight0 (by ring)
      simpa only [Rat.cast_sub, Rat.cast_one] using hconv

theorem standard_models_scalingWindowTheory
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models (scalingWindowTheory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atScale scale n m hscale =>
      rw [ScalingWindowAxiom.condition_satisfiedBy_iff]
      intro assignment
      simp only [standard_rawModularValue]
      change min ((scale.value : ℝ) ^ interval.lower)
            ((scale.value : ℝ) ^ interval.upper) *
            p.realModular μ (assignment 0).1 ≤
          p.realModular μ ((scale.value : ℝ) • (assignment 0).1) ∧
        p.realModular μ ((scale.value : ℝ) • (assignment 0).1) ≤
          max ((scale.value : ℝ) ^ interval.lower)
            ((scale.value : ℝ) ^ interval.upper) *
            p.realModular μ (assignment 0).1
      apply p.realModular_scaling μ (assignment 0).1
      · exact_mod_cast scale.value_pos
      · exact zero_le_one.trans interval.one_le_lower
      · exact zero_le_one.trans (interval.one_le_lower.trans interval.lower_le_upper)
      · exact ae_of_all μ fun ω => hinterval.1.trans (p.lower_le ω)
      · exact ae_of_all μ fun ω => (p.le_upper ω).trans hinterval.2

theorem standard_models_deltaTwoTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models (deltaTwoTheory parameters)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atRadius n m hscale =>
      rw [DeltaTwoAxiom.condition_satisfiedBy_iff]
      intro assignment
      simp only [standard_rawModularValue]
      change p.realModular μ ((2 : ℝ) • (assignment 0).1) ≤
        (parameters.k₀ : ℝ) * p.realModular μ (assignment 0).1
      exact p.realModular_deltaTwo μ parameters hparameters (assignment 0).1

/-- The canonical many-ball Nakano structure models the complete currently
formalized unguarded core. -/
theorem standard_models_sigmaNakanoNonanalyticCore
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models (sigmaNakanoNonanalyticCore parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoNonanalyticCore_iff]
  exact ⟨standard_models_sigmaBL parameters p μ hparameters,
    standard_models_modularZeroTheory parameters p μ hparameters,
    standard_models_faithfulnessTheory parameters interval p μ hparameters hinterval,
    standard_models_convexityTheory parameters p μ hparameters,
    standard_models_scalingWindowTheory parameters interval p μ hparameters hinterval,
    standard_models_deltaTwoTheory parameters p μ hparameters⟩

end NakanoTheory

end

end Nakano.ContinuousLogic
