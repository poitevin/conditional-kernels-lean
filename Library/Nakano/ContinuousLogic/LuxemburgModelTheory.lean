import Nakano.ContinuousLogic.AdditivityModelTheory
import Nakano.ContinuousLogic.OrliczTheory

/-!
# Canonical satisfaction of the scheduled Luxemburg-gauge clauses

This file proves the exact modular/norm unit-ball equivalence in real-valued
form, derives quantitative forward and reverse `(OL5)` estimates, constructs
explicit positive-rational guard schedules, and proves the canonical Nakano
many-ball structure models the scheduled Orlicz core through `(OL5)`.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `f` lies within `sigma` above the scale `lambda`, then the modular of
`lambda⁻¹ f` lies within the raw Lipschitz error of one. -/
theorem realModular_inv_smul_le_one_add_of_norm_lt
    (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p)
    (m : ContinuousLogic.BallRadius) (f : p.Space μ)
    {lambda sigma : ℝ} (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    (hscaled : ‖lambda⁻¹ • f‖ ≤ (m : ℕ))
    (hnorm : ‖f‖ < lambda + sigma) :
    p.realModular μ (lambda⁻¹ • f) ≤
      1 + ((ContinuousLogic.modularBound parameters (m + m) : ℝ) / (m : ℕ)) *
        (sigma / lambda) := by
  let g : p.Space μ := lambda⁻¹ • f
  let t : ℝ := sigma / lambda
  let c : ℝ := (1 + t)⁻¹
  let h : p.Space μ := c • g
  have ht : 0 < t := div_pos hsigma hlambda
  have hc : 0 < c := by
    change 0 < (1 + t)⁻¹
    exact inv_pos.mpr (by linarith)
  have hc1 : c ≤ 1 := by
    change (1 + t)⁻¹ ≤ 1
    rw [inv_le_one₀ (by linarith)]
    linarith
  have hgNorm : ‖g‖ < 1 + t := by
    change ‖lambda⁻¹ • f‖ < 1 + sigma / lambda
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlambda)]
    calc
      lambda⁻¹ * ‖f‖ < lambda⁻¹ * (lambda + sigma) :=
        mul_lt_mul_of_pos_left hnorm (inv_pos.mpr hlambda)
      _ = 1 + sigma / lambda := by field_simp
  have hhNorm : ‖h‖ < 1 := by
    change ‖c • g‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc
      c * ‖g‖ < c * (1 + t) := mul_lt_mul_of_pos_left hgNorm hc
      _ = 1 := by dsimp [c]; field_simp
  have hhMod : p.realModular μ h ≤ 1 :=
    (p.norm_le_one_iff_realModular_le_one μ h).mp hhNorm.le
  have hcNonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hgh : g - h = (1 - c) • g := by
    dsimp [h]
    module
  have hdistance : ‖g - h‖ ≤ t := by
    rw [hgh, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcNonneg]
    calc
      (1 - c) * ‖g‖ ≤ (1 - c) * (1 + t) :=
        mul_le_mul_of_nonneg_left hgNorm.le hcNonneg
      _ = t := by dsimp [c]; field_simp; ring
  have hhBound : ‖h‖ ≤ (m : ℕ) := by
    exact hhNorm.le.trans (by exact_mod_cast m.one_le)
  have hlip := p.abs_realModular_sub_le μ parameters hparameters m
    g h hscaled hhBound
  have hcoefficient :
      0 ≤ (ContinuousLogic.modularBound parameters (m + m) : ℝ) / (m : ℕ) := by
    positivity
  calc
    p.realModular μ g ≤ p.realModular μ h +
        |p.realModular μ g - p.realModular μ h| := by
      linarith [le_abs_self (p.realModular μ g - p.realModular μ h)]
    _ ≤ 1 + ((ContinuousLogic.modularBound parameters (m + m) : ℝ) / (m : ℕ)) *
        ‖g - h‖ := add_le_add hhMod hlip
    _ ≤ 1 + ((ContinuousLogic.modularBound parameters (m + m) : ℝ) / (m : ℕ)) *
        t := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdistance hcoefficient)

/-- If the modular of `lambda⁻¹ f` is within `rho/lambda` above one, then
the norm of `f` is at most `lambda + rho`. -/
theorem norm_le_add_of_realModular_inv_smul_lt
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {lambda rho : ℝ} (hlambda : 0 < lambda) (hrho : 0 < rho)
    (hmod : p.realModular μ (lambda⁻¹ • f) < 1 + rho / lambda) :
    ‖f‖ ≤ lambda + rho := by
  let g : p.Space μ := lambda⁻¹ • f
  let c : ℝ := lambda / (lambda + rho)
  let h : p.Space μ := c • g
  have hsum : 0 < lambda + rho := add_pos hlambda hrho
  have hc : 0 < c := div_pos hlambda hsum
  have hc1 : c ≤ 1 := (div_le_one hsum).2 (by linarith)
  have hscale := p.realModular_scaling_of_le_one μ g hc hc1
    (zero_le_one.trans p.one_le_lower)
    (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper))
    (ae_of_all μ p.lower_le) (ae_of_all μ p.le_upper)
  have hpow : c ^ p.lower ≤ c :=
    Real.rpow_le_self_of_le_one hc.le hc1 p.one_le_lower
  have hmodh : p.realModular μ h < 1 := by
    dsimp [h]
    calc
      p.realModular μ (c • g) ≤ c ^ p.lower * p.realModular μ g := hscale.2
      _ ≤ c * p.realModular μ g :=
        mul_le_mul_of_nonneg_right hpow (p.realModular_nonneg μ g)
      _ < c * (1 + rho / lambda) := mul_lt_mul_of_pos_left hmod hc
      _ = 1 := by dsimp [c]; field_simp
  have hhNorm : ‖h‖ ≤ 1 :=
    (p.norm_le_one_iff_realModular_le_one μ h).mpr hmodh.le
  have hh : h = (lambda + rho)⁻¹ • f := by
    dsimp [h, g, c]
    rw [smul_smul]
    congr 1
    field_simp
  have hnormScaled : ‖(lambda + rho)⁻¹ • f‖ ≤ 1 := hh ▸ hhNorm
  calc
    ‖f‖ = (lambda + rho) * ‖(lambda + rho)⁻¹ • f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum)]
      field_simp
    _ ≤ (lambda + rho) * 1 :=
      mul_le_mul_of_nonneg_left hnormScaled hsum.le
    _ = lambda + rho := mul_one _

end

end Nakano.Analysis.Exponent

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

/-- The exact rational Lipschitz coefficient on the target ball of `(OL5)`. -/
def luxemburgForwardRationalCoefficient
    (parameters : LanguageParameters) (m : BallRadius) : ℚ :=
  (parameters.k₀ ^ Nat.clog 2 ((m + m : BallRadius) : ℕ) : ℚ) / (m : ℕ)

theorem luxemburgForwardRationalCoefficient_pos
    (parameters : LanguageParameters) (m : BallRadius) :
    0 < luxemburgForwardRationalCoefficient parameters m := by
  unfold luxemburgForwardRationalCoefficient
  apply div_pos
  · exact_mod_cast pow_pos
      (lt_of_lt_of_le (by norm_num : 0 < 2) parameters.two_le_k₀)
      (Nat.clog 2 ((m + m : BallRadius) : ℕ))
  · exact_mod_cast m.pos

theorem luxemburgForwardRationalCoefficient_realValue
    (parameters : LanguageParameters) (m : BallRadius) :
    (luxemburgForwardRationalCoefficient parameters m : ℝ) =
      (modularBound parameters (m + m) : ℝ) / (m : ℕ) := by
  simp [luxemburgForwardRationalCoefficient, modularBound]

/-- The standard forward `(OL5)` radius. -/
def standardLuxemburgForwardGuardRadius
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    (_n m : BallRadius) (rho : PositiveRational) : PositiveRational where
  value := rho.value * scale.value /
    luxemburgForwardRationalCoefficient parameters m
  positive := div_pos (mul_pos rho.positive scale.value_pos)
    (luxemburgForwardRationalCoefficient_pos parameters m)

/-- The standard reverse `(OL5)` radius. -/
def standardLuxemburgReverseGuardRadius
    (scale : PositiveDyadic) (_n _m : BallRadius)
    (rho : PositiveRational) : PositiveRational where
  value := rho.value / scale.value
  positive := div_pos rho.positive scale.value_pos

/-- The explicit standard schedule for both `(OL5)` directions. -/
def standardLuxemburgGuardSchedule
    (parameters : LanguageParameters) : LuxemburgGuardSchedule
  | .forward, scale, n, m, rho =>
      standardLuxemburgForwardGuardRadius parameters scale n m rho
  | .reverse, scale, n, m, rho =>
      standardLuxemburgReverseGuardRadius scale n m rho

@[simp]
theorem standardLuxemburgForwardGuardRadius_realValue
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    (n m : BallRadius) (rho : PositiveRational) :
    ((standardLuxemburgForwardGuardRadius parameters scale n m rho).value : ℝ) =
      (rho.value : ℝ) * (scale.value : ℝ) /
        ((modularBound parameters (m + m) : ℝ) / (m : ℕ)) := by
  rw [standardLuxemburgForwardGuardRadius, Rat.cast_div, Rat.cast_mul,
    luxemburgForwardRationalCoefficient_realValue]

@[simp]
theorem standardLuxemburgReverseGuardRadius_realValue
    (scale : PositiveDyadic) (n m : BallRadius) (rho : PositiveRational) :
    ((standardLuxemburgReverseGuardRadius scale n m rho).value : ℝ) =
      (rho.value : ℝ) / (scale.value : ℝ) := by
  rw [standardLuxemburgReverseGuardRadius, Rat.cast_div]

theorem luxemburgForwardCoefficient_mul_standardGuardRatio
    (parameters : LanguageParameters) (scale : PositiveDyadic)
    (n m : BallRadius) (rho : PositiveRational) :
    ((modularBound parameters (m + m) : ℝ) / (m : ℕ)) *
        (((standardLuxemburgForwardGuardRadius parameters scale n m rho).value : ℝ) /
          (scale.value : ℝ)) =
      (rho.value : ℝ) := by
  rw [standardLuxemburgForwardGuardRadius_realValue]
  have hscale : (scale.value : ℝ) ≠ 0 := by
    exact_mod_cast scale.value_pos.ne'
  have hboundPos : 0 < (modularBound parameters (m + m) : ℝ) := by
    exact_mod_cast modularBound_pos parameters (m + m)
  have hmPos : 0 < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hcoef : (modularBound parameters (m + m) : ℝ) / (m : ℕ) ≠ 0 := by
    exact (div_pos hboundPos hmPos).ne'
  rw [div_div]
  field_simp [hscale, hcoef]

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem standard_luxemburgScaledTerm_val
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (scale : PositiveDyadic)
    {n m : BallRadius}
    (hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤
      ((m : ℕ) : ℚ≥0))
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (BanachLatticeTheory.unaryContext n)) :
    ((luxemburgScaledTerm parameters scale hscale).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 =
      (((scale.value⁻¹ : ℚ) : ℝ) • (assignment 0).1) := by
  rfl

theorem standard_models_luxemburgGaugeTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models
      (luxemburgGaugeTheory parameters
        (standardLuxemburgGuardSchedule parameters))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atTolerance direction scale n m hscale rho =>
      cases direction with
      | forward =>
          rw [LuxemburgGaugeAxiom.forward_condition_satisfiedBy_iff]
          intro assignment hguard
          simp only [standardLuxemburgGuardSchedule] at hguard
          rw [standard_rawNormValue] at hguard
          rw [standard_rawModularValue, standard_luxemburgScaledTerm_val]
          have hforward := p.realModular_inv_smul_le_one_add_of_norm_lt μ parameters
            hparameters m (assignment 0).1
            (by exact_mod_cast scale.value_pos)
            (standardLuxemburgForwardGuardRadius parameters scale n m rho).realValue_pos
            (by
              have hterm := ((luxemburgScaledTerm parameters scale hscale).realize
                (standardNakanoStructure parameters p μ hparameters).toPrestructure
                assignment).2
              rw [standard_luxemburgScaledTerm_val] at hterm
              convert hterm using 1
              norm_cast)
            hguard
          calc
            p.realModular μ (((scale.value⁻¹ : ℚ) : ℝ) • (assignment 0).1) =
                p.realModular μ ((scale.value : ℝ)⁻¹ • (assignment 0).1) := by
              congr 2
              norm_cast
            _ ≤ 1 +
                ((modularBound parameters (m + m) : ℝ) / (m : ℕ)) *
                  (((standardLuxemburgForwardGuardRadius parameters scale n m rho).value : ℝ) /
                    (scale.value : ℝ)) := hforward
            _ = 1 + (rho.value : ℝ) := by
              rw [luxemburgForwardCoefficient_mul_standardGuardRatio]
      | reverse =>
          rw [LuxemburgGaugeAxiom.reverse_condition_satisfiedBy_iff]
          intro assignment hguard
          simp only [standardLuxemburgGuardSchedule] at hguard
          rw [standard_rawModularValue, standard_luxemburgScaledTerm_val] at hguard
          rw [standard_rawNormValue]
          exact p.norm_le_add_of_realModular_inv_smul_lt μ (assignment 0).1
            (by exact_mod_cast scale.value_pos) rho.realValue_pos (by
              rw [standardLuxemburgReverseGuardRadius_realValue] at hguard
              convert hguard using 1
              congr 2
              norm_cast)

/-- The canonical many-ball structure models the proper scheduled core through
both directions of `(OL5)` for the explicit standard schedules. -/
theorem standard_models_sigmaNakanoScheduledOrliczCore
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models
      (sigmaNakanoScheduledOrliczCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters)
        (standardLuxemburgGuardSchedule parameters))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledOrliczCore_iff]
  exact ⟨standard_models_sigmaNakanoScheduledMonotonicityCore parameters interval
      p μ hparameters hinterval,
    standard_models_disjointAdditivityTheory parameters p μ hparameters,
    standard_models_luxemburgGaugeTheory parameters p μ hparameters⟩

end NakanoTheory

end

end Nakano.ContinuousLogic
