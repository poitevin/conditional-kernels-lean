import Nakano.ContinuousLogic.StandardModelTheory

/-!
# Canonical satisfaction of scheduled modular monotonicity

This file constructs an explicit positive-rational guard schedule for the
manuscript's `(OL2)` clauses.  The proof derives quantitative approximate
monotonicity from the already proved Lipschitz bound for the real modular and
lattice monotonicity; no schedule-correctness hypothesis is stored as data.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

/-- A conservative rational guard radius for `(OL2)`: divide the target
tolerance by the raw modular bound on `B_(2n)`. -/
def standardMonotonicityGuardRadius
    (parameters : LanguageParameters) (n : BallRadius)
    (rho : PositiveRational) : PositiveRational where
  value := rho.value /
    (parameters.k₀ ^ Nat.clog 2 ((n + n : BallRadius) : ℕ) : ℕ)
  positive := by
    apply div_pos rho.positive
    exact_mod_cast pow_pos
      (lt_of_lt_of_le (by norm_num : 0 < 2) parameters.two_le_k₀)
      (Nat.clog 2 ((n + n : BallRadius) : ℕ))

/-- The explicit `(OL2)` schedule used by the canonical model. -/
def standardMonotonicityGuardSchedule
    (parameters : LanguageParameters) : MonotonicityGuardSchedule :=
  fun n rho ↦ standardMonotonicityGuardRadius parameters n rho

@[simp]
theorem standardMonotonicityGuardRadius_realValue
    (parameters : LanguageParameters) (n : BallRadius)
    (rho : PositiveRational) :
    ((standardMonotonicityGuardRadius parameters n rho).value : ℝ) =
      (rho.value : ℝ) / modularBound parameters (n + n) := by
  simp [standardMonotonicityGuardRadius, modularBound]

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem standard_monotonicityGuardTerm_val
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (n : BallRadius)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (BanachLatticeTheory.binaryContext n)) :
    ((monotonicityGuardTerm parameters n).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 =
      (|(assignment 0).1| - |(assignment 1).1|) ⊔ 0 := by
  rw [monotonicityGuardTerm, BanachLatticeTerm.realize_toNakano]
  change
    ((BanachLatticeTerm.sup
      (BanachLatticeTerm.sub
        (BanachLatticeTerm.abs
          (.variable (.ofIndex 0) : Term banachLatticeSignature
            (BanachLatticeTheory.binaryContext n) n))
        (BanachLatticeTerm.abs
          (.variable (.ofIndex 1) : Term banachLatticeSignature
            (BanachLatticeTheory.binaryContext n) n)))
      (.func (.zero (n + n)) nofun)).realize
        (standardBanachLatticeStructure (E := p.Space μ)).toPrestructure
        assignment).1 = _
  simp
  rfl

end NakanoTheory

end

end Nakano.ContinuousLogic

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem realModular_abs (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) :
    p.realModular μ |f| = p.realModular μ f := by
  unfold realModular
  rw [Space.coe_abs, p.modular_abs]

theorem realModular_mono_abs (p : Exponent Ω) (μ : Measure Ω)
    {f g : p.Space μ} (hfg : |f| ≤ |g|) :
    p.realModular μ f ≤ p.realModular μ g := by
  unfold realModular
  exact ENNReal.toReal_mono (ne_of_lt g.property) (p.modular_mono_abs μ hfg)

/-- Quantitative modular monotonicity: if the positive part of
`|f| - |g|` is small in norm, then the modular excess is controlled by the
proved raw Lipschitz coefficient on `B_n`. -/
theorem realModular_le_add_of_posPart_norm_lt
    (p : Exponent Ω) (μ : Measure Ω)
    (parameters : ContinuousLogic.LanguageParameters)
    (hparameters : parameters.Compatible p)
    (n : ContinuousLogic.BallRadius) (f g : p.Space μ)
    (hf : ‖f‖ ≤ (n : ℕ))
    {σ : ℝ} (hguard : ‖(|f| - |g|) ⊔ 0‖ < σ) :
    p.realModular μ f ≤ p.realModular μ g +
      ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) * σ := by
  let k : p.Space μ := |f| ⊓ |g|
  have hk0 : 0 ≤ k := by
    dsimp [k]
    exact le_inf (abs_nonneg f) (abs_nonneg g)
  have hkNorm : ‖k‖ ≤ (n : ℕ) := by
    have hcontract := norm_inf_sub_inf_le_norm |f| 0 |g|
    have : ‖k‖ ≤ ‖f‖ := by
      simpa [k, norm_abs_eq_norm] using hcontract
    exact this.trans hf
  have hkMod : p.realModular μ k ≤ p.realModular μ g := by
    apply p.realModular_mono_abs μ
    rw [abs_of_nonneg hk0]
    change |f| ⊓ |g| ≤ |g|
    exact inf_le_right
  have hdifference : |f| - k = (|f| - |g|) ⊔ 0 := by
    dsimp [k]
    rw [sub_inf, sub_self, sup_comm]
  have hlipschitz := p.abs_realModular_sub_le μ parameters hparameters n
    |f| k (by simpa [norm_abs_eq_norm] using hf) hkNorm
  have hcoefficient :
      0 ≤ (ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ) := by
    positivity
  have hforward :
      p.realModular μ |f| - p.realModular μ k ≤
        ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
          ‖(|f| - |g|) ⊔ 0‖ := by
    calc
      p.realModular μ |f| - p.realModular μ k ≤
          |p.realModular μ |f| - p.realModular μ k| := le_abs_self _
      _ ≤ ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
          ‖|f| - k‖ := hlipschitz
      _ = _ := by rw [hdifference]
  calc
    p.realModular μ f = p.realModular μ |f| := (p.realModular_abs μ f).symm
    _ ≤ p.realModular μ k +
        ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
          ‖(|f| - |g|) ⊔ 0‖ := by linarith
    _ ≤ p.realModular μ k +
        ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) * σ := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hguard.le hcoefficient)
    _ ≤ p.realModular μ g +
        ((ContinuousLogic.modularBound parameters (n + n) : ℝ) / (n : ℕ)) * σ :=
      add_le_add hkMod le_rfl

end

end Nakano.Analysis.Exponent

namespace Nakano.ContinuousLogic

noncomputable section

open _root_.ContinuousLogic

namespace NakanoTheory

theorem monotonicityCoefficient_mul_standardGuardRadius_le
    (parameters : LanguageParameters) (n : BallRadius)
    (rho : PositiveRational) :
    ((modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
        ((standardMonotonicityGuardRadius parameters n rho).value : ℝ) ≤
      (rho.value : ℝ) := by
  rw [standardMonotonicityGuardRadius_realValue]
  have hB : 0 < (modularBound parameters (n + n) : ℝ) := by
    exact_mod_cast modularBound_pos parameters (n + n)
  have hn : (1 : ℝ) ≤ (n : ℕ) := by
    exact_mod_cast n.one_le
  calc
    ((modularBound parameters (n + n) : ℝ) / (n : ℕ)) *
          ((rho.value : ℝ) / modularBound parameters (n + n)) =
        (rho.value : ℝ) / (n : ℕ) := by field_simp
    _ ≤ (rho.value : ℝ) := div_le_self rho.realValue_pos.le hn

variable {Ω : Type*} [MeasurableSpace Ω]

theorem standard_models_monotonicityTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models
      (monotonicityTheory parameters
        (standardMonotonicityGuardSchedule parameters))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atTolerance n rho =>
      rw [MonotonicityAxiom.condition_satisfiedBy_iff]
      intro assignment hguard
      rw [standard_rawNormValue, standard_monotonicityGuardTerm_val] at hguard
      rw [standard_rawModularValue, standard_rawModularValue]
      apply (p.realModular_le_add_of_posPart_norm_lt μ parameters hparameters n
        (assignment 0).1 (assignment 1).1 (assignment 0).2 hguard).trans
      exact add_le_add le_rfl
        (monotonicityCoefficient_mul_standardGuardRadius_le parameters n rho)

/-- The canonical many-ball structure models the unguarded core together
with `(OL2)` for the explicit standard schedule. -/
theorem standard_models_sigmaNakanoScheduledMonotonicityCore
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    Theory.Models
      (sigmaNakanoScheduledMonotonicityCore parameters interval
        (standardMonotonicityGuardSchedule parameters))
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledMonotonicityCore_iff]
  exact ⟨standard_models_sigmaNakanoNonanalyticCore parameters interval p μ
      hparameters hinterval,
    standard_models_monotonicityTheory parameters p μ hparameters⟩

end NakanoTheory

end

end Nakano.ContinuousLogic
