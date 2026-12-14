import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Variable-exponent powers and the extended Nakano modular

This module begins the analytic side of AX-02 independently of continuous-
logic syntax.  The modular is extended-valued, so the scaling and `Delta_2`
theorems apply before restricting to the finite-modular Nakano space.
-/

open scoped ENNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*}

def variablePower (p u : Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal |u ω| ^ p ω

theorem variablePower_mono (p u v : Ω → ℝ) (ω : Ω)
    (hp : 0 ≤ p ω) (huv : |u ω| ≤ |v ω|) :
    variablePower p u ω ≤ variablePower p v ω := by
  unfold variablePower
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal huv) hp

@[simp]
theorem variablePower_abs (p u : Ω → ℝ) (ω : Ω) :
    variablePower p (|u|) ω = variablePower p u ω := by
  simp [variablePower]

@[simp]
theorem variablePower_neg (p u : Ω → ℝ) (ω : Ω) :
    variablePower p (-u) ω = variablePower p u ω := by
  simp [variablePower]

theorem variablePower_zero (p : Ω → ℝ) (ω : Ω) (hp : 0 < p ω) :
    variablePower p 0 ω = 0 := by
  simp [variablePower, ENNReal.zero_rpow_of_pos hp]

theorem variablePower_smul (p u : Ω → ℝ) (ω : Ω) {c : ℝ}
    (hc : 0 ≤ c) (hp : 0 ≤ p ω) :
    variablePower p (c • u) ω =
      ENNReal.ofReal c ^ p ω * variablePower p u ω := by
  unfold variablePower
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hp]

theorem variablePower_smul_lower_of_one_le
    (p u : Ω → ℝ) (ω : Ω) {r c : ℝ}
    (hc : 1 ≤ c) (hrp : r ≤ p ω) (hr : 0 ≤ r) :
    ENNReal.ofReal c ^ r * variablePower p u ω ≤
      variablePower p (c • u) ω := by
  rw [variablePower_smul p u ω (by linarith) (hr.trans hrp)]
  exact mul_le_mul_left
    (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hc) hrp) _

theorem variablePower_smul_upper_of_one_le
    (p u : Ω → ℝ) (ω : Ω) {s c : ℝ}
    (hc : 1 ≤ c) (hps : p ω ≤ s) (hp : 0 ≤ p ω) :
    variablePower p (c • u) ω ≤
      ENNReal.ofReal c ^ s * variablePower p u ω := by
  rw [variablePower_smul p u ω (by linarith) hp]
  exact mul_le_mul_left
    (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hc) hps) _

theorem variablePower_smul_lower_of_le_one
    (p u : Ω → ℝ) (ω : Ω) {s c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hps : p ω ≤ s) (hp : 0 ≤ p ω) :
    ENNReal.ofReal c ^ s * variablePower p u ω ≤
      variablePower p (c • u) ω := by
  rw [variablePower_smul p u ω hc0.le hp]
  exact mul_le_mul_left
    (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.2 hc1) hps) _

theorem variablePower_smul_upper_of_le_one
    (p u : Ω → ℝ) (ω : Ω) {r c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hrp : r ≤ p ω) (hr : 0 ≤ r) :
    variablePower p (c • u) ω ≤
      ENNReal.ofReal c ^ r * variablePower p u ω := by
  rw [variablePower_smul p u ω hc0.le (hr.trans hrp)]
  exact mul_le_mul_left
    (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.2 hc1) hrp) _

variable [MeasurableSpace Ω]

def modular (μ : Measure Ω) (p u : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, variablePower p u ω ∂μ

theorem modular_nonneg (μ : Measure Ω) (p u : Ω → ℝ) :
    0 ≤ modular μ p u :=
  bot_le

theorem modular_mono {μ : Measure Ω} (p u v : Ω → ℝ)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ p ω) (huv : ∀ᵐ ω ∂μ, |u ω| ≤ |v ω|) :
    modular μ p u ≤ modular μ p v := by
  exact lintegral_mono_ae ((hp.and huv).mono fun ω hω ↦
    variablePower_mono p u v ω hω.1 hω.2)

@[simp]
theorem modular_abs (μ : Measure Ω) (p u : Ω → ℝ) :
    modular μ p |u| = modular μ p u := by
  apply lintegral_congr
  exact variablePower_abs p u

@[simp]
theorem modular_neg (μ : Measure Ω) (p u : Ω → ℝ) :
    modular μ p (-u) = modular μ p u := by
  apply lintegral_congr
  exact variablePower_neg p u

theorem modular_zero {μ : Measure Ω} (p : Ω → ℝ)
    (hp : ∀ᵐ ω ∂μ, 0 < p ω) :
    modular μ p 0 = 0 := by
  rw [modular]
  calc
    (∫⁻ ω, variablePower p 0 ω ∂μ) = ∫⁻ _ω, (0 : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae (hp.mono fun ω hω ↦ variablePower_zero p ω hω)
    _ = 0 := by simp

theorem modular_congr_ae {μ : Measure Ω} {p q u v : Ω → ℝ}
    (hpq : p =ᵐ[μ] q) (huv : u =ᵐ[μ] v) :
    modular μ p u = modular μ q v := by
  apply lintegral_congr_ae
  filter_upwards [hpq, huv] with ω hpω huω
  simp [variablePower, hpω, huω]

theorem modular_smul_lower_of_one_le
    (μ : Measure Ω) (p u : Ω → ℝ) {r c : ℝ}
    (hc : 1 ≤ c) (hr : 0 ≤ r) (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) :
    ENNReal.ofReal c ^ r * modular μ p u ≤ modular μ p (c • u) := by
  rw [modular, modular, ← lintegral_const_mul'
    (ENNReal.ofReal c ^ r) (fun ω ↦ variablePower p u ω)]
  · exact lintegral_mono_ae (hrp.mono fun ω hω ↦
      variablePower_smul_lower_of_one_le p u ω hc hω hr)
  · exact ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top

theorem modular_smul_upper_of_one_le
    (μ : Measure Ω) (p u : Ω → ℝ) {r s c : ℝ}
    (hc : 1 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    modular μ p (c • u) ≤ ENNReal.ofReal c ^ s * modular μ p u := by
  rw [modular, modular, ← lintegral_const_mul'
    (ENNReal.ofReal c ^ s) (fun ω ↦ variablePower p u ω)]
  · exact lintegral_mono_ae ((hrp.and hps).mono fun ω hω ↦
      variablePower_smul_upper_of_one_le p u ω hc hω.2 (hr.trans hω.1))
  · exact ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top

theorem modular_smul_lower_of_le_one
    (μ : Measure Ω) (p u : Ω → ℝ) {r s c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    ENNReal.ofReal c ^ s * modular μ p u ≤ modular μ p (c • u) := by
  rw [modular, modular, ← lintegral_const_mul'
    (ENNReal.ofReal c ^ s) (fun ω ↦ variablePower p u ω)]
  · exact lintegral_mono_ae ((hrp.and hps).mono fun ω hω ↦
      variablePower_smul_lower_of_le_one p u ω hc0 hc1 hω.2 (hr.trans hω.1))
  · exact ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top

theorem modular_smul_upper_of_le_one
    (μ : Measure Ω) (p u : Ω → ℝ) {r c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hr : 0 ≤ r)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) :
    modular μ p (c • u) ≤ ENNReal.ofReal c ^ r * modular μ p u := by
  rw [modular, modular, ← lintegral_const_mul'
    (ENNReal.ofReal c ^ r) (fun ω ↦ variablePower p u ω)]
  · exact lintegral_mono_ae (hrp.mono fun ω hω ↦
      variablePower_smul_upper_of_le_one p u ω hc0 hc1 hω hr)
  · exact ENNReal.rpow_ne_top_of_nonneg hr ENNReal.ofReal_ne_top

/-- The two manuscript scaling inequalities for a scale at least one. -/
theorem modular_scaling_of_one_le
    (μ : Measure Ω) (p u : Ω → ℝ) {r s c : ℝ}
    (hc : 1 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    ENNReal.ofReal c ^ r * modular μ p u ≤ modular μ p (c • u) ∧
      modular μ p (c • u) ≤ ENNReal.ofReal c ^ s * modular μ p u :=
  ⟨modular_smul_lower_of_one_le μ p u hc hr hrp,
    modular_smul_upper_of_one_le μ p u hc hr hs hrp hps⟩

/-- The two manuscript scaling inequalities for a scale in `(0,1]`. -/
theorem modular_scaling_of_le_one
    (μ : Measure Ω) (p u : Ω → ℝ) {r s c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrp : ∀ᵐ ω ∂μ, r ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    ENNReal.ofReal c ^ s * modular μ p u ≤ modular μ p (c • u) ∧
      modular μ p (c • u) ≤ ENNReal.ofReal c ^ r * modular μ p u :=
  ⟨modular_smul_lower_of_le_one μ p u hc0 hc1 hr hs hrp hps,
    modular_smul_upper_of_le_one μ p u hc0 hc1 hr hrp⟩

/-- The upper half of modular scaling at scale two. -/
theorem modular_two_smul_le
    (μ : Measure Ω) (p u : Ω → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    modular μ p ((2 : ℝ) • u) ≤
      (2 : ℝ≥0∞) ^ s * modular μ p u := by
  simpa using modular_smul_upper_of_one_le μ p u
    (r := 0) (s := s) (c := 2) (by norm_num) (by norm_num) hs hp hps

/-- Any constant above `2^s` is a valid `Delta_2` constant. -/
theorem modular_deltaTwo
    (μ : Measure Ω) (p u : Ω → ℝ) {s : ℝ} {k₀ : ℝ≥0∞}
    (hs : 0 ≤ s) (hk₀ : (2 : ℝ≥0∞) ^ s ≤ k₀)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    modular μ p ((2 : ℝ) • u) ≤ k₀ * modular μ p u :=
  (modular_two_smul_le μ p u hs hp hps).trans (mul_le_mul_left hk₀ _)

/-- Iterating a `Delta_2` bound controls every power-of-two dilation. -/
theorem modular_two_pow_smul_le
    (μ : Measure Ω) (p u : Ω → ℝ) {s : ℝ} {k₀ : ℝ≥0∞}
    (hs : 0 ≤ s) (hk₀ : (2 : ℝ≥0∞) ^ s ≤ k₀)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ p ω) (hps : ∀ᵐ ω ∂μ, p ω ≤ s) :
    ∀ j : ℕ, modular μ p (((2 : ℝ) ^ j) • u) ≤
      k₀ ^ j * modular μ p u
  | 0 => by simp
  | j + 1 => by
      calc
        modular μ p (((2 : ℝ) ^ (j + 1)) • u) =
            modular μ p ((2 : ℝ) • (((2 : ℝ) ^ j) • u)) := by
          apply congrArg (modular μ p)
          funext ω
          simp [pow_succ, mul_comm, Pi.smul_apply, smul_eq_mul]
          ring
        _ ≤ k₀ * modular μ p (((2 : ℝ) ^ j) • u) :=
          modular_deltaTwo μ p (((2 : ℝ) ^ j) • u) hs hk₀ hp hps
        _ ≤ k₀ * (k₀ ^ j * modular μ p u) :=
          mul_le_mul_right (modular_two_pow_smul_le μ p u hs hk₀ hp hps j) k₀
        _ = k₀ ^ (j + 1) * modular μ p u := by
          rw [pow_succ]
          ac_rfl

end

end Nakano.Analysis
