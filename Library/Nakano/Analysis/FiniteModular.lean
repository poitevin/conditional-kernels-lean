import Nakano.Analysis.VariablePower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# Finite-modular variable-exponent spaces

This file packages a bounded measurable exponent, the finite part of its
variable-power modular on measurable a.e.-classes, and the first reusable
Luxemburg-gauge facts.  No quotient representative is chosen for functions:
they live in `AEEqFun`, while the exponent carries a measurable pointwise
representative and explicit global bounds.
-/

open scoped ENNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem variablePower_measurable {p u : Ω → ℝ}
    (hp : Measurable p) (hu : Measurable u) (hp1 : ∀ ω, 1 ≤ p ω) :
    Measurable (variablePower p u) := by
  have hcontinuous : Continuous (fun z : ℝ × ℝ ↦ |z.1| ^ max 1 z.2) := by
    apply Continuous.rpow continuous_fst.abs (continuous_const.max continuous_snd)
    intro z
    right
    exact zero_lt_one.trans_le (le_max_left _ _)
  have hreal : Measurable (fun ω ↦ |u ω| ^ p ω) := by
    convert hcontinuous.measurable.comp (hu.prodMk hp) using 1
    funext ω
    simp only [Function.comp_apply]
    rw [max_eq_right (hp1 ω)]
  have hofReal : Measurable (fun ω ↦ ENNReal.ofReal (|u ω| ^ p ω)) :=
    ENNReal.measurable_ofReal.comp hreal
  convert hofReal using 1
  funext ω
  rw [variablePower, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans (hp1 ω))]

omit [MeasurableSpace Ω] in
theorem variablePower_add_le (p u v : Ω → ℝ) (ω : Ω) {s : ℝ}
    (hp : 0 ≤ p ω) (hps : p ω ≤ s) :
    variablePower p (u + v) ω ≤
      (2 : ℝ≥0∞) ^ s * (variablePower p u ω + variablePower p v ω) := by
  unfold variablePower
  calc
    ENNReal.ofReal |(u + v) ω| ^ p ω ≤
        (ENNReal.ofReal |u ω| + ENNReal.ofReal |v ω|) ^ p ω := by
      apply ENNReal.rpow_le_rpow _ hp
      calc
        ENNReal.ofReal |(u + v) ω| ≤ ENNReal.ofReal (|u ω| + |v ω|) :=
          ENNReal.ofReal_le_ofReal (by simpa using abs_add_le (u ω) (v ω))
        _ = ENNReal.ofReal |u ω| + ENNReal.ofReal |v ω| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ (2 : ℝ≥0∞) ^ p ω *
        (ENNReal.ofReal |u ω| ^ p ω + ENNReal.ofReal |v ω| ^ p ω) :=
      ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ s *
        (ENNReal.ofReal |u ω| ^ p ω + ENNReal.ofReal |v ω| ^ p ω) := by
      exact mul_le_mul_left
        (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hps) _

/-- A measurable variable exponent with explicit finite pointwise bounds. -/
structure Exponent (Ω : Type*) [MeasurableSpace Ω] where
  lower : ℝ
  upper : ℝ
  one_le_lower : 1 ≤ lower
  lower_le_upper : lower ≤ upper
  toFun : Ω → ℝ
  measurable_toFun : Measurable toFun
  lower_le : ∀ ω, lower ≤ toFun ω
  le_upper : ∀ ω, toFun ω ≤ upper

namespace Exponent

instance : CoeFun (Exponent Ω) (fun _ ↦ Ω → ℝ) := ⟨toFun⟩

theorem one_le (p : Exponent Ω) (ω : Ω) : 1 ≤ p ω :=
  p.one_le_lower.trans (p.lower_le ω)

theorem nonneg (p : Exponent Ω) (ω : Ω) : 0 ≤ p ω :=
  zero_le_one.trans (p.one_le ω)

def modular (p : Exponent Ω) (μ : Measure Ω) (f : Ω →ₘ[μ] ℝ) : ℝ≥0∞ :=
  Nakano.Analysis.modular μ p f

theorem modular_mk (p : Exponent Ω) (μ : Measure Ω)
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) :
    p.modular μ (AEEqFun.mk f hf) = Nakano.Analysis.modular μ p f := by
  apply Nakano.Analysis.modular_congr_ae
  · exact ae_eq_refl _
  · exact AEEqFun.coeFn_mk f hf

theorem modular_zero (p : Exponent Ω) (μ : Measure Ω) :
    p.modular μ 0 = 0 := by
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) AEEqFun.coeFn_zero]
  exact Nakano.Analysis.modular_zero p
    (ae_of_all μ fun ω ↦ zero_lt_one.trans_le (p.one_le ω))

theorem modular_neg (p : Exponent Ω) (μ : Measure Ω) (f : Ω →ₘ[μ] ℝ) :
    p.modular μ (-f) = p.modular μ f := by
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) (AEEqFun.coeFn_neg f)]
  exact Nakano.Analysis.modular_neg μ p f

theorem modular_abs (p : Exponent Ω) (μ : Measure Ω) (f : Ω →ₘ[μ] ℝ) :
    p.modular μ |f| = p.modular μ f := by
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) (AEEqFun.coeFn_abs f)]
  exact Nakano.Analysis.modular_abs μ p f

theorem modular_smul_upper_of_one_le (p : Exponent Ω) (μ : Measure Ω)
    (f : Ω →ₘ[μ] ℝ) {c : ℝ} (hc : 1 ≤ c) :
    p.modular μ (c • f) ≤ ENNReal.ofReal c ^ p.upper * p.modular μ f := by
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) (AEEqFun.coeFn_smul c f)]
  exact Nakano.Analysis.modular_smul_upper_of_one_le μ p f hc
    (zero_le_one.trans p.one_le_lower)
    (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper))
    (ae_of_all μ p.lower_le) (ae_of_all μ p.le_upper)

theorem modular_smul_upper_of_le_one (p : Exponent Ω) (μ : Measure Ω)
    (f : Ω →ₘ[μ] ℝ) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    p.modular μ (c • f) ≤ ENNReal.ofReal c ^ p.lower * p.modular μ f := by
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) (AEEqFun.coeFn_smul c f)]
  exact Nakano.Analysis.modular_smul_upper_of_le_one μ p f hc0 hc1
    (zero_le_one.trans p.one_le_lower) (ae_of_all μ p.lower_le)

theorem modular_add_le (p : Exponent Ω) (μ : Measure Ω)
    (f g : Ω →ₘ[μ] ℝ) :
    p.modular μ (f + g) ≤
      (2 : ℝ≥0∞) ^ p.upper * (p.modular μ f + p.modular μ g) := by
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) (AEEqFun.coeFn_add f g)]
  unfold Nakano.Analysis.modular
  calc
    (∫⁻ ω, variablePower p (f + g) ω ∂μ) ≤
        ∫⁻ ω, (2 : ℝ≥0∞) ^ p.upper *
          (variablePower p f ω + variablePower p g ω) ∂μ := by
      apply lintegral_mono
      intro ω
      exact variablePower_add_le p f g ω (p.nonneg ω) (p.le_upper ω)
    _ = (2 : ℝ≥0∞) ^ p.upper *
        ∫⁻ ω, variablePower p f ω + variablePower p g ω ∂μ := by
      rw [lintegral_const_mul']
      exact ENNReal.rpow_ne_top_of_nonneg
        (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)) (by simp)
    _ = (2 : ℝ≥0∞) ^ p.upper *
        ((∫⁻ ω, variablePower p f ω ∂μ) +
          ∫⁻ ω, variablePower p g ω ∂μ) := by
      rw [lintegral_add_left']
      exact (variablePower_measurable (p := p) (u := f)
        p.measurable_toFun f.measurable p.one_le).aemeasurable

def MemFinite (p : Exponent Ω) (μ : Measure Ω) (f : Ω →ₘ[μ] ℝ) : Prop :=
  p.modular μ f < ∞

theorem memFinite_zero (p : Exponent Ω) (μ : Measure Ω) :
    p.MemFinite μ 0 := by
  simp [MemFinite, p.modular_zero μ]

theorem memFinite_neg {p : Exponent Ω} {μ : Measure Ω} {f : Ω →ₘ[μ] ℝ}
    (hf : p.MemFinite μ f) : p.MemFinite μ (-f) := by
  simpa [MemFinite, p.modular_neg μ f] using hf

theorem memFinite_add {p : Exponent Ω} {μ : Measure Ω} {f g : Ω →ₘ[μ] ℝ}
    (hf : p.MemFinite μ f) (hg : p.MemFinite μ g) :
    p.MemFinite μ (f + g) := by
  exact lt_of_le_of_lt (p.modular_add_le μ f g)
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg
        (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)) (by simp))
      (ENNReal.add_lt_top.2 ⟨hf, hg⟩))

theorem memFinite_smul_of_nonneg {p : Exponent Ω} {μ : Measure Ω}
    {f : Ω →ₘ[μ] ℝ} (hf : p.MemFinite μ f) {c : ℝ} (hc : 0 ≤ c) :
    p.MemFinite μ (c • f) := by
  by_cases hc0 : c = 0
  · simp [hc0, p.memFinite_zero μ]
  by_cases hc1 : 1 ≤ c
  · exact lt_of_le_of_lt (p.modular_smul_upper_of_one_le μ f hc1)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
        (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)) (by simp)) hf)
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hcle : c ≤ 1 := le_of_not_ge hc1
    exact lt_of_le_of_lt (p.modular_smul_upper_of_le_one μ f hcpos hcle)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
        (zero_le_one.trans p.one_le_lower) (by simp)) hf)

theorem memFinite_smul {p : Exponent Ω} {μ : Measure Ω} {f : Ω →ₘ[μ] ℝ}
    (hf : p.MemFinite μ f) (c : ℝ) : p.MemFinite μ (c • f) := by
  by_cases hc : 0 ≤ c
  · exact memFinite_smul_of_nonneg hf hc
  · have hcneg : c < 0 := lt_of_not_ge hc
    rw [show c • f = -((-c) • f) by simp]
    exact memFinite_neg (memFinite_smul_of_nonneg hf (neg_nonneg.2 hcneg.le))

def finiteModularSubmodule (p : Exponent Ω) (μ : Measure Ω) :
    Submodule ℝ (Ω →ₘ[μ] ℝ) where
  carrier := {f | p.MemFinite μ f}
  zero_mem' := p.memFinite_zero μ
  add_mem' := memFinite_add
  smul_mem' := fun c _ hf ↦ memFinite_smul hf c

/-- The measurable a.e.-classes with finite variable-exponent modular. -/
abbrev Space (p : Exponent Ω) (μ : Measure Ω) :=
  p.finiteModularSubmodule μ

@[simp]
theorem Space.modular_zero (p : Exponent Ω) (μ : Measure Ω) :
    p.modular μ (0 : p.Space μ) = 0 :=
  p.modular_zero μ

theorem Space.modular_lt_top (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) : p.modular μ f < ∞ :=
  f.property

/-- Positive scales for which the modular of the rescaled function is at most one. -/
def admissibleScales (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) : Set ℝ :=
  {c | 0 < c ∧ p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) ≤ 1}

/-- The Luxemburg gauge, defined as the infimum of admissible positive scales. -/
def luxemburgGauge (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) : ℝ :=
  sInf (p.admissibleScales μ f)

theorem admissibleScales_bddBelow (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) : BddBelow (p.admissibleScales μ f) := by
  refine ⟨0, ?_⟩
  intro c hc
  exact hc.1.le

theorem admissibleScales_nonempty (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) : (p.admissibleScales μ f).Nonempty := by
  let M := p.modular μ (f : Ω →ₘ[μ] ℝ)
  let c := max 1 M.toReal + 1
  have hMtop : M ≠ ∞ := ne_of_lt f.property
  have hc : 1 < c := lt_of_le_of_lt (le_max_left 1 M.toReal) (lt_add_one _)
  have hMltc : M.toReal < c :=
    lt_of_le_of_lt (le_max_right 1 M.toReal) (lt_add_one _)
  have hcinvpos : 0 < c⁻¹ := inv_pos.mpr (zero_lt_one.trans hc)
  have hcinvle : c⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans hc)).2 hc.le
  refine ⟨c, hc.trans' zero_lt_one, ?_⟩
  calc
    p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) ≤
        ENNReal.ofReal c⁻¹ ^ p.lower * M :=
      p.modular_smul_upper_of_le_one μ f hcinvpos hcinvle
    _ ≤ ENNReal.ofReal c⁻¹ * M := by
      apply mul_le_mul_left
      simpa only [ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow_of_exponent_ge
          (x := ENNReal.ofReal c⁻¹) (y := p.lower) (z := 1)
          (by simpa using hcinvle) p.one_le_lower
    _ ≤ 1 := by
      apply le_of_lt
      rw [← ENNReal.ofReal_toReal hMtop, ← ENNReal.ofReal_mul hcinvpos.le,
        ENNReal.ofReal_lt_one]
      exact (inv_mul_lt_one₀ (zero_lt_one.trans hc)).2 hMltc

theorem luxemburgGauge_nonneg (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) :
    0 ≤ p.luxemburgGauge μ f := by
  apply Real.sInf_nonneg
  intro c hc
  exact hc.1.le

theorem luxemburgGauge_le_one_of_modular_le_one (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) (hf : p.modular μ f ≤ 1) :
    p.luxemburgGauge μ f ≤ 1 := by
  apply csInf_le (p.admissibleScales_bddBelow μ f)
  simpa [admissibleScales] using hf

theorem modular_le_one_of_luxemburgGauge_lt_one (p : Exponent Ω)
    (μ : Measure Ω) (f : p.Space μ) (hf : p.luxemburgGauge μ f < 1) :
    p.modular μ f ≤ 1 := by
  rcases exists_lt_of_csInf_lt (p.admissibleScales_nonempty μ f) hf with
    ⟨c, hc, hc1⟩
  change 0 < c ∧ p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) ≤ 1 at hc
  have hscale := p.modular_smul_upper_of_le_one μ
    (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) hc.1 hc1.le
  have hpow : ENNReal.ofReal c ^ p.lower ≤ 1 := by
    calc
      ENNReal.ofReal c ^ p.lower ≤ ENNReal.ofReal c ^ (0 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_ge (by simpa using hc1.le)
          (zero_le_one.trans p.one_le_lower)
      _ = 1 := ENNReal.rpow_zero
  calc
    p.modular μ f = p.modular μ (c • (c⁻¹ • (f : Ω →ₘ[μ] ℝ))) := by
      rw [← mul_smul]
      simp [hc.1.ne']
    _ ≤ ENNReal.ofReal c ^ p.lower *
        p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) := hscale
    _ ≤ 1 * 1 := mul_le_mul hpow hc.2 (by simp) (by simp)
    _ = 1 := one_mul 1

theorem modular_le_one_of_luxemburgGauge_le_one (p : Exponent Ω)
    (μ : Measure Ω) (f : p.Space μ) (hf : p.luxemburgGauge μ f ≤ 1) :
    p.modular μ f ≤ 1 := by
  by_contra hM
  have hMone : 1 < p.modular μ f := lt_of_not_ge hM
  have hMtop : p.modular μ f ≠ ∞ := ne_of_lt f.property
  have hupper : 0 < p.upper :=
    zero_lt_one.trans_le (p.one_le_lower.trans p.lower_le_upper)
  have hMreal : 1 < (p.modular μ f).toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by simp) hMtop).2 hMone
  let d : ℝ := (p.modular μ f).toReal ^ p.upper⁻¹
  have hd : 1 < d := by
    rw [show (1 : ℝ) = 1 ^ p.upper⁻¹ by simp]
    exact Real.rpow_lt_rpow (by norm_num) hMreal (inv_pos.mpr hupper)
  have hd_lower : ∀ c ∈ p.admissibleScales μ f, d ≤ c := by
    intro c hc
    change 0 < c ∧ p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) ≤ 1 at hc
    have hc1 : 1 < c := by
      by_contra hnot
      have hcle : c ≤ 1 := le_of_not_gt hnot
      have hscale := p.modular_smul_upper_of_le_one μ
        (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) hc.1 hcle
      have hpow : ENNReal.ofReal c ^ p.lower ≤ 1 := by
        calc
          ENNReal.ofReal c ^ p.lower ≤ ENNReal.ofReal c ^ (0 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_ge (by simpa using hcle)
              (zero_le_one.trans p.one_le_lower)
          _ = 1 := ENNReal.rpow_zero
      have hMle : p.modular μ f ≤ 1 := by
        calc
          p.modular μ f =
              p.modular μ (c • (c⁻¹ • (f : Ω →ₘ[μ] ℝ))) := by
            rw [← mul_smul]
            simp [hc.1.ne']
          _ ≤ ENNReal.ofReal c ^ p.lower *
              p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) := hscale
          _ ≤ 1 * 1 := mul_le_mul hpow hc.2 (by simp) (by simp)
          _ = 1 := one_mul 1
      exact (not_le_of_gt hMone) hMle
    have hscale := p.modular_smul_upper_of_one_le μ
      (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) hc1.le
    have hMle : p.modular μ f ≤ ENNReal.ofReal c ^ p.upper := by
      calc
        p.modular μ f =
            p.modular μ (c • (c⁻¹ • (f : Ω →ₘ[μ] ℝ))) := by
          rw [← mul_smul]
          simp [hc.1.ne']
        _ ≤ ENNReal.ofReal c ^ p.upper *
            p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) := hscale
        _ ≤ ENNReal.ofReal c ^ p.upper * 1 :=
          mul_le_mul_right hc.2 _
        _ = ENNReal.ofReal c ^ p.upper := mul_one _
    have hrpowtop : ENNReal.ofReal c ^ p.upper ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hupper.le (by simp)
    have hMreal_le : (p.modular μ f).toReal ≤ c ^ p.upper := by
      have htoReal := (ENNReal.toReal_le_toReal hMtop hrpowtop).2 hMle
      rw [← ENNReal.toReal_rpow] at htoReal
      simpa [ENNReal.toReal_ofReal (zero_le_one.trans hc1.le)] using htoReal
    exact (Real.rpow_inv_le_iff_of_pos ENNReal.toReal_nonneg
      (zero_le_one.trans hc1.le) hupper).2 hMreal_le
  have hd_gauge : d ≤ p.luxemburgGauge μ f :=
    le_csInf (p.admissibleScales_nonempty μ f) hd_lower
  exact (not_le_of_gt hd) (hd_gauge.trans hf)

theorem luxemburgGauge_le_one_iff_modular_le_one (p : Exponent Ω)
    (μ : Measure Ω) (f : p.Space μ) :
    p.luxemburgGauge μ f ≤ 1 ↔ p.modular μ f ≤ 1 :=
  ⟨p.modular_le_one_of_luxemburgGauge_le_one μ f,
    p.luxemburgGauge_le_one_of_modular_le_one μ f⟩

end Exponent

end

end Nakano.Analysis
