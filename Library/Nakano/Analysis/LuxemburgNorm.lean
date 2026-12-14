import Nakano.Analysis.FiniteModular
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The Luxemburg norm on a bounded variable-exponent space

This file identifies the explicit Luxemburg infimum with Mathlib's Minkowski
gauge of the modular unit ball.  Convexity, balance, and absorbency of that
ball produce a seminorm; a direct modular argument proves separation and
therefore installs the canonical normed real vector-space structure.
-/

open scoped ENNReal Pointwise
open MeasureTheory Set

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Exponent

omit [MeasurableSpace Ω] in
theorem variablePower_convex (p u v : Ω → ℝ) (ω : Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : 1 ≤ p ω) :
    variablePower p (a • u + b • v) ω ≤
      ENNReal.ofReal a * variablePower p u ω +
        ENNReal.ofReal b * variablePower p v ω := by
  have habs : |a * u ω + b * v ω| ≤ a * |u ω| + b * |v ω| := by
    calc
      |a * u ω + b * v ω| ≤ |a * u ω| + |b * v ω| := abs_add_le _ _
      _ = a * |u ω| + b * |v ω| := by rw [abs_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg hb]
  have hreal : |a * u ω + b * v ω| ^ p ω ≤
      a * |u ω| ^ p ω + b * |v ω| ^ p ω := by
    calc
      |a * u ω + b * v ω| ^ p ω ≤
          (a * |u ω| + b * |v ω|) ^ p ω :=
        Real.rpow_le_rpow (abs_nonneg _) habs (zero_le_one.trans hp)
      _ ≤ a * |u ω| ^ p ω + b * |v ω| ^ p ω :=
        (convexOn_rpow hp).2 (by simp) (by simp) ha hb hab
  unfold variablePower
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ENNReal.ofReal |a * u ω + b * v ω| ^ p ω =
        ENNReal.ofReal (|a * u ω + b * v ω| ^ p ω) :=
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans hp)
    _ ≤ ENNReal.ofReal (a * |u ω| ^ p ω + b * |v ω| ^ p ω) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal a * ENNReal.ofReal |u ω| ^ p ω +
        ENNReal.ofReal b * ENNReal.ofReal |v ω| ^ p ω := by
      rw [ENNReal.ofReal_add (mul_nonneg ha (Real.rpow_nonneg _ _))
        (mul_nonneg hb (Real.rpow_nonneg _ _)), ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul hb, ← ENNReal.ofReal_rpow_of_nonneg
        (abs_nonneg _) (zero_le_one.trans hp),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans hp)]
      all_goals positivity

theorem modular_convex (p : Exponent Ω) (μ : Measure Ω)
    (f g : Ω →ₘ[μ] ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    p.modular μ (a • f + b • g) ≤
      ENNReal.ofReal a * p.modular μ f + ENNReal.ofReal b * p.modular μ g := by
  have hcoe : ((a • f + b • g : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ]
      a • (f : Ω → ℝ) + b • (g : Ω → ℝ) := by
    filter_upwards [AEEqFun.coeFn_add (a • f) (b • g),
      AEEqFun.coeFn_smul a f, AEEqFun.coeFn_smul b g] with ω hadd hfa hgb
    simpa only [Pi.add_apply, Pi.smul_apply] using hadd.trans (congrArg₂ (· + ·) hfa hgb)
  unfold modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) hcoe]
  unfold Nakano.Analysis.modular
  calc
    (∫⁻ ω, variablePower p (a • (f : Ω → ℝ) + b • (g : Ω → ℝ)) ω ∂μ) ≤
        ∫⁻ ω, ENNReal.ofReal a * variablePower p f ω +
          ENNReal.ofReal b * variablePower p g ω ∂μ := by
      apply lintegral_mono
      intro ω
      exact variablePower_convex p f g ω ha hb hab (p.one_le ω)
    _ = (∫⁻ ω, ENNReal.ofReal a * variablePower p f ω ∂μ) +
        ∫⁻ ω, ENNReal.ofReal b * variablePower p g ω ∂μ := by
      rw [lintegral_add_left']
      exact ((measurable_const.mul (variablePower_measurable
        p.measurable_toFun f.measurable p.one_le))).aemeasurable
    _ = ENNReal.ofReal a * (∫⁻ ω, variablePower p f ω ∂μ) +
        ENNReal.ofReal b * (∫⁻ ω, variablePower p g ω ∂μ) := by
      rw [lintegral_const_mul', lintegral_const_mul'] <;> simp

def modularUnitBall (p : Exponent Ω) (μ : Measure Ω) : Set (p.Space μ) :=
  {f | p.modular μ f ≤ 1}

theorem modular_smul_abs (p : Exponent Ω) (μ : Measure Ω)
    (f : Ω →ₘ[μ] ℝ) (a : ℝ) :
    p.modular μ (a • f) = p.modular μ (|a| • f) := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [abs_of_neg ha']
    convert p.modular_neg μ ((-a) • f) using 1
    simp

theorem modular_eq_zero_iff (p : Exponent Ω) (μ : Measure Ω)
    (f : Ω →ₘ[μ] ℝ) : p.modular μ f = 0 ↔ f = 0 := by
  constructor
  · intro hf
    unfold modular Nakano.Analysis.modular at hf
    have hzero : variablePower p f =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff (variablePower_measurable
        p.measurable_toFun f.measurable p.one_le)).1 hf
    have hzeroFun : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) :=
      AEEqFun.coeFn_zero
    apply AEEqFun.ext
    filter_upwards [hzero, hzeroFun] with ω hω h0
    have hbase : ENNReal.ofReal |f ω| = 0 :=
      (ENNReal.rpow_eq_zero_iff_of_pos (zero_lt_one.trans_le (p.one_le ω))).1 hω
    have hfω : f ω = 0 := by
      rw [ENNReal.ofReal_eq_zero] at hbase
      exact abs_eq_zero.mp (le_antisymm hbase (abs_nonneg _))
    exact hfω.trans h0.symm
  · rintro rfl
    exact p.modular_zero μ

theorem modularUnitBall_balanced (p : Exponent Ω) (μ : Measure Ω) :
    Balanced ℝ (p.modularUnitBall μ) := by
  rw [balanced_iff_smul_mem]
  intro a ha f hf
  change p.modular μ (a • (f : Ω →ₘ[μ] ℝ)) ≤ 1
  rw [p.modular_smul_abs μ f a]
  by_cases ha0 : |a| = 0
  · simp [ha0, p.modular_zero μ]
  have habspos : 0 < |a| := lt_of_le_of_ne (abs_nonneg a) (Ne.symm ha0)
  have hscale := p.modular_smul_upper_of_le_one μ f habspos ha
  have hpow : ENNReal.ofReal |a| ^ p.lower ≤ 1 := by
    calc
      ENNReal.ofReal |a| ^ p.lower ≤ ENNReal.ofReal |a| ^ (0 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_ge (by simpa using ha)
          (zero_le_one.trans p.one_le_lower)
      _ = 1 := ENNReal.rpow_zero
  exact hscale.trans <| (mul_le_mul hpow hf (by simp) (by simp)).trans (one_mul 1).le

theorem modularUnitBall_convex (p : Exponent Ω) (μ : Measure Ω) :
    Convex ℝ (p.modularUnitBall μ) := by
  intro f hf g hg a b ha hb hab
  change p.modular μ f ≤ 1 at hf
  change p.modular μ g ≤ 1 at hg
  change p.modular μ (a • (f : Ω →ₘ[μ] ℝ) + b • (g : Ω →ₘ[μ] ℝ)) ≤ 1
  calc
    p.modular μ (a • (f : Ω →ₘ[μ] ℝ) + b • (g : Ω →ₘ[μ] ℝ)) ≤
        ENNReal.ofReal a * p.modular μ f + ENNReal.ofReal b * p.modular μ g :=
      p.modular_convex μ f g ha hb hab
    _ ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by gcongr
    _ = 1 := by simp [← ENNReal.ofReal_add ha hb, hab]

theorem modularUnitBall_absorbent (p : Exponent Ω) (μ : Measure Ω) :
    Absorbent ℝ (p.modularUnitBall μ) := by
  intro f
  rcases p.admissibleScales_nonempty μ f with ⟨c, hc, hmod⟩
  refine Absorbs.of_norm ⟨c, ?_⟩
  intro a ha x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  have haNormPos : 0 < ‖a‖ := hc.trans_le ha
  have ha0 : a ≠ 0 := (norm_pos_iff.mp haNormPos)
  rw [mem_smul_set_iff_inv_smul_mem₀ ha0]
  have hg : (c⁻¹ • f : p.Space μ) ∈ p.modularUnitBall μ := hmod
  have hcoef : ‖c / a‖ ≤ 1 := by
    rw [norm_div, Real.norm_eq_abs, abs_of_pos hc]
    exact (div_le_one haNormPos).2 ha
  have hmem := (p.modularUnitBall_balanced μ).smul_mem hcoef hg
  convert hmem using 1
  simp only [div_eq_mul_inv, smul_smul]
  rw [mul_comm c (a⁻¹), mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]

theorem luxemburgGauge_eq_gauge (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) :
    p.luxemburgGauge μ f = gauge (p.modularUnitBall μ) f := by
  rw [gauge_def']
  rfl

def luxemburgSeminorm (p : Exponent Ω) (μ : Measure Ω) :
    Seminorm ℝ (p.Space μ) :=
  gaugeSeminorm (p.modularUnitBall_balanced μ)
    (p.modularUnitBall_convex μ) (p.modularUnitBall_absorbent μ)

@[simp]
theorem luxemburgSeminorm_apply (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) : p.luxemburgSeminorm μ f = p.luxemburgGauge μ f := by
  rw [luxemburgSeminorm, luxemburgGauge_eq_gauge]
  rfl

theorem luxemburgGauge_eq_zero_iff (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) : p.luxemburgGauge μ f = 0 ↔ f = 0 := by
  constructor
  · intro hgauge
    have hmod : p.modular μ f = 0 := by
      by_contra hMzero
      have hMtop : p.modular μ f ≠ ∞ := ne_of_lt f.property
      have hMrealpos : 0 < (p.modular μ f).toReal :=
        ENNReal.toReal_pos hMzero hMtop
      have hlower : 0 < p.lower := zero_lt_one.trans_le p.one_le_lower
      let d : ℝ := min 1 ((p.modular μ f).toReal ^ p.lower⁻¹)
      have hd : 0 < d := lt_min one_pos (Real.rpow_pos_of_pos hMrealpos _)
      have hd_lower : ∀ c ∈ p.admissibleScales μ f, d ≤ c := by
        intro c hc
        change 0 < c ∧ p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) ≤ 1 at hc
        by_cases hc1 : c ≤ 1
        · have hscale := p.modular_smul_upper_of_le_one μ
            (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) hc.1 hc1
          have hMle : p.modular μ f ≤ ENNReal.ofReal c ^ p.lower := by
            calc
              p.modular μ f =
                  p.modular μ (c • (c⁻¹ • (f : Ω →ₘ[μ] ℝ))) := by
                rw [← mul_smul]
                simp [hc.1.ne']
              _ ≤ ENNReal.ofReal c ^ p.lower *
                  p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) := hscale
              _ ≤ ENNReal.ofReal c ^ p.lower * 1 :=
                mul_le_mul_right hc.2 _
              _ = ENNReal.ofReal c ^ p.lower := mul_one _
          have hrpowtop : ENNReal.ofReal c ^ p.lower ≠ ∞ :=
            ENNReal.rpow_ne_top_of_nonneg hlower.le (by simp)
          have hMreal_le : (p.modular μ f).toReal ≤ c ^ p.lower := by
            have htoReal := (ENNReal.toReal_le_toReal hMtop hrpowtop).2 hMle
            rw [← ENNReal.toReal_rpow] at htoReal
            simpa [ENNReal.toReal_ofReal hc.1.le] using htoReal
          exact (min_le_right _ _).trans
            ((Real.rpow_inv_le_iff_of_pos ENNReal.toReal_nonneg hc.1.le hlower).2
              hMreal_le)
        · exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge hc1))
      have hd_gauge : d ≤ p.luxemburgGauge μ f :=
        le_csInf (p.admissibleScales_nonempty μ f) hd_lower
      rw [hgauge] at hd_gauge
      exact (not_le_of_gt hd) hd_gauge
    apply Subtype.ext
    exact (p.modular_eq_zero_iff μ (f : Ω →ₘ[μ] ℝ)).1 hmod
  · rintro rfl
    rw [← p.luxemburgSeminorm_apply μ]
    exact map_zero (p.luxemburgSeminorm μ)

noncomputable instance Space.instNorm (p : Exponent Ω) (μ : Measure Ω) :
    Norm (p.Space μ) :=
  ⟨p.luxemburgGauge μ⟩

@[simp]
theorem Space.norm_eq_luxemburgGauge (p : Exponent Ω) (μ : Measure Ω)
    (f : p.Space μ) : ‖f‖ = p.luxemburgGauge μ f :=
  rfl

def luxemburgNormedSpaceCore (p : Exponent Ω) (μ : Measure Ω) :
    NormedSpace.Core ℝ (p.Space μ) where
  norm_nonneg := p.luxemburgGauge_nonneg μ
  norm_smul := fun c f ↦ by
    rw [Space.norm_eq_luxemburgGauge p μ, Space.norm_eq_luxemburgGauge p μ,
      ← p.luxemburgSeminorm_apply μ, ← p.luxemburgSeminorm_apply μ]
    exact (p.luxemburgSeminorm μ).smul' c f
  norm_triangle := fun f g ↦ by
    rw [Space.norm_eq_luxemburgGauge p μ, Space.norm_eq_luxemburgGauge p μ,
      Space.norm_eq_luxemburgGauge p μ, ← p.luxemburgSeminorm_apply μ,
      ← p.luxemburgSeminorm_apply μ, ← p.luxemburgSeminorm_apply μ]
    exact map_add_le_add (p.luxemburgSeminorm μ) f g
  norm_eq_zero_iff := p.luxemburgGauge_eq_zero_iff μ

noncomputable instance Space.instNormedAddCommGroup
    (p : Exponent Ω) (μ : Measure Ω) : NormedAddCommGroup (p.Space μ) :=
  NormedAddCommGroup.ofCore (p.luxemburgNormedSpaceCore μ)

noncomputable instance Space.instNormedSpace
    (p : Exponent Ω) (μ : Measure Ω) : NormedSpace ℝ (p.Space μ) :=
  NormedSpace.ofCore (p.luxemburgNormedSpaceCore μ)

end Exponent

end

end Nakano.Analysis
