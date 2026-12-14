import Nakano.Analysis.LuxemburgLattice
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Completeness of the finite-modular Luxemburg space

This file proves Fatou lower semicontinuity for the variable-power modular,
uses it to control a.e. limits in the Luxemburg gauge, and derives norm
completeness from pointwise absolute convergence of norm-summable series.
-/

open scoped ENNReal Topology
open Filter MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Exponent

omit [MeasurableSpace Ω] in
theorem le_max_one_variablePower_toReal (p u : Ω → ℝ) (ω : Ω)
    (hu : 0 ≤ u ω) (hp : 1 ≤ p ω) :
    u ω ≤ max 1 (variablePower p u ω).toReal := by
  by_cases hu1 : u ω ≤ 1
  · exact hu1.trans (le_max_left _ _)
  · have hone : 1 ≤ ENNReal.ofReal (u ω) := by
      rw [ENNReal.one_le_ofReal]
      exact le_of_not_ge hu1
    have hpow : ENNReal.ofReal (u ω) ≤ ENNReal.ofReal (u ω) ^ p ω :=
      ENNReal.le_rpow_self_of_one_le hone hp
    have hpowtop : ENNReal.ofReal (u ω) ^ p ω ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) (by simp)
    have hreal := (ENNReal.toReal_le_toReal (by simp) hpowtop).2 hpow
    have hreal' : u ω ≤ (variablePower p u ω).toReal := by
      simpa [variablePower, abs_of_nonneg hu, ENNReal.toReal_ofReal hu] using hreal
    exact hreal'.trans (le_max_right _ _)

theorem modular_lim_le_liminf (p : Exponent Ω) (μ : Measure Ω)
    (f : ℕ → Ω →ₘ[μ] ℝ) (g : Ω →ₘ[μ] ℝ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    p.modular μ g ≤ atTop.liminf (fun n ↦ p.modular μ (f n)) := by
  unfold modular Nakano.Analysis.modular
  calc
    (∫⁻ ω, variablePower p g ω ∂μ) =
        ∫⁻ ω, atTop.liminf (fun n ↦ variablePower p (f n) ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      rw [Tendsto.liminf_eq]
      unfold variablePower
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hω.abs)
    _ ≤ atTop.liminf (fun n ↦ ∫⁻ ω, variablePower p (f n) ω ∂μ) := by
      apply lintegral_liminf_le'
      intro n
      exact (variablePower_measurable p.measurable_toFun (f n).measurable p.one_le).aemeasurable

theorem modular_inv_smul_le_one_of_ae_tendsto_of_gauge_le
    (p : Exponent Ω) (μ : Measure Ω) (f : ℕ → p.Space μ)
    (g : Ω →ₘ[μ] ℝ) {C d : ℝ} (hC : 0 ≤ C) (hCd : C < d)
    (hbound : ∀ᶠ n in atTop, p.luxemburgGauge μ (f n) ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (f n : Ω →ₘ[μ] ℝ) ω) atTop (𝓝 (g ω))) :
    p.modular μ (d⁻¹ • g) ≤ 1 := by
  have hd : 0 < d := hC.trans_lt hCd
  have hscaledLim : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (d⁻¹ • (f n : Ω →ₘ[μ] ℝ)) ω) atTop
        (𝓝 ((d⁻¹ • g) ω)) := by
    have hfsmul : ∀ᵐ ω ∂μ, ∀ n,
        (d⁻¹ • (f n : Ω →ₘ[μ] ℝ)) ω = d⁻¹ * (f n : Ω →ₘ[μ] ℝ) ω :=
      ae_all_iff.2 fun n ↦ AEEqFun.coeFn_smul d⁻¹ (f n : Ω →ₘ[μ] ℝ)
    filter_upwards [hlim, hfsmul, AEEqFun.coeFn_smul d⁻¹ g] with ω hω hfs hgs
    simpa only [hfs, hgs, Pi.smul_apply, smul_eq_mul] using hω.const_mul d⁻¹
  have hmod : ∀ᶠ n in atTop,
      p.modular μ (d⁻¹ • (f n : Ω →ₘ[μ] ℝ)) ≤ 1 := by
    filter_upwards [hbound] with n hn
    have hnorm : ‖d⁻¹ • f n‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      calc
        d⁻¹ * ‖f n‖ ≤ d⁻¹ * C := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hd.le)
        _ < d⁻¹ * d := mul_lt_mul_of_pos_left hCd (inv_pos.mpr hd)
        _ = 1 := inv_mul_cancel₀ hd.ne'
    have hgauge : p.luxemburgGauge μ (d⁻¹ • f n) < 1 := by
      simpa only [Space.norm_eq_luxemburgGauge] using hnorm
    exact p.modular_le_one_of_luxemburgGauge_lt_one μ (d⁻¹ • f n) hgauge
  exact (p.modular_lim_le_liminf μ
    (fun n ↦ d⁻¹ • (f n : Ω →ₘ[μ] ℝ)) (d⁻¹ • g) hscaledLim).trans
      (liminf_le_of_frequently_le' hmod.frequently)

theorem memFinite_of_ae_tendsto_of_gauge_bounded
    (p : Exponent Ω) (μ : Measure Ω) (f : ℕ → p.Space μ)
    (g : Ω →ₘ[μ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, p.luxemburgGauge μ (f n) ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (f n : Ω →ₘ[μ] ℝ) ω) atTop (𝓝 (g ω))) :
    p.MemFinite μ g := by
  let d := C + 1
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hscaled : p.modular μ (d⁻¹ • g) ≤ 1 :=
    p.modular_inv_smul_le_one_of_ae_tendsto_of_gauge_le
      μ f g (C := C) (d := d) hC (by change C < C + 1; linarith) hbound hlim
  calc
    p.modular μ g = p.modular μ (d • (d⁻¹ • g)) := by
      rw [← mul_smul]
      simp [(zero_lt_one.trans_le hd).ne']
    _ ≤ ENNReal.ofReal d ^ p.upper * p.modular μ (d⁻¹ • g) :=
      p.modular_smul_upper_of_one_le μ (d⁻¹ • g) hd
    _ < ∞ := ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg
        (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)) (by simp))
      (hscaled.trans_lt ENNReal.one_lt_top)

theorem luxemburgGauge_le_of_ae_tendsto_of_gauge_bounded
    (p : Exponent Ω) (μ : Measure Ω) (f : ℕ → p.Space μ)
    (g : p.Space μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, p.luxemburgGauge μ (f n) ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (f n : Ω →ₘ[μ] ℝ) ω) atTop
      (𝓝 ((g : Ω →ₘ[μ] ℝ) ω))) :
    p.luxemburgGauge μ g ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply csInf_le (p.admissibleScales_bddBelow μ g)
  exact ⟨by linarith, p.modular_inv_smul_le_one_of_ae_tendsto_of_gauge_le
    μ f g hC (by linarith) hbound hlim⟩

theorem ae_summable_of_summable_norm (p : Exponent Ω) (μ : Measure Ω)
    (u : ℕ → p.Space μ) (hu : Summable (fun n ↦ ‖u n‖)) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ (u n : Ω →ₘ[μ] ℝ) ω) := by
  let S : ℝ := ∑' n, ‖u n‖
  let C : ℝ := S + 1
  let s : ℕ → p.Space μ := fun n ↦ ∑ i ∈ Finset.range n, |u i|
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  have hsNorm : ∀ n, ‖s n‖ ≤ S := by
    intro n
    calc
      ‖s n‖ ≤ ∑ i ∈ Finset.range n, ‖|u i|‖ := by
        dsimp [s]
        exact norm_sum_le (Finset.range n) fun i ↦ |u i|
      _ = ∑ i ∈ Finset.range n, ‖u i‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact norm_abs_eq_norm (u i)
      _ ≤ S := by
        dsimp [S]
        exact hu.sum_le_tsum (Finset.range n) (fun i _ ↦ norm_nonneg (u i))
  have hsMod : ∀ n,
      p.modular μ (C⁻¹ • (s n : Ω →ₘ[μ] ℝ)) ≤ 1 := by
    intro n
    have hnorm : ‖C⁻¹ • s n‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC)]
      calc
        C⁻¹ * ‖s n‖ ≤ C⁻¹ * S :=
          mul_le_mul_of_nonneg_left (hsNorm n) (inv_nonneg.mpr hC.le)
        _ < C⁻¹ * C := mul_lt_mul_of_pos_left (by dsimp [C]; linarith) (inv_pos.mpr hC)
        _ = 1 := inv_mul_cancel₀ hC.ne'
    have hgauge : p.luxemburgGauge μ (C⁻¹ • s n) < 1 := by
      simpa only [Space.norm_eq_luxemburgGauge] using hnorm
    exact p.modular_le_one_of_luxemburgGauge_lt_one μ (C⁻¹ • s n) hgauge
  let V : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    variablePower p
      ((C⁻¹ • (s n : Ω →ₘ[μ] ℝ) : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω
  have hVmeas : ∀ n, Measurable (V n) := fun n ↦
    variablePower_measurable p.measurable_toFun
      (C⁻¹ • (s n : Ω →ₘ[μ] ℝ)).measurable p.one_le
  have hsMono : ∀ n, s n ≤ s (n + 1) := by
    intro n
    dsimp [s]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg (u n))
  have hsNonneg : ∀ n, 0 ≤ s n := by
    intro n
    dsimp [s]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)
  have hVmono : ∀ n, ∀ᵐ ω ∂μ, V n ω ≤ V (n + 1) ω := by
    intro n
    have hscaled : C⁻¹ • s n ≤ C⁻¹ • s (n + 1) :=
      smul_le_smul_of_nonneg_left (hsMono n) (inv_nonneg.mpr hC.le)
    have hscaledNonneg : 0 ≤ C⁻¹ • s n :=
      smul_nonneg (inv_nonneg.mpr hC.le) (hsNonneg n)
    have hscaledNonneg' : 0 ≤ C⁻¹ • s (n + 1) :=
      smul_nonneg (inv_nonneg.mpr hC.le) (hsNonneg (n + 1))
    have hleAE := AEEqFun.coeFn_le.mpr
      (show (C⁻¹ • (s n : Ω →ₘ[μ] ℝ)) ≤ C⁻¹ • (s (n + 1) : Ω →ₘ[μ] ℝ) from hscaled)
    have hnAE := AEEqFun.coeFn_le.mpr
      (show (0 : Ω →ₘ[μ] ℝ) ≤ C⁻¹ • (s n : Ω →ₘ[μ] ℝ) from hscaledNonneg)
    have hnAE' := AEEqFun.coeFn_le.mpr
      (show (0 : Ω →ₘ[μ] ℝ) ≤ C⁻¹ • (s (n + 1) : Ω →ₘ[μ] ℝ) from hscaledNonneg')
    filter_upwards [hleAE, hnAE, hnAE',
      (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ))] with ω hle hn hn' hzero
    apply variablePower_mono p _ _ ω (p.nonneg ω)
    rw [abs_of_nonneg (by simpa [hzero] using hn),
      abs_of_nonneg (by simpa [hzero] using hn')]
    exact hle
  have hIntSup : (∫⁻ ω, ⨆ n, V n ω ∂μ) ≤ 1 := by
    rw [lintegral_iSup_ae hVmeas hVmono]
    exact iSup_le fun n ↦ hsMod n
  have hSupFinite : ∀ᵐ ω ∂μ, (⨆ n, V n ω) < ∞ :=
    ae_lt_top' ((Measurable.iSup hVmeas).aemeasurable)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hIntSup)
  have hsCoe : ∀ n, ((s n : p.Space μ) : Ω →ₘ[μ] ℝ) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ Finset.range n, |(u i : Ω →ₘ[μ] ℝ) ω| := by
    intro n
    induction n with
    | zero =>
        simpa [s] using (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ))
    | succ n ih =>
        filter_upwards [ih,
          AEEqFun.coeFn_add (s n : Ω →ₘ[μ] ℝ) (|u n| : Ω →ₘ[μ] ℝ),
          AEEqFun.coeFn_abs (u n : Ω →ₘ[μ] ℝ)] with ω hs hadd habs
        rw [show s (n + 1) = s n + |u n| by simp [s, Finset.sum_range_succ],
          show ((s n + |u n| : p.Space μ) : Ω →ₘ[μ] ℝ) =
            (s n : Ω →ₘ[μ] ℝ) + (|u n| : Ω →ₘ[μ] ℝ) by rfl,
          hadd, Pi.add_apply, hs, habs, Finset.sum_range_succ]
  have hsmulCoe : ∀ᵐ ω ∂μ, ∀ n,
      (C⁻¹ • (s n : Ω →ₘ[μ] ℝ)) ω = C⁻¹ * (s n : Ω →ₘ[μ] ℝ) ω :=
    ae_all_iff.2 fun n ↦ AEEqFun.coeFn_smul C⁻¹ (s n : Ω →ₘ[μ] ℝ)
  filter_upwards [hSupFinite, ae_all_iff.2 hsCoe, hsmulCoe] with ω htop hs hsmul
  have hpartial : ∀ n, ∑ i ∈ Finset.range n, |(u i : Ω →ₘ[μ] ℝ) ω| ≤
      C * max 1 (⨆ n, V n ω).toReal := by
    intro n
    have hscaledNonneg : 0 ≤ (C⁻¹ • (s n : Ω →ₘ[μ] ℝ)) ω := by
      rw [hsmul n, hs n]
      exact mul_nonneg (inv_nonneg.mpr hC.le)
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    have hx := le_max_one_variablePower_toReal p
      (((C⁻¹ • (s n : Ω →ₘ[μ] ℝ) : Ω →ₘ[μ] ℝ) : Ω → ℝ)) ω
      hscaledNonneg (p.one_le ω)
    have hVle : V n ω ≤ ⨆ m, V m ω := le_iSup (fun m ↦ V m ω) n
    have hVreal : (V n ω).toReal ≤ (⨆ m, V m ω).toReal :=
      ENNReal.toReal_mono htop.ne hVle
    have hx' : (C⁻¹ • (s n : Ω →ₘ[μ] ℝ)) ω ≤
        max 1 (⨆ m, V m ω).toReal :=
      hx.trans (max_le_max_left 1 hVreal)
    rw [hsmul n, hs n] at hx'
    calc
      ∑ i ∈ Finset.range n, |(u i : Ω →ₘ[μ] ℝ) ω| =
          C * (C⁻¹ * ∑ i ∈ Finset.range n, |(u i : Ω →ₘ[μ] ℝ) ω|) := by
            field_simp
      _ ≤ C * max 1 (⨆ m, V m ω).toReal :=
        mul_le_mul_of_nonneg_left hx' hC.le
  have habs : Summable (fun n ↦ |(u n : Ω →ₘ[μ] ℝ) ω|) :=
    summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hpartial
  have hnorm : Summable (fun n ↦ ‖(u n : Ω →ₘ[μ] ℝ) ω‖) := by
    simpa only [Real.norm_eq_abs] using habs
  exact hnorm.of_norm

theorem exists_tendsto_sum_range_of_summable_norm (p : Exponent Ω) (μ : Measure Ω)
    (u : ℕ → p.Space μ) (hu : Summable (fun n ↦ ‖u n‖)) :
    ∃ g : p.Space μ, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, u i) atTop (𝓝 g) := by
  let f : ℕ → p.Space μ := fun n ↦ ∑ i ∈ Finset.range n, u i
  have hfCoe : ∀ n, ((f n : p.Space μ) : Ω →ₘ[μ] ℝ) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ Finset.range n, (u i : Ω →ₘ[μ] ℝ) ω := by
    intro n
    induction n with
    | zero =>
        simpa [f] using (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ))
    | succ n ih =>
        filter_upwards [ih,
          AEEqFun.coeFn_add (f n : Ω →ₘ[μ] ℝ) (u n : Ω →ₘ[μ] ℝ)] with ω hs hadd
        rw [show f (n + 1) = f n + u n by simp [f, Finset.sum_range_succ],
          show ((f n + u n : p.Space μ) : Ω →ₘ[μ] ℝ) =
            (f n : Ω →ₘ[μ] ℝ) + (u n : Ω →ₘ[μ] ℝ) by rfl,
          hadd, Pi.add_apply, hs, Finset.sum_range_succ]
  have hfLimit : ∀ᵐ ω ∂μ, ∃ l : ℝ,
      Tendsto (fun n ↦ (f n : Ω →ₘ[μ] ℝ) ω) atTop (𝓝 l) := by
    filter_upwards [p.ae_summable_of_summable_norm μ u hu,
      ae_all_iff.2 hfCoe] with ω hsum hcoe
    refine ⟨∑' i, (u i : Ω →ₘ[μ] ℝ) ω, ?_⟩
    simpa only [hcoe] using hsum.hasSum.tendsto_sum_nat
  obtain ⟨g, hg, hfg⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n ↦ (f n : Ω →ₘ[μ] ℝ).aestronglyMeasurable) hfLimit
  let gAE : Ω →ₘ[μ] ℝ := AEEqFun.mk g hg.aestronglyMeasurable
  have hfgAE : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (f n : Ω →ₘ[μ] ℝ) ω) atTop
      (𝓝 (gAE ω)) := by
    filter_upwards [hfg, AEEqFun.coeFn_mk g hg.aestronglyMeasurable] with ω hlim hcoe
    rwa [hcoe]
  let S : ℝ := ∑' n, ‖u n‖
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hfNorm : ∀ n, ‖f n‖ ≤ S := by
    intro n
    calc
      ‖f n‖ ≤ ∑ i ∈ Finset.range n, ‖u i‖ := by
        dsimp [f]
        exact norm_sum_le (Finset.range n) u
      _ ≤ S := by
        dsimp [S]
        exact hu.sum_le_tsum (Finset.range n) (fun i _ ↦ norm_nonneg (u i))
  have hgFinite : p.MemFinite μ gAE := p.memFinite_of_ae_tendsto_of_gauge_bounded
    μ f gAE hS (.of_forall fun n ↦ by
      simpa only [Space.norm_eq_luxemburgGauge] using hfNorm n) hfgAE
  let gSpace : p.Space μ := ⟨gAE, hgFinite⟩
  let T : ℕ → ℝ := fun n ↦ ∑' k, ‖u (k + n)‖
  have htailNorm : ∀ n k, ‖f (n + k) - f n‖ ≤ T n := by
    intro n k
    have htailEq : f (n + k) - f n = ∑ i ∈ Finset.range k, u (n + i) := by
      dsimp [f]
      rw [Finset.sum_range_add]
      abel
    rw [htailEq]
    calc
      ‖∑ i ∈ Finset.range k, u (n + i)‖ ≤
          ∑ i ∈ Finset.range k, ‖u (n + i)‖ :=
        norm_sum_le (Finset.range k) fun i ↦ u (n + i)
      _ = ∑ i ∈ Finset.range k, ‖u (i + n)‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.add_comm]
      _ ≤ T n := by
        dsimp [T]
        exact ((summable_nat_add_iff n).2 hu).sum_le_tsum
          (Finset.range k) (fun i _ ↦ norm_nonneg (u (i + n)))
  have hdist : ∀ n, dist (f n) gSpace ≤ T n := by
    intro n
    let q : ℕ → p.Space μ := fun k ↦ f (n + k) - f n
    let qlim : p.Space μ := gSpace - f n
    have hqLim : ∀ᵐ ω ∂μ,
        Tendsto (fun k ↦ (q k : Ω →ₘ[μ] ℝ) ω) atTop
          (𝓝 ((qlim : Ω →ₘ[μ] ℝ) ω)) := by
      have hqCoe : ∀ᵐ ω ∂μ, ∀ k,
          (q k : Ω →ₘ[μ] ℝ) ω =
            (f (n + k) : Ω →ₘ[μ] ℝ) ω - (f n : Ω →ₘ[μ] ℝ) ω :=
        ae_all_iff.2 fun k ↦ AEEqFun.coeFn_sub
          (f (n + k) : Ω →ₘ[μ] ℝ) (f n : Ω →ₘ[μ] ℝ)
      have hqlimCoe : ∀ᵐ ω ∂μ,
          (qlim : Ω →ₘ[μ] ℝ) ω =
            (gSpace : Ω →ₘ[μ] ℝ) ω - (f n : Ω →ₘ[μ] ℝ) ω :=
        AEEqFun.coeFn_sub (gSpace : Ω →ₘ[μ] ℝ) (f n : Ω →ₘ[μ] ℝ)
      filter_upwards [hfgAE, hqCoe, hqlimCoe] with ω hlim hq hqlim
      have hshift : Tendsto
          (fun k ↦ (f (n + k) : Ω →ₘ[μ] ℝ) ω) atTop
          (𝓝 ((gSpace : Ω →ₘ[μ] ℝ) ω)) := by
        simpa only [Nat.add_comm] using hlim.comp (tendsto_add_atTop_nat n)
      simpa only [hq, hqlim] using hshift.sub tendsto_const_nhds
    have hqBound : ∀ᶠ k in atTop, p.luxemburgGauge μ (q k) ≤ T n :=
      .of_forall fun k ↦ by
        simpa only [Space.norm_eq_luxemburgGauge] using htailNorm n k
    have hqGauge := p.luxemburgGauge_le_of_ae_tendsto_of_gauge_bounded
      μ q qlim (tsum_nonneg fun _ ↦ norm_nonneg _) hqBound hqLim
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    simpa only [qlim, Space.norm_eq_luxemburgGauge] using hqGauge
  refine ⟨gSpace, ?_⟩
  change Tendsto f atTop (𝓝 gSpace)
  apply tendsto_iff_dist_tendsto_zero.2
  exact squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (.of_forall hdist)
    (tendsto_sum_nat_add fun n ↦ ‖u n‖)

noncomputable instance Space.instCompleteSpace (p : Exponent Ω) (μ : Measure Ω) :
    CompleteSpace (p.Space μ) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦
    p.exists_tendsto_sum_range_of_summable_norm μ u hu

end Exponent

end

end Nakano.Analysis
