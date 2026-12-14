import ConditionalKernelsNondividing.ConditioningAlgebra
import ConditionalKernelsNondividing.Reconstruction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Nakano.Analysis.LuxemburgNorm

/-! Division by an anchor takes norm convergence to convergence in its
finite weighted measure. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

private theorem modular_le_ofReal_norm_of_norm_le_one {f : p.Space μ} (hf : ‖f‖ ≤ 1) :
    p.modular μ f.1 ≤ ENNReal.ofReal ‖f‖ := by
  by_cases h : f = 0
  · simp [h, p.modular_zero μ]
  have hpos := norm_pos_iff.mpr h
  let g : p.Space μ := ‖f‖⁻¹ • f
  have hg : ‖g‖ = 1 := by
    change ‖(‖f‖⁻¹ : ℝ) • f‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
      inv_mul_cancel₀ hpos.ne']
  have hmg : p.modular μ g.1 ≤ 1 :=
    (p.luxemburgGauge_le_one_iff_modular_le_one μ g).mp hg.le
  have hfg : ‖f‖ • g = f := by
    change ‖f‖ • ((‖f‖⁻¹ : ℝ) • f) = f
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  calc
    p.modular μ f.1 = p.modular μ (‖f‖ • g.1) :=
      congrArg (fun u : p.Space μ => p.modular μ u.1) hfg.symm
    _ ≤ ENNReal.ofReal ‖f‖ ^ p.lower * p.modular μ g.1 :=
      p.modular_smul_upper_of_le_one μ g.1 hpos hf
    _ ≤ ENNReal.ofReal ‖f‖ ^ p.lower := by
      simpa only [mul_one] using mul_le_mul_right hmg (ENNReal.ofReal ‖f‖ ^ p.lower)
    _ ≤ ENNReal.ofReal ‖f‖ := by
      simpa only [ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.mpr hf) p.one_le_lower

/-- An anchor-weighted level set of a ratio is bounded by the numerator's
modular. The factor is positive for every positive threshold. -/
theorem anchorMeasure_ratio_tail_mul_le_modular {a f : Ω → ℝ}
    (ha : Measurable a) (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (min ε 1) ^ p.upper *
        anchorMeasure μ p a {ω | ε ≤ |f ω / a ω|} ≤ modular μ p f := by
  let c := min ε 1
  let s := {ω | ε ≤ |f ω / a ω|}
  have hc : 0 < c := lt_min hε zero_lt_one
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.div ha))
  have hpower := variablePower_measurable p.measurable_toFun ha p.one_le
  change ENNReal.ofReal c ^ p.upper * anchorMeasure μ p a s ≤ modular μ p f
  rw [anchorMeasure, withDensity_apply _ hs, ← lintegral_const_mul _ hpower,
    ← lintegral_indicator hs]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ s
  · rw [indicator_of_mem hω]
    have htail : ε ≤ |f ω / a ω| := hω
    have haω : a ω ≠ 0 := by
      intro hzero
      exact hε.not_ge (by simpa [hzero] using htail)
    have hmul : c * |a ω| ≤ |f ω| := by
      apply (le_div_iff₀ (abs_pos.mpr haω)).mp
      exact (min_le_left ε 1).trans (by simpa only [abs_div] using htail)
    refine (variablePower_smul_lower_of_le_one p a ω hc hc₁ (p.le_upper ω)
      (p.nonneg ω)).trans (variablePower_mono p (c • a) f ω (p.nonneg ω) ?_)
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc] using hmul
  · rw [indicator_of_notMem hω]
    exact bot_le

/-- Norm convergence in the Nakano space gives convergence in the
anchor-weighted measure after dividing each representative by the anchor. -/
theorem tendstoInMeasure_anchorRatio_of_tendsto
    {ι : Type*} {l : Filter ι} (a : p.Space μ) {f : ι → p.Space μ} {g : p.Space μ}
    (h : Tendsto f l (𝓝 g)) :
    TendstoInMeasure (anchorMeasure μ p a.1) (fun j ω => (f j).1 ω / a.1 ω) l
      (fun ω => g.1 ω / a.1 ω) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let ν := anchorMeasure μ p a.1
  let C : ℝ≥0∞ := ENNReal.ofReal (min ε 1) ^ p.upper
  have hc : 0 < ENNReal.ofReal (min ε 1) := ENNReal.ofReal_pos.mpr (lt_min hε zero_lt_one)
  have hp₀ : 0 ≤ p.upper := zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)
  have hC₀ : C ≠ 0 := (ENNReal.rpow_pos hc ENNReal.ofReal_ne_top).ne'
  have hCtop : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp₀ ENNReal.ofReal_ne_top
  let d (j : ι) := ν {ω | ε ≤ dist ((f j).1 ω / a.1 ω) (g.1 ω / a.1 ω)}
  have hd (j : ι) : C * d j ≤ p.modular μ (f j - g).1 := by
    have hcut : d j = ν {ω | ε ≤ |(f j - g).1 ω / a.1 ω|} := by
      apply measure_congr
      have hsub := (withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_eq
        (AEEqFun.coeFn_sub (f j).1 g.1)
      filter_upwards [hsub] with ω hω
      change (f j - g).1 ω = (f j).1 ω - g.1 ω at hω
      apply propext
      change (ε ≤ dist ((f j).1 ω / a.1 ω) (g.1 ω / a.1 ω)) ↔
        (ε ≤ |(f j - g).1 ω / a.1 ω|)
      rw [Real.dist_eq, ← sub_div, hω]
    rw [hcut]
    exact anchorMeasure_ratio_tail_mul_le_modular a.1.measurable (f j - g).1.measurable hε
  have hnorm : Tendsto (fun j => ‖f j - g‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp h
  have hnorm' : Tendsto (fun j => ENNReal.ofReal ‖f j - g‖) l (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  have hupper : Tendsto (fun j => C⁻¹ * ENNReal.ofReal ‖f j - g‖) l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hnorm' (Or.inr (ENNReal.inv_ne_top.mpr hC₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hnorm.eventually (gt_mem_nhds zero_lt_one)] with j hj
  calc
    d j = C⁻¹ * (C * d j) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC₀ hCtop, one_mul]
    _ ≤ C⁻¹ * ENNReal.ofReal ‖f j - g‖ :=
      mul_le_mul_right ((hd j).trans (modular_le_ofReal_norm_of_norm_le_one hj.le)) _

/-- A norm-convergent sequence has a subsequence whose anchor ratios
converge almost everywhere for the anchor weight. -/
theorem exists_seq_tendsto_ae_anchorRatio (a : p.Space μ) {f : ℕ → p.Space μ} {g : p.Space μ}
    (h : Tendsto f atTop (𝓝 g)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂anchorMeasure μ p a.1,
      Tendsto (fun j => (f (ns j)).1 ω / a.1 ω) atTop (𝓝 (g.1 ω / a.1 ω)) :=
  (tendstoInMeasure_anchorRatio_of_tendsto a h).exists_seq_tendsto_ae

/-- If approximating ratios admit measurable representatives in a fixed
σ-algebra, so does the ratio of the norm limit, modulo the anchor weight. -/
theorem exists_measurable_anchorRatio_of_tendsto
    (a : p.Space μ) {f : ℕ → p.Space μ} {g : p.Space μ}
    (h : Tendsto f atTop (𝓝 g)) {m : MeasurableSpace Ω}
    (hf : ∀ j, ∃ r : Ω → ℝ, Measurable[m] r ∧
      r =ᵐ[anchorMeasure μ p a.1] (fun ω => (f j).1 ω / a.1 ω)) :
    ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (fun ω => g.1 ω / a.1 ω) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨ns, -, hns⟩ := exists_seq_tendsto_ae_anchorRatio a h
  choose r hrmeas hreq using hf
  have hr : ∀ᵐ ω ∂anchorMeasure μ p a.1, ∀ j, r j ω = (f j).1 ω / a.1 ω :=
    ae_all_iff.mpr hreq
  refine ⟨fun ω => limsup (fun j => r (ns j) ω) atTop, ?_, ?_⟩
  · letI : MeasurableSpace Ω := m
    exact Measurable.limsup (fun j => hrmeas (ns j))
  · filter_upwards [hns, hr] with ω hω hrω
    exact (hω.congr (fun j => (hrω (ns j)).symm)).limsup_eq

/-- A projective cut of a tuple whose ratios have measurable representatives
also has a measurable representative on the anchor support. -/
theorem exists_measurableSet_projectiveCut_of_measurableRatios
    {n : ℕ} (a : p.Space μ) (u : Ω → Fin n → ℝ) {m : MeasurableSpace Ω}
    (he : MeasurableSet[m] {ω | 0 < a.1 ω})
    (hp : Measurable[m] ({ω | 0 < a.1 ω}.indicator (p : Ω → ℝ)))
    (hu : ∀ i, ∃ r : Ω → ℝ, Measurable[m] r ∧
      r =ᵐ[anchorMeasure μ p a.1] fun ω => u ω i / a.1 ω)
    {S : Set (ℝ × (Fin n → ℝ) × ℝ)} (hS : MeasurableSet S) (hprojective : IsProjectiveCut S) :
    ∃ t : Set Ω, MeasurableSet[m] t ∧
      t =ᵐ[anchorMeasure μ p a.1]
        ({ω | 0 < a.1 ω} ∩ (fun ω => (a.1 ω, u ω, p ω)) ⁻¹' S : Set Ω) := by
  choose r hrm hrae using hu
  let e : Set Ω := {ω | 0 < a.1 ω}
  let v : Ω → ℝ × (Fin n → ℝ) × ℝ := fun ω => (1, (fun i => r i ω), e.indicator p ω)
  have hv : Measurable[m] v := by
    letI : MeasurableSpace Ω := m
    exact measurable_const.prodMk ((measurable_pi_iff.mpr hrm).prodMk hp)
  refine ⟨e ∩ v ⁻¹' S, he.inter (hv hS), ?_⟩
  have hr : ∀ᵐ ω ∂anchorMeasure μ p a.1, ∀ i, r i ω = u ω i / a.1 ω :=
    ae_all_iff.mpr hrae
  filter_upwards [hr] with ω hω
  apply propext
  change (ω ∈ e ∧ v ω ∈ S) ↔ (ω ∈ e ∧ (a.1 ω, u ω, p ω) ∈ S)
  apply and_congr_right
  intro hωe
  have hre : 0 < a.1 ω := hωe
  simpa only [v, show (fun i => r i ω) = (fun i => u ω i / a.1 ω) from funext hω,
    indicator_of_mem hωe] using hprojective.normalize hre (u ω) (p ω)

end ConditionalKernelsNondividing
