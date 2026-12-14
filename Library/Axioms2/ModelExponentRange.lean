import Axioms2.ModelGlobalNakano
import Axioms2.ModelPinningWitnesses
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Recovery of the exact essential exponent range in `lem:direct-range`. -/

namespace Axioms2

open Set Filter MeasureTheory Nakano.Analysis
open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory
open scoped ENNReal

noncomputable section

/-- If the exponent avoids an enlarged window, the two scaled modulars
control the whole modular by the corresponding tail coefficients. -/
private theorem modular_le_of_ae_outside {Ω : Type*} [MeasurableSpace Ω]
    (p : Exponent Ω) (μ : Measure Ω) (f : Ω →ₘ[μ] ℝ) {ρ a b γ : ℝ}
    (hρ : 1 ≤ ρ) (hout : ∀ᵐ ω ∂μ, p ω ≤ a - γ ∨ b + γ ≤ p ω) :
    p.modular μ f ≤ ENNReal.ofReal (ρ ^ (-(b + γ))) * p.modular μ (ρ • f) +
      ENNReal.ofReal (ρ ^ (a - γ)) * p.modular μ (ρ⁻¹ • f) := by
  have hρpos := zero_lt_one.trans_le hρ
  let F : Ω → ℝ := f
  let U := variablePower p (ρ • F)
  let L := variablePower p (ρ⁻¹ • F)
  let B := ENNReal.ofReal (ρ ^ (-(b + γ)))
  let A := ENNReal.ofReal (ρ ^ (a - γ))
  have hmeas (c : ℝ) : Measurable (variablePower p (c • F)) :=
    variablePower_measurable p.measurable_toFun
      (show Measurable (fun ω => c * f ω) from measurable_const.mul f.measurable) p.one_le
  change Nakano.Analysis.modular μ p F ≤
    B * Nakano.Analysis.modular μ p ((ρ • f : Ω →ₘ[μ] ℝ) : Ω → ℝ) +
      A * Nakano.Analysis.modular μ p ((ρ⁻¹ • f : Ω →ₘ[μ] ℝ) : Ω → ℝ)
  rw [modular_congr_ae (ae_eq_refl _) (AEEqFun.coeFn_smul ρ f),
    modular_congr_ae (ae_eq_refl _) (AEEqFun.coeFn_smul ρ⁻¹ f)]
  change (∫⁻ ω, variablePower p F ω ∂μ) ≤ B * (∫⁻ ω, U ω ∂μ) + A * (∫⁻ ω, L ω ∂μ)
  rw [← lintegral_const_mul B (hmeas ρ), ← lintegral_const_mul A (hmeas ρ⁻¹),
    ← lintegral_add_left (measurable_const.mul (hmeas ρ))]
  apply lintegral_mono_ae
  filter_upwards [hout] with ω hω
  have hcomparison {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : 1 ≤ d * c ^ p ω) :
      variablePower p F ω ≤ ENNReal.ofReal d * variablePower p (c • F) ω := by
    rw [variablePower_smul p F ω hc (p.nonneg ω), ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg hc (p.nonneg ω), ← ENNReal.ofReal_mul hd]
    simpa only [ENNReal.ofReal_one, one_mul] using
      mul_le_mul_left (ENNReal.ofReal_le_ofReal h) (variablePower p F ω)
  rcases hω with hlo | hhi
  · apply (hcomparison (inv_nonneg.mpr hρpos.le) (Real.rpow_nonneg hρpos.le _)
      (show 1 ≤ ρ ^ (a - γ) * (ρ⁻¹) ^ p ω by
        rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hρpos, ← Real.rpow_zero ρ]
        exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith))).trans
    exact le_add_of_nonneg_left bot_le
  · apply (hcomparison hρpos.le (Real.rpow_nonneg hρpos.le _)
      (show 1 ≤ ρ ^ (-(b + γ)) * ρ ^ p ω by
        rw [← Real.rpow_add hρpos, ← Real.rpow_zero ρ]
        exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith))).trans
    exact le_add_of_nonneg_right bot_le

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  [∀ n, CompleteSpace (M.Carrier n)]

set_option maxHeartbeats 1000000 in
/-- Every neighborhood of each point of the prescribed interval has
positive preimage measure for the recovered exponent. -/
theorem modelGlobalNakano_hasEssentialRange_of_windowPinning
    (hCore : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
    {K : Set ℝ} (hKI : K ⊆ Icc interval.lower interval.upper)
    (hpin : ∀ (w : PinningInterval interval),
      (∃ t ∈ K, (w.lower : ℝ) < t ∧ t < (w.upper : ℝ)) →
      ∀ (N : BallRadius) (m : ℕ) (tests : WindowTestFamily N m),
        (pinningCondition parameters w tests).SatisfiedBy M.toPrestructure) :
    @Exponent.HasEssentialRange _ (modelGlobalNakanoRepresentation hCore).measurable
      (modelGlobalNakanoRepresentation hCore).exponent (modelGlobalNakanoRepresentation hCore).measure
      K := by
  let R := modelGlobalNakanoRepresentation hCore
  letI := R.measurable
  let p := R.exponent
  let μ := R.measure
  change p.HasEssentialRange μ K
  intro t ht ε hε
  obtain ⟨a, hat₀, hat⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
  obtain ⟨b, htb, htb₀⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
  let w : PinningInterval interval :=
    ⟨a, b, by exact_mod_cast hat.trans htb, ⟨t, (hKI ht).1, (hKI ht).2, hat, htb⟩⟩
  let γ := ε / 2
  have hγ : 0 < γ := half_pos hε
  have htend : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ)))
  obtain ⟨j, hj⟩ := (htend.eventually_gt_atTop 4).exists
  let ρ : ℝ := 2 ^ j
  have hρ : 1 ≤ ρ := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))
  have hρpos := zero_lt_one.trans_le hρ
  have hρinv := inv_pos.mpr hρpos
  have hρneg : 4 * ρ ^ (-γ) < 1 := by
    rw [Real.rpow_neg hρpos.le, ← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos hρpos γ)).mpr hj
  obtain ⟨N, tests, hscale, hinv⟩ := exists_reciprocalWindowTests j
  let c := min ((1 / 2 : ℝ) ^ interval.lower) ((1 / 2 : ℝ) ^ interval.upper)
  have hc : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  let U : ℝ := ρ ^ (b : ℝ)
  let L : ℝ := (ρ⁻¹) ^ (a : ℝ)
  have hU : 0 < U := Real.rpow_pos_of_pos hρpos _
  have hL : 0 < L := Real.rpow_pos_of_pos hρinv _
  let η := min (1 / 2 : ℝ) (min (c * U) (c * L))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (mul_pos hc hU) (mul_pos hc hL))
  have hηnorm : η ≤ 1 / 2 := min_le_left _ _
  have hηU : η ≤ c * U := (min_le_right _ _).trans (min_le_left _ _)
  have hηL : η ≤ c * L := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x, hxnorm, htests⟩ := model_exists_windowPinning_point_of_satisfied hCore w tests
    (hpin w ⟨t, ht, hat, htb⟩ N 1 tests) hη
  let m := modelModular hCore x
  have hcm : c ≤ m := modelModular_threshold hCore (1 / 2) (by norm_num) x (by
    linarith [(abs_lt.mp hxnorm).1])
  have hm : 0 < m := hc.trans_le hcm
  have hforward : modelModular hCore (ρ • x) ≤ 2 * U * m := by
    have h := htests 0
    rw [pinningUpper, hscale] at h
    change modelModular hCore (ρ • x) < max (ρ ^ (a : ℝ)) U * m + η at h
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hρ (hat.trans htb).le)] at h
    nlinarith [mul_le_mul_of_nonneg_right hcm hU.le]
  have hbackward : modelModular hCore (ρ⁻¹ • x) ≤ 2 * L * m := by
    have h := htests 1
    rw [pinningUpper, hinv] at h
    change modelModular hCore (ρ⁻¹ • x) < max L ((ρ⁻¹) ^ (b : ℝ)) * m + η at h
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hρinv
      (inv_le_one_of_one_le₀ hρ) (hat.trans htb).le)] at h
    nlinarith [mul_le_mul_of_nonneg_right hcm hL.le]
  by_contra! hnull
  have hout : ∀ᵐ ω ∂μ, p ω ≤ (a : ℝ) - γ ∨ (b : ℝ) + γ ≤ p ω := by
    have hae : ∀ᵐ ω ∂μ, p ω ∉ Metric.ball t ε := by
      rw [ae_iff]
      simpa only [not_not] using (nonpos_iff_eq_zero.mp hnull)
    filter_upwards [hae] with ω hω
    by_contra! hin
    apply hω
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change (a : ℝ) - ε / 2 < p ω ∧ p ω < (b : ℝ) + ε / 2 at hin
    exact ⟨by linarith [hin.1], by linarith [hin.2]⟩
  let B : ℝ := ρ ^ (-((b : ℝ) + γ))
  let A : ℝ := ρ ^ ((a : ℝ) - γ)
  have hB : 0 ≤ B := Real.rpow_nonneg hρpos.le _
  have hA : 0 ≤ A := Real.rpow_nonneg hρpos.le _
  have hBU : B * U = ρ ^ (-γ) := by
    dsimp [B, U]
    rw [← Real.rpow_add hρpos]
    congr 1
    ring
  have hAL : A * L = ρ ^ (-γ) := by
    dsimp [A, L]
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hρpos]
    congr 1
    ring
  let J := R.map.toLinearIsometry
  have hmod := modular_le_of_ae_outside p μ (J x).1 hρ hout
  have hkey : m ≤ B * modelModular hCore (ρ • x) + A * modelModular hCore (ρ⁻¹ • x) := by
    have hmod' : p.modular μ (J x).1 ≤ ENNReal.ofReal B * p.modular μ (J (ρ • x)).1 +
        ENNReal.ofReal A * p.modular μ (J (ρ⁻¹ • x)).1 := by
      rw [map_smul, map_smul]
      exact hmod
    change R.exponent.modular R.measure (R.map x).1 ≤
      ENNReal.ofReal B * R.exponent.modular R.measure (R.map (ρ • x)).1 +
        ENNReal.ofReal A * R.exponent.modular R.measure (R.map (ρ⁻¹ • x)).1 at hmod'
    rw [R.modular_eq, R.modular_eq, R.modular_eq, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_add (mul_nonneg hB (modelModular_nonneg hCore _))
        (mul_nonneg hA (modelModular_nonneg hCore _))] at hmod'
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hB (modelModular_nonneg hCore _))
      (mul_nonneg hA (modelModular_nonneg hCore _)))).mp hmod'
  have htotal : m ≤ 4 * ρ ^ (-γ) * m := calc
    m ≤ B * modelModular hCore (ρ • x) + A * modelModular hCore (ρ⁻¹ • x) := hkey
    _ ≤ B * (2 * U * m) + A * (2 * L * m) :=
      add_le_add (mul_le_mul_of_nonneg_left hforward hB) (mul_le_mul_of_nonneg_left hbackward hA)
    _ = 4 * ρ ^ (-γ) * m := by
      calc
        _ = 2 * (B * U) * m + 2 * (A * L) * m := by ring
        _ = _ := by rw [hBU, hAL]; ring
  exact (not_lt_of_ge htotal) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hρneg hm)

variable (hM : Theory.Models (theory parameters interval) M.toPrestructure)

local notation "hCore" => models_reconstructionTheory_of_models hM

/-- The interval theorem is the case in which every window meeting the interval is tested. -/
theorem modelGlobalNakano_hasEssentialRange :
    @Exponent.HasEssentialRange _ (modelGlobalNakanoRepresentation hCore).measurable
      (modelGlobalNakanoRepresentation hCore).exponent (modelGlobalNakanoRepresentation hCore).measure
      (Icc interval.lower interval.upper) := by
  apply modelGlobalNakano_hasEssentialRange_of_windowPinning hCore Subset.rfl
  intro w _ N m tests
  exact model_windowPinningTheory hM _ ⟨.atWindow w N m tests, rfl⟩

/-- The recovered exponent has no essential-range points outside the
prescribed interval, including when the interval is a singleton. -/
theorem modelGlobalNakano_essentialRange :
    let R := modelGlobalNakanoRepresentation hCore
    {t : ℝ | ∀ ε : ℝ, 0 < ε → 0 < R.measure (R.exponent ⁻¹' Metric.ball t ε)} =
      Icc interval.lower interval.upper := by
  let R := modelGlobalNakanoRepresentation hCore
  letI := R.measurable
  let p := R.exponent
  let μ := R.measure
  have hrange (ω : R.carrier) : p ω ∈ Icc interval.lower interval.upper :=
    ⟨by simpa only [R.lower_eq] using p.lower_le ω, by simpa only [R.upper_eq] using p.le_upper ω⟩
  change {t : ℝ | ∀ ε : ℝ, 0 < ε → 0 < μ (p ⁻¹' Metric.ball t ε)} = _
  ext t
  constructor
  · intro ht
    change ∀ ε : ℝ, 0 < ε → 0 < μ (p ⁻¹' Metric.ball t ε) at ht
    by_contra htoutside
    have hopen : IsOpen (Icc interval.lower interval.upper : Set ℝ)ᶜ :=
      isClosed_Icc.isOpen_compl
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen t htoutside
    have hnull : p ⁻¹' Metric.ball t ε = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ω hω => (hsub hω) (hrange ω)
    simpa only [hnull, measure_empty, lt_self_iff_false] using ht ε hε
  · exact modelGlobalNakano_hasEssentialRange hM t

end
end Axioms2
