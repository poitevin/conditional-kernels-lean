import Axioms2.ModelPinningWitnesses
import NakanoLattices.Reconstruction.CompactRange
import Nakano.Analysis.ModularLaplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Reciprocal-scale window tests on the literal coordinate balls. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic Filter MeasureTheory Set Nakano.Analysis
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {Ω : Type*} [MeasurableSpace Ω] (p : Exponent Ω) (μ : Measure Ω)
  (L : LanguageParameters) (hL : L.Compatible p)

local notation "X" => p.Space μ
local notation "P" => (standardNakanoStructure L p μ hL).toPrestructure
local notation "Θ" => p.realModular μ

private theorem standard_exists_windowPinning_point {I : WeightedDefect.ExponentInterval}
    (window : PinningInterval I) {N : BallRadius} {k : ℕ} (tests : WindowTestFamily N k)
    (hwindow : (pinningCondition L window tests).SatisfiedBy P)
    {η : ℝ} (hη : 0 < η) :
    ∃ x : X, |‖x‖ - 1| < η ∧ ∀ i,
      Θ (((tests.scale i).value : ℝ) • x) <
        pinningUpper window (tests.scale i) * Θ x + η := by
  obtain ⟨ξ, hξ⟩ := (pinningCondition_satisfiedBy_iff L window tests P).mp hwindow η hη
  let x : X := (ξ 0).1
  let w := rawPinningWindowValue L window tests P ξ
  have hscale (i : Fin (k + 1)) :
      rawPinningScaleDefectValue L window tests i P ξ ≤ w :=
    Finset.le_sup' (f := fun j => rawPinningScaleDefectValue L window tests j P ξ) (Finset.mem_univ i)
  have hw : 0 ≤ w := (add_nonneg (le_max_right _ _) (le_max_right _ _)).trans (hscale 0)
  let d := rawNormValue L P 2 ((fragmentationPositivityGuardTerm L 1).realize P ξ)
  have hd : 0 ≤ d := by dsimp [d]; rw [standard_rawNormValue]; exact norm_nonneg _
  change d + |rawNormValue L P 1 (ξ 0) - 1| + w < η at hξ
  rw [standard_rawNormValue] at hξ
  change d + |‖x‖ - 1| + w < η at hξ
  refine ⟨x, by linarith, fun i => ?_⟩
  have hi := (hscale i).trans_lt (show w < η by linarith [abs_nonneg (‖x‖ - 1)])
  unfold rawPinningScaleDefectValue at hi
  rw [standard_rawModularValue, standard_rawModularValue] at hi
  change max (pinningLower window (tests.scale i) * Θ x - Θ (((tests.scale i).value : ℝ) • x)) 0 +
    max (Θ (((tests.scale i).value : ℝ) • x) - pinningUpper window (tests.scale i) * Θ x) 0 < η at hi
  linarith only [hi, le_max_right (pinningLower window (tests.scale i) * Θ x -
    Θ (((tests.scale i).value : ℝ) • x)) 0, le_max_left (Θ (((tests.scale i).value : ℝ) • x) -
      pinningUpper window (tests.scale i) * Θ x) 0]

private theorem lintegral_rpow_modularMeasure (x : X) {r : ℝ} (hr : 0 < r) :
    (∫⁻ q, ENNReal.ofReal (r ^ p q) ∂(p.modularMeasure μ x : Measure Ω)) =
      p.modular μ (r • x : X).1 := by
  convert p.lintegral_exp_mul_modularMeasure μ x (Real.log r) using 1
  · apply lintegral_congr
    intro q
    rw [Real.rpow_def_of_pos hr, mul_comm]
  · rw [Real.exp_log hr]
    rfl

private theorem realModular_lower_of_half_le_norm (x : X) (hx : 1 / 2 < ‖x‖) :
    ((2 : ℝ) ^ p.upper)⁻¹ ≤ Θ x := by
  have hn : 1 < ‖(2 : ℝ) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hmod : 1 < Θ ((2 : ℝ) • x) :=
    lt_of_not_ge fun h => hn.not_ge ((p.norm_le_one_iff_realModular_le_one μ _).mpr h)
  have hsc := (p.realModular_scaling_on_support μ x
    (c := (2 : ℝ)) (r := p.lower) (s := p.upper) (by norm_num)
    (Eventually.of_forall fun q _ => p.lower_le q)
    (Eventually.of_forall fun q _ => p.le_upper q)).2
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) p.lower_le_upper)] at hsc
  apply (inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos (by norm_num) _)).2
  exact hmod.le.trans hsc

set_option maxHeartbeats 1100000 in
/-- Reciprocal window tests put positive base mass in every neighborhood of
every point in the prescribed compact range. -/
theorem standard_hasEssentialRange_of_models_compactWindow (K : CompactNakanoRange)
    (hpin : Theory.Models (compactWindowTheory L K) P) :
    p.HasEssentialRange μ K.values := by
  intro t ht ε hε
  obtain ⟨a, hat₀, hat⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
  obtain ⟨b, htb, htb₀⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
  let w : PinningInterval K.enclosingInterval :=
    ⟨a, b, by exact_mod_cast hat.trans htb,
      ⟨t, (K.subset_enclosingInterval ht).1, (K.subset_enclosingInterval ht).2, hat, htb⟩⟩
  let γ := ε / 2
  have hγ : 0 < γ := half_pos hε
  have htend : Tendsto (fun j : ℕ => ((2 : ℝ) ^ j) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ)))
  obtain ⟨j, hj⟩ := (htend.eventually_gt_atTop 4).exists
  let r : ℝ := 2 ^ j
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))
  have hrpos := zero_lt_one.trans_le hr
  have hrinv := inv_pos.mpr hrpos
  have hrneg : 4 * r ^ (-γ) < 1 := by
    rw [Real.rpow_neg hrpos.le, ← div_eq_mul_inv]
    exact (div_lt_one (Real.rpow_pos_of_pos hrpos γ)).mpr hj
  obtain ⟨N, tests, hscale, hinv⟩ := exists_reciprocalWindowTests j
  let c := ((2 : ℝ) ^ p.upper)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  let upperPower : ℝ := r ^ (b : ℝ)
  let lowerPower : ℝ := (r⁻¹) ^ (a : ℝ)
  have hU : 0 < upperPower := Real.rpow_pos_of_pos hrpos _
  have hL' : 0 < lowerPower := Real.rpow_pos_of_pos hrinv _
  let η := min (1 / 2 : ℝ) (min (c * upperPower) (c * lowerPower))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (mul_pos hc hU) (mul_pos hc hL'))
  have hηnorm : η ≤ 1 / 2 := min_le_left _ _
  have hηU : η ≤ c * upperPower := (min_le_right _ _).trans (min_le_left _ _)
  have hηL : η ≤ c * lowerPower := (min_le_right _ _).trans (min_le_right _ _)
  have hclause := (models_compactWindowTheory_iff L K P).mp hpin w ⟨t, ht, hat, htb⟩ N 1 tests
  obtain ⟨x, hxnorm, htests⟩ := standard_exists_windowPinning_point p μ L hL w tests hclause hη
  let m := Θ x
  have hcm : c ≤ m := realModular_lower_of_half_le_norm p μ x (by linarith [(abs_lt.mp hxnorm).1])
  have hm : 0 < m := hc.trans_le hcm
  have hforward : Θ (r • x) ≤ 2 * upperPower * m := by
    have h := htests 0
    rw [pinningUpper, hscale] at h
    change Θ (r • x) < max (r ^ (a : ℝ)) upperPower * m + η at h
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hr (hat.trans htb).le)] at h
    nlinarith [mul_le_mul_of_nonneg_right hcm hU.le]
  have hbackward : Θ (r⁻¹ • x) ≤ 2 * lowerPower * m := by
    have h := htests 1
    rw [pinningUpper, hinv] at h
    change Θ (r⁻¹ • x) < max lowerPower ((r⁻¹) ^ (b : ℝ)) * m + η at h
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hrinv
      (inv_le_one_of_one_le₀ hr) (hat.trans htb).le)] at h
    nlinarith [mul_le_mul_of_nonneg_right hcm hL'.le]
  let ν : Measure Ω := p.modularMeasure μ x
  have hnull : ν ≪ μ := withDensity_absolutelyContinuous μ _
  let A := r ^ (-((b : ℝ) + γ))
  let B := r ^ ((a : ℝ) - γ)
  have hA : 0 ≤ A := Real.rpow_nonneg hrpos.le _
  have hB : 0 ≤ B := Real.rpow_nonneg hrpos.le _
  have hAprod : A * upperPower = r ^ (-γ) := by
    dsimp only [A, upperPower]
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  have hBprod : B * lowerPower = r ^ (-γ) := by
    dsimp only [B, lowerPower]
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hrpos]
    congr 1
    ring
  by_contra hn
  have hvnull : μ (p ⁻¹' Metric.ball t ε) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
  have hae : ∀ᵐ q ∂ν, p q ∉ Metric.ball t ε := by
    rw [ae_iff]
    exact hnull (by simpa only [not_not] using hvnull)
  have hbound : ∀ᵐ q ∂ν, (1 : ℝ≥0∞) ≤
      ENNReal.ofReal A * ENNReal.ofReal (r ^ p q) +
        ENNReal.ofReal B * ENNReal.ofReal (r⁻¹ ^ p q) := by
    filter_upwards [hae] with q hq
    have hq' : p q ≤ (a : ℝ) - γ ∨ (b : ℝ) + γ ≤ p q := by
      by_contra hn'
      push Not at hn'
      apply hq
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [γ] at hn'
      exact ⟨by linarith [hn'.1], by linarith [hn'.2]⟩
    rcases hq' with hlo | hhi
    · apply le_add_left
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B]
      rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hrpos, ← Real.rpow_zero r]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    · apply le_add_right
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [A]
      rw [← Real.rpow_add hrpos, ← Real.rpow_zero r]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hmeas (z : ℝ) (hz : 0 < z) : Measurable (fun q => ENNReal.ofReal (z ^ p q)) :=
    ((Real.continuous_const_rpow hz.ne').measurable.comp p.measurable_toFun).ennreal_ofReal
  have hsum := lintegral_mono_ae hbound
  rw [lintegral_const, one_mul, lintegral_add_left ((hmeas r hrpos).const_mul _),
    lintegral_const_mul _ (hmeas r hrpos), lintegral_const_mul _ (hmeas r⁻¹ hrinv),
    lintegral_rpow_modularMeasure p μ x hrpos, lintegral_rpow_modularMeasure p μ x hrinv] at hsum
  have hreal (f : X) : p.modular μ f.1 = ENNReal.ofReal (Θ f) :=
    (ENNReal.ofReal_toReal f.2.ne).symm
  change (p.modularMeasure μ x : Measure Ω) univ ≤ _ at hsum
  rw [p.modularMeasure_univ] at hsum
  rw [hreal, hreal, hreal] at hsum
  have htotal : ENNReal.ofReal m ≤ ENNReal.ofReal (4 * r ^ (-γ) * m) := calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (2 * upperPower * m) +
          ENNReal.ofReal B * ENNReal.ofReal (2 * lowerPower * m) :=
      hsum.trans (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hforward) _)
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal hbackward) _))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      calc
        _ = 2 * (A * upperPower) * m + 2 * (B * lowerPower) * m := by ring
        _ = _ := by rw [hAprod, hBprod]; ring
  exact htotal.not_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hrneg hm))

end
end NakanoLattices
