import Axioms2.ModelPinningWitnesses
import NakanoLattices.Reconstruction.ModelOrderProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Reciprocal-scale window tests on the original product of principal-band algebras. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic Filter MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal

noncomputable section

/-- A lower bound on the integrand over an event gives an upper bound on its mass. -/
private theorem measure_le_of_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {D : Set X} (hD : MeasurableSet D) {g : X → ℝ} (hg : Measurable g)
    {c M : ℝ} (hc : 0 ≤ c) (hDlower : ∀ z ∈ D, 1 ≤ c * g z)
    (hM : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal M) : μ D ≤ ENNReal.ofReal (c * M) := by
  calc
    μ D = ∫⁻ z, D.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
      rw [lintegral_indicator_const hD, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal c * ENNReal.ofReal (g z) ∂μ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]
        change 1 ≤ ENNReal.ofReal c * ENNReal.ofReal (g z)
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hDlower z hz)
      · rw [indicator_of_notMem hz]
        exact zero_le _
    _ = ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
      lintegral_const_mul _ hg.ennreal_ofReal
    _ ≤ ENNReal.ofReal (c * M) := by
      rw [ENNReal.ofReal_mul hc]
      exact mul_le_mul_right hM _

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "J" => Icc I.lower I.upper

attribute [local instance] modelOrderProductBandAlgebra

set_option maxHeartbeats 600000 in
/-- The two reciprocal upper tests give a weighted law of positive mass on
every prescribed neighborhood. -/
theorem modelOrderProductExponentLaw_pos_of_windowPinning (C : PrincipalBandCover E)
    {S : Set ℝ} (hSI : S ⊆ J)
    (hpin : ∀ (w : PinningInterval I),
      (∃ t ∈ S, (w.lower : ℝ) < t ∧ t < (w.upper : ℝ)) →
      ∀ (N : BallRadius) (m : ℕ) (tests : WindowTestFamily N m),
        (pinningCondition L w tests).SatisfiedBy M.toPrestructure)
    {t : ℝ} (ht : t ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, 0 < modelOrderProductExponentLaw hM C x (Subtype.val ⁻¹' Metric.ball t ε) := by
  obtain ⟨a, hat₀, hat⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
  obtain ⟨b, htb, htb₀⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
  let w : PinningInterval I :=
    ⟨a, b, by exact_mod_cast hat.trans htb, ⟨t, (hSI ht).1, (hSI ht).2, hat, htb⟩⟩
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
  let c := min ((1 / 2 : ℝ) ^ I.lower) ((1 / 2 : ℝ) ^ I.upper)
  have hc : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  let upperPower : ℝ := ρ ^ (b : ℝ)
  let lowerPower : ℝ := (ρ⁻¹) ^ (a : ℝ)
  have hU : 0 < upperPower := Real.rpow_pos_of_pos hρpos _
  have hL : 0 < lowerPower := Real.rpow_pos_of_pos hρinv _
  let η := min (1 / 2 : ℝ) (min (c * upperPower) (c * lowerPower))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (mul_pos hc hU) (mul_pos hc hL))
  have hηnorm : η ≤ 1 / 2 := min_le_left _ _
  have hηU : η ≤ c * upperPower := (min_le_right _ _).trans (min_le_left _ _)
  have hηL : η ≤ c * lowerPower := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x, hxnorm, htests⟩ := model_exists_windowPinning_point_of_satisfied hM w tests
    (hpin w ⟨t, ht, hat, htb⟩ N 1 tests) hη
  let m := modelModular hM x
  have hcm : c ≤ m := modelModular_threshold hM (1 / 2) (by norm_num) x (by
    linarith [(abs_lt.mp hxnorm).1])
  have hm : 0 < m := hc.trans_le hcm
  have hforward : modelModular hM (ρ • x) ≤ 2 * upperPower * m := by
    have h := htests 0
    rw [pinningUpper, hscale] at h
    change modelModular hM (ρ • x) < max (ρ ^ (a : ℝ)) upperPower * m + η at h
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hρ (hat.trans htb).le)] at h
    nlinarith [mul_le_mul_of_nonneg_right hcm hU.le]
  have hbackward : modelModular hM (ρ⁻¹ • x) ≤ 2 * lowerPower * m := by
    have h := htests 1
    rw [pinningUpper, hinv] at h
    change modelModular hM (ρ⁻¹ • x) < max lowerPower ((ρ⁻¹) ^ (b : ℝ)) * m + η at h
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hρinv
      (inv_le_one_of_one_le₀ hρ) (hat.trans htb).le)] at h
    nlinarith [mul_le_mul_of_nonneg_right hcm hL.le]
  let σ := modelOrderProductExponentLaw hM C x
  let upper : Set J := Subtype.val ⁻¹' Ici ((b : ℝ) + γ)
  let lower : Set J := Subtype.val ⁻¹' Iic ((a : ℝ) - γ)
  let upperFactor := ρ ^ (-((b : ℝ) + γ))
  let lowerFactor := ρ ^ ((a : ℝ) - γ)
  have hupperFactor : upperFactor * upperPower = ρ ^ (-γ) := by
    dsimp only [upperFactor, upperPower]
    rw [← Real.rpow_add hρpos]
    congr 1
    ring
  have hlowerFactor : lowerFactor * lowerPower = ρ ^ (-γ) := by
    dsimp only [lowerFactor, lowerPower]
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hρpos]
    congr 1
    ring
  have hupper : σ upper ≤ ENNReal.ofReal (2 * ρ ^ (-γ) * m) := by
    calc
      _ ≤ ENNReal.ofReal (upperFactor * (2 * upperPower * m)) := by
        refine measure_le_of_moment σ (measurableSet_Ici.preimage measurable_subtype_coe)
          ((Real.continuous_const_rpow hρpos.ne').measurable.comp measurable_subtype_coe)
          (Real.rpow_nonneg hρpos.le _) ?_ ?_
        · intro q hq
          change (b : ℝ) + γ ≤ (q : ℝ) at hq
          change 1 ≤ ρ ^ (-((b : ℝ) + γ)) * ρ ^ (q : ℝ)
          rw [← Real.rpow_add hρpos, ← Real.rpow_zero ρ]
          exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
        · exact (modelOrderProduct_scaling_lintegral hM C x hρpos).le.trans
            (ENNReal.ofReal_le_ofReal hforward)
      _ = _ := by congr 1; rw [← hupperFactor]; ring
  have hlower : σ lower ≤ ENNReal.ofReal (2 * ρ ^ (-γ) * m) := by
    calc
      _ ≤ ENNReal.ofReal (lowerFactor * (2 * lowerPower * m)) := by
        refine measure_le_of_moment σ (measurableSet_Iic.preimage measurable_subtype_coe)
          ((Real.continuous_const_rpow hρinv.ne').measurable.comp measurable_subtype_coe)
          (Real.rpow_nonneg hρpos.le _) ?_ ?_
        · intro q hq
          change (q : ℝ) ≤ (a : ℝ) - γ at hq
          change 1 ≤ ρ ^ ((a : ℝ) - γ) * (ρ⁻¹) ^ (q : ℝ)
          rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hρpos, ← Real.rpow_zero ρ]
          exact Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
        · exact (modelOrderProduct_scaling_lintegral hM C x hρinv).le.trans
            (ENNReal.ofReal_le_ofReal hbackward)
      _ = _ := by congr 1; rw [← hlowerFactor]; ring
  let V : Set J := Subtype.val ⁻¹' Metric.ball t ε
  have hV : MeasurableSet V := measurableSet_ball.preimage measurable_subtype_coe
  have hcover : Vᶜ ⊆ lower ∪ upper := by
    intro q hq
    by_contra hnot
    change ¬ ((q : ℝ) ≤ (a : ℝ) - γ ∨ (b : ℝ) + γ ≤ (q : ℝ)) at hnot
    push Not at hnot
    apply hq
    change (q : ℝ) ∈ Metric.ball t ε
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hlo, hhi⟩ := hnot
    dsimp only [γ] at hlo hhi
    constructor <;> linarith
  refine ⟨x, pos_iff_ne_zero.mpr ?_⟩
  intro hVzero
  change σ V = 0 at hVzero
  have htotal : σ Vᶜ = ENNReal.ofReal m := by
    rw [measure_compl hV (by simp [hVzero]), hVzero, tsub_zero, modelOrderProductExponentLaw_mass]
  have hsum : σ Vᶜ ≤ ENNReal.ofReal (4 * ρ ^ (-γ) * m) := calc
    _ ≤ σ (lower ∪ upper) := measure_mono hcover
    _ ≤ σ lower + σ upper := measure_union_le _ _
    _ ≤ _ := by
      refine (add_le_add hlower hupper).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
  rw [htotal] at hsum
  exact hsum.not_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hρneg hm))

/-- Every neighborhood of a pinned exponent has nonzero Boolean value on the original product. -/
theorem modelOrderProductExponent_ne_bot_of_windowPinning (C : PrincipalBandCover E)
    {S : Set ℝ} (hSI : S ⊆ J)
    (hpin : ∀ (w : PinningInterval I),
      (∃ t ∈ S, (w.lower : ℝ) < t ∧ t < (w.upper : ℝ)) →
      ∀ (N : BallRadius) (m : ℕ) (tests : WindowTestFamily N m),
        (pinningCondition L w tests).SatisfiedBy M.toPrestructure)
    {t : ℝ} (ht : t ∈ S) {ε : ℝ} (hε : 0 < ε) :
    modelOrderProductExponentValue hM C (Metric.ball t ε) measurableSet_ball ≠ ⊥ := by
  obtain ⟨x, hpos⟩ := modelOrderProductExponentLaw_pos_of_windowPinning hM C hSI hpin ht hε
  exact fun hzero => hpos.ne' (modelOrderProductExponentLaw_preimage_eq_zero hM C x measurableSet_ball hzero)

end
end NakanoLattices
