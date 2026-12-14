import NakanoLattices.CanonicalBases.NormalizedLebesgueQuantiles
import NakanoLattices.Nondividing.FiniteTupleCriterion
import NakanoLattices.ParameterBands.BandProjectionTransport
import NakanoLattices.ParameterBands.RelativeProductComponents
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The weighted components in §5 and the moving Bernoulli threshold in §9. -/
namespace NakanoLattices
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

theorem paper_weighted_threshold :
    (∫ x : ℝ in (0 : ℝ)..1, 2*x) = 1 ∧
    (∫ x : ℝ in (0 : ℝ)..1 / Real.sqrt 2, 2*x) = 1/2 ∧
    (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_id, div_pow, hs]
    norm_num
  · exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [Real.sqrt_nonneg 2])

/-- Integrated powered lower quantile of the two-point law. -/
theorem paper_integrated_quantile {α t p : ℝ} (hα : α ≤ 1) (hp : 1 ≤ p) :
    (∫ z in Ioc 0 t, (if 1-α < z then (1:ℝ) else 0) ^ p) = max (t - 1 + α) 0 ∧
    Continuous (fun a : ℝ => max (t - 1 + a) 0) := by
  refine ⟨?_, by fun_prop⟩
  have he : (fun z : ℝ => (if 1-α < z then (1:ℝ) else 0) ^ p) =
      (Ioi (1-α)).indicator (fun _ => (1:ℝ)) := by
    ext z
    by_cases h : 1-α < z
    · simp [h]
    · simp [h, Real.zero_rpow (show p ≠ 0 by linarith)]
  have hi : Ioc 0 t ∩ Ioi (1-α) = Ioc (1-α) t := by
    ext z
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩
  rw [he, setIntegral_indicator measurableSet_Ioi, hi, setIntegral_const,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal', smul_eq_mul, mul_one]
  ring_nf

section
variable {C : Type*} [CompleteBooleanAlgebra C]
local notation "j" => fun a : ℕ → _ => ⨆ n, a n
local notation "hj" => fun _ => isLUB_iSup

theorem paper_constant_probability (μ : BooleanSigmaMeasureData C j) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed j H) (c : C)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ∀ d ∈ H, μ.mass (d ⊓ c) = ENNReal.ofReal r * μ.mass d) :
    booleanEventProbability μ hμ H hH c = booleanScalarConst j hj r := by
  have hp := booleanEventProbability_spec μ hμ H hH c
  let β := booleanScalarEvaluation j hj (booleanScalarConst (C := C) j hj r)
  have hb : BooleanScalarBoundedBy 1 (booleanScalarConst (C := C) j hj r) := by
    rw [booleanScalarConst_coordinate j hj β]
    exact coordinate_boundedBy_of_pointwise β _ measurable_const 1 (fun _ => by
      simpa [abs_of_nonneg hr] using hr')
  refine booleanConditionalExpectation_unique μ hμ hp.1 hb hp.2 ⟨?_, ?_⟩
  · intro q
    rw [booleanScalarConst_cut]
    split_ifs
    · exact H.top_mem
    · exact H.bot_mem
  · intro d hd
    refine Eq.trans ?_ (hp.2.2 d hd)
    rw [booleanEventProbability_eventIntegral μ hμ H hH c d hd,
      booleanSignedEventIntegral_const μ hμ, h d hd, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]

theorem paper_indicator_quantile (μ : BooleanSigmaMeasureData C j) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed j H) (c : C)
    {r : ℝ} (h : booleanEventProbability μ hμ H hH c = booleanScalarConst j hj r)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    booleanConditionalLowerQuantile μ hμ H hH (booleanScalarIndicator j hj c) t ht ht' =
      booleanScalarIndicator j hj (if 1-t < r then (⊤ : C) else ⊥) := by
  rw [booleanConditionalLowerQuantile_indicator, h]
  congr 1
  simpa using booleanScalarReal_cut_eq_iSup_levels (booleanScalarConst j hj r)
    (fun _ : Unit => (⊤ : C)) (fun _ => r) (fun q => by simp [booleanScalarConst_cut]) (1-t)
end

namespace BooleanNakanoSpace
universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "Θ" => cutModular (m := μ) (p := p)
local instance paperSliceIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable (A : Set (BooleanNakanoSpace μ p)) (a : BooleanNakanoSpace μ p)

private theorem component_support (b : Iic (σ a.scalar)) : σ (eventProjection b.1 a).scalar ≤ σ a.scalar := by
  exact (support_eventProjection b.1 a).trans_le inf_le_right

theorem paper_bernoulli_slice (b : Iic (σ a.scalar)) {r : ℝ}
    (h : booleanEventProbability (conditionalScaleSupportMeasure a)
      (conditionalScaleSupportMeasure_finite a) (supportRatioAlgebra A a)
      (supportRatioAlgebra_countablyClosed A a) b = booleanScalarConst (fun f : ℕ → Iic (σ a.scalar) => ⨆ n, f n) (fun _ => isLUB_iSup) r)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    conditionalSliceAtAnchor A a (eventProjection b.1 a) (component_support a b) t ht ht' =
      if 1-t < r then a else 0 := by
  let d : Iic (σ a.scalar) := if 1-t < r then ⊤ else ⊥
  have he : conditionalSliceAtAnchor A a (eventProjection b.1 a) (component_support a b) t ht ht' =
      eventProjection d.1 a := by
    have hx := conditionalSliceAtAnchor_support_le A a _ (component_support a b) t ht ht'
    rw [← (eventProjection_eq_self_iff _ _).mpr hx,
      ← (eventProjection_eq_self_iff _ _).mpr (component_support a d)]
    apply principalProjection_eq_of_supportRatio_eq a
    rw [conditionalSliceAtAnchor_ratio, supportRatio_anchorComponent, supportRatio_anchorComponent]
    exact paper_indicator_quantile _ _ _ _ b h t ht ht'
  rw [he]
  unfold d
  split_ifs
  · exact (eventProjection_eq_self_iff _ _).mpr le_rfl
  · exact eventProjection_eq_zero_iff.mpr (bot_inf_eq _)

local notation "ν" => conditionalScaleSupportMeasure a
local notation "H" => supportRatioAlgebra A a
local notation "S" => fun b : Iic (σ a.scalar) => conditionalSliceAtAnchor A a
  (eventProjection b.1 a) (component_support a b)
local notation "uniformAt" => fun (b : Iic (σ a.scalar)) (r : ℝ) =>
  ∀ d ∈ H, (ν).mass (d ⊓ b) = ENNReal.ofReal r * (ν).mass d

/-- Two nested events at the critical level and just above it. The hypothesis
on their intersections is precisely uniformity relative to the fixed base. -/
theorem paper_slice_jump (ha : Θ a = 1) (t ε : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hε : 0 < ε) (hε' : ε < t)
    (b c : Iic (σ a.scalar)) (hle : b ≤ c)
    (hb : uniformAt b (1-t)) (hc : uniformAt c (1-t+ε)) :
    S b t ht ht' = 0 ∧ S c t ht ht' = a ∧
    Θ (eventProjection c.1 a - eventProjection b.1 a) = ENNReal.ofReal ε := by
  have hP := paper_constant_probability (ν) (conditionalScaleSupportMeasure_finite a)
    (H) (supportRatioAlgebra_countablyClosed A a)
  have h₁ := paper_bernoulli_slice A a b (r := 1-t)
    (hP b (by linarith) (by linarith) hb) t ht ht'
  have h₂ := paper_bernoulli_slice A a c (r := 1-t+ε)
    (hP c (by linarith) (by linarith) hc) t ht ht'
  rw [if_neg (lt_irrefl _)] at h₁
  rw [if_pos (by linarith : 1-t < 1-t+ε)] at h₂
  refine ⟨h₁,h₂,?_⟩
  have htν : (ν).mass ⊤ = 1 := (weightOn_mass_support a).trans ha
  have mb := hb ⊤ (H).top_mem
  have mc := hc ⊤ (H).top_mem
  rw [top_inf_eq, htν, mul_one] at mb mc
  let d : Iic (σ a.scalar) := ⟨c.1 ⊓ b.1ᶜ, inf_le_left.trans c.2⟩
  have hd : Disjoint b d := by
    rw [disjoint_iff]
    apply Subtype.ext
    exact disjoint_iff.mp (disjoint_compl_right.mono_right inf_le_right)
  have hs : b ⊔ d = c := by
    apply Subtype.ext
    change b.1 ⊔ c.1 ⊓ b.1ᶜ = c.1
    rw [← sdiff_eq, sup_sdiff_cancel_right (show b.1 ≤ c.1 from hle)]
  rw [eventProjection_sub_of_le (show b.1 ≤ c.1 from hle) a]
  have hm : Θ (eventProjection d.1 a) = (ν).mass d := modular_eventProjection a d.1
  rw [hm]
  have hsum := booleanMeasureMass_sup_of_disjoint joins joinLUB (ν) hd
  rw [hs, mb, mc, ENNReal.ofReal_add (by linarith) hε.le] at hsum
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum.symm

local notation "w[" E "," r "]" => eventProjection (E (r : ℝ)).1 a

/-- Norm convergence as the threshold approaches the critical value from above. -/
theorem paper_threshold_limit (ha : Θ a = 1) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (E : ℝ → Iic (σ a.scalar)) (hE : Monotone E)
    (hunif : ∀ r ∈ Ioo (0 : ℝ) 1, uniformAt (E r) r) :
    Tendsto (fun ε : ℝ => w[E,1-t+ε]) (𝓝[>] 0) (𝓝 (w[E,1-t])) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro ε hε
  have hlim := hε.mono_right nhdsWithin_le_nhds
  have hm : Tendsto (fun k => ENNReal.ofReal (ε k)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply norm_tendsto_zero_of_cutModular_tendsto_zero
  apply hm.congr'
  filter_upwards [hε.eventually eventually_mem_nhdsWithin, hlim.eventually (gt_mem_nhds ht)] with k hk hk'
  have hp : 0 < ε k := hk
  exact (paper_slice_jump A a ha t (ε k) ht ht' hp hk' _ _ (hE (by linarith))
    (hunif _ ⟨by linarith, by linarith⟩) (hunif _ ⟨by linarith, by linarith⟩)).2.2.symm

/-- The discontinuity is already visible inside the unit ball, the sort
on which a uniform canonical base coordinate would have to be continuous. -/
theorem paper_slice_discontinuousWithin (ha : Θ a = 1) (hn : ‖a‖ = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (E : ℝ → Iic (σ a.scalar)) (hE : Monotone E)
    (hunif : ∀ r ∈ Ioo (0 : ℝ) 1, uniformAt (E r) r)
    (T : BooleanNakanoSpace μ p → BooleanNakanoSpace μ p)
    (hT : ∀ b : Iic (σ a.scalar), T (eventProjection b.1 a) = S b t ht ht') :
    ¬ ContinuousWithinAt T (Metric.closedBall 0 1) (w[E,1-t]) := by
  intro h
  have hw := paper_threshold_limit A a ha t ht ht' E hE hunif
  have hball : ∀ᶠ ε : ℝ in 𝓝[>] 0, w[E,1-t+ε] ∈ Metric.closedBall (0 : BooleanNakanoSpace μ p) 1 :=
    Eventually.of_forall fun _ => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_eventProjection_le _ a).trans hn.le
  have hdist := tendsto_iff_norm_sub_tendsto_zero.mp
    (h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw,hball⟩))
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (hdist.congr' (by
    filter_upwards [eventually_mem_nhdsWithin,
      (gt_mem_nhds ht : Iio t ∈ 𝓝 (0:ℝ)) |> nhdsWithin_le_nhds] with ε hε hε'
    have hp : 0 < ε := hε
    obtain ⟨hb,hc,_⟩ := paper_slice_jump A a ha t ε ht ht' hp hε' _ _ (hE (by linarith))
      (hunif _ ⟨by linarith, by linarith⟩) (hunif _ ⟨by linarith, by linarith⟩)
    simp only [Function.comp_apply, hT, hb, hc, sub_zero, hn]))
  exact one_ne_zero he

/-- On a fixed conditioning algebra carrying a conditional uniform coordinate,
no continuous map can agree with this slice even just on anchor components. -/
theorem paper_slice_discontinuous (ha : Θ a = 1) (hn : ‖a‖ = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (E : ℝ → Iic (σ a.scalar)) (hE : Monotone E)
    (hunif : ∀ r ∈ Ioo (0 : ℝ) 1, uniformAt (E r) r)
    (T : BooleanNakanoSpace μ p → BooleanNakanoSpace μ p)
    (hT : ∀ b : Iic (σ a.scalar), T (eventProjection b.1 a) = S b t ht ht') :
    ¬ ContinuousAt T (eventProjection (E (1-t)).1 a) := by
  exact fun h => paper_slice_discontinuousWithin A a ha hn t ht ht' E hE hunif T hT h.continuousWithinAt

end BooleanNakanoSpace
end
end NakanoLattices
