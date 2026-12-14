import ConditionalKernelsPaper.MovingBase

/-! Moving Bernoulli thresholds over the fixed (q,x)-model in §9. -/
namespace NakanoLattices
open BooleanNakanoSpace ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
local notation "j" => fun f : ℕ → _ => ⨆ k, f k
local notation "lub" => fun _ => isLUB_iSup
local instance movingRelative {C : Type*} [CompleteBooleanAlgebra C] (s : C) :
    CompleteBooleanAlgebra (Iic s) := principalIdealCompleteBooleanAlgebra s

namespace BooleanNakanoSpace
variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ k, f k)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ k, f k) (fun _ => isLUB_iSup)}
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport j lub x.scalar

/-- A named positive anchor computes the intrinsic slice of its components
even in the product itself, without a saturation or cardinality hypothesis. -/
theorem component_slice_of_mem (A : Set X) (a : X) (ha : 0 ≤ a) (haA : a ∈ A)
    (e : Iic (σ a)) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    conditionalSlice A (eventProjection e.1 a) t ht ht' =
      conditionalSliceAtAnchor A a (eventProjection e.1 a)
        ((support_eventProjection _ _).trans_le inf_le_right) t ht ht' := by
  let u := eventProjection e.1 a
  have hu : σ u ≤ σ a := (support_eventProjection _ _).trans_le inf_le_right
  have hu' := (eventProjection_eq_self_iff (parameterSupport A) u).mpr
    (hu.trans (support_le_parameterSupport haA))
  obtain ⟨b,hb,hb₀,hv,_,hs⟩ := conditionalSlice_exists_generatedAnchor A u t ht ht'
  generalize eventProjection (parameterSupport A) u = v at hv hs hu'
  subst v
  have hag := ClosedBanachSublattice.subset_generated A haA
  refine hs.trans (conditionalSliceAtAnchor_eq_of_overlap A b a u hb₀ ha hv hu
    inf_le_left inf_le_right ?_ ?_ ?_ ?_ ?_ t ht ht')
  · have h := supportRatio_cut_eq_support_posPart b a hb₀ 0
    rw [Rat.cast_zero, zero_smul, sub_zero, posPart_of_nonneg ha] at h
    exact (show (supportRatio b a).cut 0 = ⟨σ b ⊓ σ a, inf_le_left⟩ from Subtype.ext h) ▸
      supportRatio_cut_mem_of_mem_generated b hb₀ A hag 0
  · have h := supportRatio_cut_eq_support_posPart a b ha 0
    rw [Rat.cast_zero, zero_smul, sub_zero, posPart_of_nonneg hb₀, inf_comm] at h
    exact (show (supportRatio a b).cut 0 = ⟨σ b ⊓ σ a, inf_le_right⟩ from Subtype.ext h) ▸
      supportRatio_cut_mem_of_mem_generated a ha A hb 0
  · rw [← (parameterRatioAlgebra_restrictions A measurableSet_Icc p.full a hag ha).1,
        ← (parameterRatioAlgebra_restrictions A measurableSet_Icc p.full b hb hb₀).1,
        restrictBooleanSubalgebra_restrict, restrictBooleanSubalgebra_restrict]
  · intro r
    refine ⟨_, supportRatio_cut_mem_of_mem_generated b hb₀ A hag r, Subtype.ext ?_⟩
    simp only [relativeEventRestriction_val, supportRatio, booleanScalarRestrict_cut,
      ← inf_assoc, inf_eq_left.mpr (inf_le_left : σ b ⊓ σ a ≤ σ b)]
  · intro r
    refine ⟨(conditionalScaleSupportExponent b).cut r,
      subset_booleanSigmaClosure (Or.inl (mem_range_self r)), Subtype.ext ?_⟩
    simp only [relativeEventRestriction_val, conditionalScaleSupportExponent, booleanScalarRestrict_cut,
      ← inf_assoc, inf_eq_left.mpr (inf_le_left : σ b ⊓ σ a ≤ σ b)]

end BooleanNakanoSpace

namespace WeightedProduct
variable (K : CompactNakanoRange)
local instance movingEvents : CompleteBooleanAlgebra (Events K) := coordinateModelBooleanAlgebra (original K)
local instance movingBoolean : BooleanAlgebra (Events K) := (movingEvents K).toBooleanAlgebra
local instance movingLattice : CompleteLattice (Events K) := (movingEvents K).toCompleteLattice
local notation "X" => LatticeSpace K
local notation "A" => qxModel K
local notation "u" => a K
local notation "γ" => (coordinates K).γ
local notation "supp" => booleanScalarSupport (coordinateModelCountableSup (original K))
  (coordinateModelCountableSup_isLUB (original K)) (u).scalar
local notation "H" => supportRatioAlgebra A u
local notation "hH" => supportRatioAlgebra_countablyClosed A u
local notation "ν" => conditionalScaleSupportMeasure u
local notation "hν" => conditionalScaleSupportMeasure_finite u

/-- The event y ≤ α. Clipping the parameter gives a monotone family on ℝ. -/
def threshold (α : ℝ) : Iic supp :=
  yEvent γ (Set.projIcc 0 1 (show (0:ℝ) ≤ 1 by norm_num) α)

theorem threshold_mono : Monotone (threshold K) := by
  intro α β h
  exact coordinateValue_mono j lub (γ) (measurable_snd measurableSet_Iic)
    (measurable_snd measurableSet_Iic)
    (preimage_mono (Iic_subset_Iic.mpr (Set.monotone_projIcc (zero_le_one : (0:ℝ) ≤ 1) h)))

def w (α : ℝ) : X := eventProjection (threshold K α).1 u

/-- On the interval of thresholds from the paper this is exactly
the vector (2x)^(1/q) times the indicator of y ≤ α. -/
theorem threshold_vector (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    (w K α).scalar = (coordinateModelScalar (original K)
      ({z : Space K | (z.2 : ℝ) ≤ α}.indicator (anchor K))
      ((measurable_anchor K).indicator
        ((measurable_subtype_coe.comp measurable_snd) measurableSet_Iic))).toRational := by
  let D := {z : Space K | (z.2 : ℝ) ≤ α}
  have hD : MeasurableSet D := (measurable_subtype_coe.comp measurable_snd) measurableSet_Iic
  unfold w threshold
  rw [Set.projIcc_of_mem _ ⟨hα.1.le,hα.2.le⟩]
  change (eventProjection (supp ⊓ (canonicalCoordinate (original K)).value D hD) u).scalar = _
  rw [anchor_full_support, top_inf_eq, scalar_eventProjection]
  exact booleanScalarOnEvent_coordinate (hcSup := coordinateModelCountableSup_isLUB (original K))
    (canonicalCoordinate (original K)) D hD (anchor K) (measurable_anchor K)

theorem threshold_uniform (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∀ d ∈ H, (ν).mass (d ⊓ threshold K α) = ENNReal.ofReal α * (ν).mass d := by
  intro d hd
  rw [qx_conditioning] at hd
  unfold threshold
  rw [Set.projIcc_of_mem _ ⟨hα.1.le,hα.2.le⟩]
  exact y_factor _ (ξ := tilted) (coordinates K).law _ d hd

local notation "Pr" => booleanEventProbability ν hν H hH
local notation "constS" => booleanScalarConst (fun f : ℕ → Iic supp => ⨆ k, f k) lub

/-- Under the tilted law, wα/a is the indicator of y ≤ α. -/
theorem threshold_ratio (α : ℝ) :
    supportRatio u (w K α) = booleanScalarIndicator j lub (threshold K α) :=
  supportRatio_anchorComponent u (threshold K α)

theorem threshold_probability (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    Pr (threshold K α) = constS α :=
  paper_constant_probability ν hν H hH _ hα.1.le hα.2.le (threshold_uniform K α hα)

/-- The lower CDF at zero counts precisely the complement of the moving event. -/
theorem threshold_mass_zero (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    booleanConditionalCDF ν hν H hH (supportRatio u (w K α)) 0 = constS (1-α) := by
  rw [threshold_ratio, ← Rat.cast_zero (α := ℝ), booleanConditionalCDF_eq_closedCut,
    booleanScalarIndicator_cut]
  norm_num
  apply paper_constant_probability ν hν H hH _ (by linarith [hα.2]) (by linarith [hα.1])
  intro d hd
  let b := threshold K α
  have hfin : (ν).mass (d ⊓ b) ≠ ∞ :=
    ne_top_of_le_ne_top (hν) (booleanMeasureMass_mono j lub (ν) le_top)
  have hdis : Disjoint (d ⊓ b) (d ⊓ bᶜ) :=
    disjoint_compl_right.mono inf_le_right inf_le_right
  apply (ENNReal.add_right_inj hfin).mp
  rw [← booleanMeasureMass_sup_of_disjoint j lub (ν) hdis, sup_inf_inf_compl,
      threshold_uniform K α hα d hd, ← add_mul,
      ← ENNReal.ofReal_add hα.1.le (by linarith [hα.2]), add_sub_cancel,
      ENNReal.ofReal_one, one_mul]

def quantileValue (α z : ℝ) : ℝ := if 1-α < z then 1 else 0

/-- The value at the break point is zero, as required for the lower quantile. -/
theorem threshold_quantile (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    booleanConditionalLowerQuantile ν hν H hH (supportRatio u (w K α)) z hz hz' =
      constS (quantileValue α z) := by
  rw [threshold_ratio, paper_indicator_quantile ν hν H hH _ (threshold_probability K α hα)]
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanScalarIndicator_cut, booleanScalarConst_cut]
  have h₁ : ((r : ℝ) < 1) ↔ r < 1 := by norm_cast
  simp only [quantileValue, show 1-z < α ↔ 1-α < z by constructor <;> intro h <;> linarith]
  by_cases h : 1-α < z
  · simp only [if_pos h, h₁]
    split_ifs <;> first | rfl | linarith
  · simp only [if_neg h, Rat.cast_lt_zero]
    split_ifs <;> rfl

/-- The same scalar quantile gives a continuous integrated power for every
exponent q in the range, including q = 1. -/
theorem threshold_integral (q : K.values) (t : ℝ) :
    let F := fun α : ℝ => ∫ z in Ioc 0 t, (quantileValue α z) ^ (q:ℝ)
    (∀ α ∈ Ioo (0:ℝ) 1, F α = max (t-1+α) 0) ∧ ContinuousOn F (Ioo (0:ℝ) 1) := by
  intro F
  have h (α : ℝ) (hα : α ∈ Ioo (0:ℝ) 1) : F α = max (t-1+α) 0 :=
    (paper_integrated_quantile hα.2.le (K.one_le q.2)).1
  exact ⟨h, (show Continuous (fun α : ℝ => max (t-1+α) 0) by fun_prop).continuousOn.congr
    (fun α hα => h α hα)⟩

theorem anchor_norm : ‖a K‖ = 1 := by
  have h : cutModular (a K) = 1 := anchor_modular K
  have hn := (norm_le_one_iff_modular_le_one (a K)).mpr h.le
  have hm := (booleanNakanoLuxemburgGauge_modular_bounds
    (coordinateModelCountableSup (original K)) (coordinateModelCountableSup_isLUB (original K))
    (coordinateModelMeasureData (original K)) (exponent K).scalar
    (exponent K).one_le_lower (exponent K).lower_le_upper (exponent K).full
    (a K).scalar (a K).finite_modular).2
  rw [← norm_eq_gauge (a K)] at hm
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖a K‖ :=
    h.ge.trans (hm.trans (ENNReal.ofReal_le_ofReal (max_le
      (Real.rpow_le_self_of_le_one (norm_nonneg _) hn (exponent K).one_le_lower)
      (Real.rpow_le_self_of_le_one (norm_nonneg _) hn
        ((exponent K).one_le_lower.trans (exponent K).lower_le_upper)))))
  exact le_antisymm hn (by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle)

variable (t : ℝ) (ht : 0 < t) (ht' : t < 1)
local notation "S" => fun f : X => conditionalSlice A f t ht ht'

/-- The three identities in the display in §9, with the distance of the
two slices computed in the original norm. -/
theorem threshold_jump (ε : ℝ) (hε : 0 < ε) (hε' : ε < t) :
    S (w K (1-t)) = 0 ∧ S (w K (1-t+ε)) = u ∧
    cutModular (w K (1-t+ε) - w K (1-t)) = ENNReal.ofReal ε ∧
    dist (S (w K (1-t+ε))) (S (w K (1-t))) = 1 := by
  have h := paper_slice_jump A u (anchor_modular K) t ε ht ht' hε hε'
    _ _ (threshold_mono K (by linarith : 1-t ≤ 1-t+ε))
    (threshold_uniform K _ ⟨by linarith, by linarith⟩)
    (threshold_uniform K _ ⟨by linarith, by linarith⟩)
  have hs := component_slice_of_mem A u (a_nonneg K) (anchor_mem_qx K)
  unfold w
  simp only [hs, h.1, h.2.1, h.2.2, dist_zero_right, anchor_norm, and_self]

include ht ht' in
theorem threshold_limit :
    Tendsto (fun ε : ℝ => w K (1-t+ε)) (𝓝[>] 0) (𝓝 (w K (1-t))) :=
  paper_threshold_limit A u (anchor_modular K) t ht ht' (threshold K)
    (threshold_mono K) (threshold_uniform K)

/-- Discontinuity for the actual slice map over the fixed elementary model. -/
theorem threshold_discontinuous :
    ¬ ContinuousWithinAt S (Metric.closedBall 0 1) (w K (1-t)) :=
  paper_slice_discontinuousWithin A u (anchor_modular K) (anchor_norm K) t ht ht'
    (threshold K) (threshold_mono K) (threshold_uniform K) S
    (fun e => component_slice_of_mem A u (a_nonneg K) (anchor_mem_qx K) e t ht ht')

/-- Failure of the necessary uniform continuity condition of Ben Yaacov,
Lemma 1.7, already for the unit-ball sort over this one model. -/
theorem threshold_not_uniform :
    ¬ UniformContinuous (fun f : Nakano.ContinuousLogic.ClosedBall X 1 => S f.1) := by
  intro hc
  have hu : UniformContinuousOn S (Metric.closedBall (0 : X) 1) := by
    rw [show Metric.closedBall (0 : X) 1 =
        {x : X | ‖x‖ ≤ ((1 : Nakano.ContinuousLogic.BallRadius) : ℕ)} by
          ext x; simp [Metric.mem_closedBall], uniformContinuousOn_iff_restrict]
    exact hc
  apply threshold_discontinuous K t ht ht'
  apply hu.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_eventProjection_le _ u).trans (anchor_norm K).le

end WeightedProduct
end
end NakanoLattices
