import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Lower quantiles of scalar probability laws and kernels. -/

namespace ConditionalKernelsNondividing.RealLevel

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-- Real probabilities strictly between zero and one. -/
abbrev QuantileLevel := ↥(Ioo (0 : ℝ) 1)

/-- The lower quantile is the first point at which the CDF reaches the level. -/
noncomputable def lowerQuantile (t : QuantileLevel) (η : Measure ℝ) : ℝ :=
  sInf {x | (t.val : ℝ) ≤ cdf η x}

private theorem quantileLevel_pos (t : QuantileLevel) : 0 < (t.val : ℝ) := by exact_mod_cast t.2.1

private theorem quantileLevel_lt_one (t : QuantileLevel) : (t.val : ℝ) < 1 := by exact_mod_cast t.2.2

theorem lowerQuantile_le_iff_cdf (t : QuantileLevel) (η : Measure ℝ) (x : ℝ) :
    lowerQuantile t η ≤ x ↔ (t.val : ℝ) ≤ cdf η x := by
  let S : Set ℝ := {y | (t.val : ℝ) ≤ cdf η y}
  obtain ⟨l, hl⟩ := ((tendsto_cdf_atBot η).eventually_lt_const (quantileLevel_pos t)).exists
  have hbounded : BddBelow S := ⟨l, fun y hy => le_of_not_gt fun h =>
    (not_le_of_gt hl) ((show (t.val : ℝ) ≤ cdf η y from hy).trans (monotone_cdf η h.le))⟩
  obtain ⟨r, hr⟩ := ((tendsto_cdf_atTop η).eventually_const_lt (quantileLevel_lt_one t)).exists
  have hnonempty : S.Nonempty := ⟨r, hr.le⟩
  constructor
  · intro hx
    by_contra! h
    have hright : Tendsto (fun y => cdf η y) (𝓝[>] x) (𝓝 (cdf η x)) :=
      ((cdf η).right_continuous x).mono Ioi_subset_Ici_self
    have hmem : ∀ᶠ y in 𝓝[>] x, y ∈ Ioi x := self_mem_nhdsWithin
    obtain ⟨y, hy, hyt⟩ := (hmem.and (hright.eventually_lt_const h)).exists
    have hyInf : y ≤ sInf S := le_csInf hnonempty fun z hz => le_of_not_gt fun hyz =>
      (not_le_of_gt hyt) ((show (t.val : ℝ) ≤ cdf η z from hz).trans (monotone_cdf η hyz.le))
    exact (not_lt_of_ge (hyInf.trans hx)) hy
  · exact fun hx => csInf_le hbounded hx

theorem lowerQuantile_le_iff (t : QuantileLevel) (η : Measure ℝ) [IsProbabilityMeasure η] (x : ℝ) :
    lowerQuantile t η ≤ x ↔ ENNReal.ofReal (t.val : ℝ) ≤ η (Iic x) := by
  rw [lowerQuantile_le_iff_cdf, ← ofReal_cdf η x, ENNReal.ofReal_le_ofReal_iff (cdf_nonneg η x)]

/-- Quantiles of a scalar Markov kernel are measurable in the kernel's base algebra. -/
theorem measurable_lowerQuantile_kernel {Ω : Type*} [MeasurableSpace Ω]
    (t : QuantileLevel) (K : Kernel Ω ℝ) [IsMarkovKernel K] :
    Measurable (fun ω => lowerQuantile t (K ω)) := by
  apply measurable_of_Iic
  intro x
  have hcut : (fun ω => lowerQuantile t (K ω)) ⁻¹' Iic x =
      {ω | ENNReal.ofReal (t.val : ℝ) ≤ K ω (Iic x)} :=
    Set.ext fun ω => lowerQuantile_le_iff t (K ω) x
  rw [hcut]
  exact measurableSet_le measurable_const (K.measurable_coe measurableSet_Iic)

/-- Positive linear rescaling changes the quantile by the same factor. -/
theorem lowerQuantile_map_mul (t : QuantileLevel) (η : Measure ℝ) [IsProbabilityMeasure η]
    {c : ℝ} (hc : 0 < c) :
    lowerQuantile t (η.map (fun z => c * z)) = c * lowerQuantile t η := by
  have hm : Measurable (fun z : ℝ => c * z) := measurable_const.mul measurable_id
  letI : IsProbabilityMeasure (η.map (fun z => c * z)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hle (x : ℝ) : lowerQuantile t (η.map (fun z => c * z)) ≤ x ↔ c * lowerQuantile t η ≤ x := by
    have hp : (fun z : ℝ => c * z) ⁻¹' Iic x = Iic (x / c) := Set.ext fun z => by
      change c * z ≤ x ↔ z ≤ x / c
      rw [le_div_iff₀ hc, mul_comm z c]
    rw [lowerQuantile_le_iff, Measure.map_apply hm measurableSet_Iic, hp, ← lowerQuantile_le_iff]
    exact (le_div_iff₀ hc).trans (by rw [mul_comm])
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

@[simp]
theorem lowerQuantile_dirac_zero (t : QuantileLevel) : lowerQuantile t (Measure.dirac (0 : ℝ)) = 0 := by
  apply le_antisymm
  · apply (lowerQuantile_le_iff t _ 0).mpr
    rw [Measure.dirac_apply_of_mem (by simp : (0 : ℝ) ∈ Iic 0), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (quantileLevel_lt_one t).le
  · by_contra! h
    have ht := (lowerQuantile_le_iff t (Measure.dirac (0 : ℝ)) _).mp le_rfl
    have hzero : (0 : ℝ) ∉ Iic (lowerQuantile t (Measure.dirac (0 : ℝ))) := not_le.mpr h
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem hzero] at ht
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (quantileLevel_pos t))) ht

/-- The smaller of the two tail probabilities at a quantile level. -/
noncomputable def QuantileLevel.tailMass (t : QuantileLevel) : ℝ≥0∞ :=
  ENNReal.ofReal (min (t.val : ℝ) (1 - (t.val : ℝ)))

theorem QuantileLevel.tailMass_pos (t : QuantileLevel) : 0 < t.tailMass :=
  ENNReal.ofReal_pos.mpr (lt_min (quantileLevel_pos t) (sub_pos.mpr (quantileLevel_lt_one t)))

theorem QuantileLevel.tailMass_ne_top (t : QuantileLevel) : t.tailMass ≠ ∞ := ENNReal.ofReal_ne_top

/-- A quantile moment is bounded by the law's moment divided by the smaller tail probability. -/
theorem lowerQuantile_moment_le (t : QuantileLevel) (η : Measure ℝ) [IsProbabilityMeasure η]
    (q : ℝ) (hq : 0 ≤ q) :
    ENNReal.ofReal |lowerQuantile t η| ^ q ≤ t.tailMass⁻¹ * ∫⁻ z, ENNReal.ofReal |z| ^ q ∂η := by
  let x := lowerQuantile t η
  let c : ℝ≥0∞ := ENNReal.ofReal |x| ^ q
  have htail {s : Set ℝ} (hs : MeasurableSet s) (hmass : t.tailMass ≤ η s)
      (hmag : ∀ z ∈ s, |x| ≤ |z|) : t.tailMass * c ≤ ∫⁻ z, ENNReal.ofReal |z| ^ q ∂η := by
    calc
      _ ≤ η s * c := mul_le_mul_left hmass _
      _ = ∫⁻ _ in s, c ∂η := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ z in s, ENNReal.ofReal |z| ^ q ∂η := lintegral_mono_ae
        ((ae_restrict_mem hs).mono fun z hz => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hmag z hz)) hq)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hmoment : t.tailMass * c ≤ ∫⁻ z, ENNReal.ofReal |z| ^ q ∂η := by
    by_cases hx : x ≤ 0
    · refine htail (s := Iic x) measurableSet_Iic ?_ (fun z hz => ?_)
      · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ((lowerQuantile_le_iff t η x).mp le_rfl)
      · rw [abs_of_nonpos hx, abs_of_nonpos ((show z ≤ x from hz).trans hx)]
        exact neg_le_neg hz
    · have hx' : 0 ≤ x := (lt_of_not_ge hx).le
      have hleft : Function.leftLim (cdf η) x ≤ (t.val : ℝ) := by
        apply le_of_tendsto ((monotone_cdf η).tendsto_leftLim x)
        filter_upwards [self_mem_nhdsWithin (a := x) (s := Iio x)] with z hz
        exact (lt_of_not_ge fun h => hz.not_ge ((lowerQuantile_le_iff_cdf t η z).mpr h)).le
      refine htail (s := Ici x) measurableSet_Ici ?_ (fun z hz => ?_)
      · rw [← measure_cdf η, (cdf η).measure_Ici (tendsto_cdf_atTop η)]
        exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (sub_le_sub_left hleft 1))
      · rwa [abs_of_nonneg hx', abs_of_nonneg (hx'.trans (show x ≤ z from hz))]
  have h := mul_le_mul_right hmoment t.tailMass⁻¹
  rwa [ENNReal.inv_mul_cancel_left t.tailMass_pos.ne' t.tailMass_ne_top] at h

end ConditionalKernelsNondividing.RealLevel
