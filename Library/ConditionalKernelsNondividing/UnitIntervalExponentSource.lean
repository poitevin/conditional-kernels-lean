import ConditionalKernelsNondividing.RegularAtomlessness
import Nakano.Analysis.EssentialRange
import Nakano.ContinuousLogic.StandardModelTheory
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A finite atomless full-range exponent source for every nonempty
closed exponent interval, including singleton intervals. The source is
Lebesgue probability measure on the unit interval with an affine exponent. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

/-- Lebesgue probability measure on the unit interval is atomless in the
measure-algebra sense required by the Nakano axioms. -/
theorem isAtomlessMeasure_unitInterval_volume :
    IsAtomlessMeasure (volume : Measure unitInterval) :=
  isAtomlessMeasure_of_outerRegular_noAtoms volume

/-- Every relative metric ball in the closed unit interval has positive
Lebesgue measure, including balls centered at an endpoint. -/
theorem unitInterval_volume_ball_pos (x : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    0 < (volume : Measure unitInterval) (Metric.ball x ε) := by
  let l : ℝ := max 0 ((x : ℝ) - ε / 2)
  let u : ℝ := min 1 ((x : ℝ) + ε / 2)
  have hl0 : 0 ≤ l := le_max_left _ _
  have hl1 : l ≤ 1 := max_le zero_le_one (by linarith [x.2.2])
  have hu0 : 0 ≤ u := le_min zero_le_one (by linarith [x.2.1])
  have hu1 : u ≤ 1 := min_le_left _ _
  have hlu : l < u := by
    apply max_lt_iff.mpr
    constructor
    · exact lt_min zero_lt_one (by linarith [x.2.1])
    · exact lt_min (by linarith [x.2.2]) (by linarith)
  let L : unitInterval := ⟨l, hl0, hl1⟩
  let U : unitInterval := ⟨u, hu0, hu1⟩
  have hsub : Icc L U ⊆ Metric.ball x ε := by
    intro y hy
    have hyl : (x : ℝ) - ε / 2 ≤ (y : ℝ) :=
      (le_max_right _ _).trans hy.1
    have hyu : (y : ℝ) ≤ (x : ℝ) + ε / 2 :=
      (show (y : ℝ) ≤ u from hy.2).trans (min_le_right _ _)
    change dist (y : ℝ) (x : ℝ) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpos : 0 < (volume : Measure unitInterval) (Icc L U) := by
    rw [unitInterval.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  exact hpos.trans_le (measure_mono hsub)

/-- The affine exponent on a fixed atomless probability source. For a
singleton interval the same source remains atomless and the exponent is constant. -/
def unitIntervalExponent (K : WeightedDefect.ExponentInterval) : Exponent unitInterval where
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le_lower
  lower_le_upper := K.lower_le_upper
  toFun x := K.lower + (K.upper - K.lower) * (x : ℝ)
  measurable_toFun := measurable_const.add (measurable_const.mul measurable_subtype_coe)
  lower_le x := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr K.lower_le_upper) x.2.1)
  le_upper x := by
    have h := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.mpr K.lower_le_upper)
    linarith

theorem continuous_unitIntervalExponent (K : WeightedDefect.ExponentInterval) :
    Continuous (unitIntervalExponent K : unitInterval → ℝ) :=
  continuous_const.add (continuous_const.mul continuous_subtype_val)

/-- Every point of the prescribed interval is an actual exponent value. -/
theorem exists_unitIntervalExponent_eq (K : WeightedDefect.ExponentInterval)
    {t : ℝ} (ht : t ∈ Icc K.lower K.upper) :
    ∃ x : unitInterval, unitIntervalExponent K x = t := by
  by_cases heq : K.lower = K.upper
  · have ht' : t = K.lower := le_antisymm (ht.2.trans_eq heq.symm) ht.1
    refine ⟨0, ?_⟩
    change K.lower + (K.upper - K.lower) * (0 : unitInterval) = t
    simp [ht']
  · have hd : 0 < K.upper - K.lower :=
      sub_pos.mpr (lt_of_le_of_ne K.lower_le_upper heq)
    let x : unitInterval := ⟨(t - K.lower) / (K.upper - K.lower),
      div_nonneg (sub_nonneg.mpr ht.1) hd.le,
      (div_le_one hd).mpr (by linarith [ht.2])⟩
    refine ⟨x, ?_⟩
    have hx := div_mul_cancel₀ (t - K.lower) hd.ne'
    change K.lower + (K.upper - K.lower) *
      ((t - K.lower) / (K.upper - K.lower)) = t
    nlinarith

/-- The affine exponent has the entire prescribed interval as essential
range; no supplied source, positivity or nondegeneracy assumption is needed. -/
theorem unitIntervalExponent_hasEssentialRange (K : WeightedDefect.ExponentInterval) :
    (unitIntervalExponent K).HasEssentialRange volume (Icc K.lower K.upper) := by
  intro t ht ε hε
  obtain ⟨x, hx⟩ := exists_unitIntervalExponent_eq K ht
  have hnh : (unitIntervalExponent K) ⁻¹' Metric.ball t ε ∈ 𝓝 x :=
    (continuous_unitIntervalExponent K).continuousAt.preimage_mem_nhds
      (hx ▸ Metric.ball_mem_nhds (unitIntervalExponent K x) hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnh
  exact (unitInterval_volume_ball_pos x hδ).trans_le (measure_mono hsub)

end

end ConditionalKernelsNondividing
