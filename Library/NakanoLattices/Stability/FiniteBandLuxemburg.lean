import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The finite Luxemburg norm in the proof of stability at finite range (§5.4). -/

namespace NakanoLattices.BooleanNakanoSpace

open Set
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The finite Luxemburg norm on the list of band norms. The absolute values
extend the formula to arbitrary real lists. -/
def finiteBandLuxemburgNorm (exponent : ι → ℝ) (d : ι → ℝ) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ (∑ i, (|d i| / δ) ^ exponent i) ≤ 1}

private def bandUnitBall (q : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∑ i, |x i| ^ q i ≤ 1}

private theorem finiteBandLuxemburgNorm_eq_gauge (q : ι → ℝ) (d : ι → ℝ) :
    finiteBandLuxemburgNorm q d = gauge (bandUnitBall q) d := by
  rw [finiteBandLuxemburgNorm, gauge_def']
  congr 1
  ext δ
  simp only [mem_setOf_eq, mem_Ioi, bandUnitBall]
  refine and_congr_right fun hδ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ), div_eq_inv_mul]

private theorem convex_bandUnitBall (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i) :
    Convex ℝ (bandUnitBall q) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, |x i| ^ q i ≤ 1 at hx
  change ∑ i, |y i| ^ q i ≤ 1 at hy
  change ∑ i, |a * x i + b * y i| ^ q i ≤ 1
  calc
    _ ≤ ∑ i, (a * |x i| ^ q i + b * |y i| ^ q i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
        simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x i) (b * y i)
      exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans (hq i))).trans
        ((convexOn_rpow (hq i)).2 (by simp) (by simp) ha hb hab)
    _ ≤ 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simpa only [mul_one, hab] using
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private theorem absorbent_bandUnitBall (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i) :
    Absorbent ℝ (bandUnitBall q) := by
  have hc : Continuous (fun x : ι → ℝ => ∑ i, |x i| ^ q i) :=
    continuous_finset_sum _ fun i _ =>
      (continuous_apply i).abs.rpow_const fun _ => Or.inr (zero_le_one.trans (hq i))
  have hz (i : ι) : (0 : ℝ) ^ q i = 0 := Real.zero_rpow (zero_lt_one.trans_le (hq i)).ne'
  apply absorbent_nhds_zero
  exact hc.continuousAt.eventually (ge_mem_nhds (by simp [hz]))

/-- A vector supported on a single coordinate has norm equal to the absolute
value of that coordinate. In particular each coordinate vector has norm one. -/
theorem finiteBandLuxemburgNorm_single [DecidableEq ι] (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i)
    (i : ι) (t : ℝ) : finiteBandLuxemburgNorm q (Pi.single i t) = |t| := by
  by_cases ht : t = 0
  · simp [ht, finiteBandLuxemburgNorm_eq_gauge]
  have hsum (δ : ℝ) :
      ∑ j, (|(Pi.single i t : ι → ℝ) j| / δ) ^ q j = (|t| / δ) ^ q i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji, Real.zero_rpow (zero_lt_one.trans_le (hq j)).ne']
    · simp
  have hpos := abs_pos.mpr ht
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨hpos, by rw [hsum, div_self hpos.ne', Real.one_rpow]⟩
  · rintro δ ⟨hδ, hδ'⟩
    rw [hsum] at hδ'
    exact le_of_not_gt fun h =>
      (Real.one_lt_rpow ((lt_div_iff₀ hδ).mpr (by simpa using h)) (zero_lt_one.trans_le (hq i))).not_ge hδ'

/-- The coordinate estimate used to combine the projected term norms. -/
theorem abs_finiteBandLuxemburgNorm_sub_le (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i)
    (x y : ι → ℝ) :
    |finiteBandLuxemburgNorm q x - finiteBandLuxemburgNorm q y| ≤ ∑ i, |x i - y i| := by
  classical
  have hc := convex_bandUnitBall q hq
  have ha := absorbent_bandUnitBall q hq
  have bound (u v : ι → ℝ) :
      gauge (bandUnitBall q) u - gauge (bandUnitBall q) v ≤ ∑ i, |u i - v i| := by
    let d (i : ι) : ι → ℝ := Pi.single i (u i - v i)
    have hd : (∑ i, d i) + v = u := by
      ext j
      simp [Finset.sum_apply, d, Pi.single_apply]
    rw [sub_le_iff_le_add]
    calc
      _ = gauge (bandUnitBall q) ((∑ i, d i) + v) := by rw [hd]
      _ ≤ gauge (bandUnitBall q) (∑ i, d i) + gauge (bandUnitBall q) v := gauge_add_le hc ha _ _
      _ ≤ (∑ i, gauge (bandUnitBall q) (d i)) + gauge (bandUnitBall q) v :=
        add_le_add_left (gauge_sum_le hc ha Finset.univ d) _
      _ = _ := by
        simp_rw [← finiteBandLuxemburgNorm_eq_gauge, d, finiteBandLuxemburgNorm_single q hq]
  rw [finiteBandLuxemburgNorm_eq_gauge, finiteBandLuxemburgNorm_eq_gauge, abs_sub_le_iff]
  exact ⟨bound x y, by simpa only [abs_sub_comm (y _) (x _)] using bound y x⟩

theorem continuous_finiteBandLuxemburgNorm (exponent : ι → ℝ) (hd : ∀ i, 1 ≤ exponent i) :
    Continuous (finiteBandLuxemburgNorm exponent) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun y => (Real.dist_eq _ _).trans_le (abs_finiteBandLuxemburgNorm_sub_le exponent hd y x)) ?_
  have hc : Continuous (fun y : ι → ℝ => ∑ i, |y i - x i|) :=
    continuous_finset_sum _ fun i _ => ((continuous_apply i).sub continuous_const).abs
  simpa using hc.tendsto x

end
end NakanoLattices.BooleanNakanoSpace
