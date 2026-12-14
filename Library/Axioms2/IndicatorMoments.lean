import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Exponential

/-! The scalar estimate in the proof of `thm:direct-indicators`. -/

namespace Axioms2

open Set

private theorem rightDeriv_mul_le_profile {G : ℝ → ℝ}
    (hG : ConvexOn ℝ univ G) (hzero : G 0 = 0) (t : ℝ) :
    derivWithin G (Ioi 0) 0 * t ≤ G t := by
  have hinterior : (0 : ℝ) ∈ interior (univ : Set ℝ) := by simp
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hslope := hG.slope_le_leftDeriv_of_mem_interior (mem_univ t) hinterior hneg
    have h := hslope.trans (hG.leftDeriv_le_rightDeriv_of_mem_interior hinterior)
    rw [slope_comm G t 0, slope_def_field, sub_zero, hzero, sub_zero] at h
    exact (div_le_iff_of_neg hneg).mp h
  · simp [hzero]
  · have h := hG.rightDeriv_le_slope_of_mem_interior hinterior (mem_univ t) hpos
    rw [slope_def_field, sub_zero, hzero, sub_zero] at h
    exact (le_div_iff₀ hpos).mp h

/-- For a normalized convex log profile, the error in replacing the scaled
modular by the power with exponent given by the right derivative at zero
is controlled by the symmetric defect at `t` and `-t`. -/
theorem indicator_moment_error {G : ℝ → ℝ} (hG : ConvexOn ℝ univ G)
    (hzero : G 0 = 0) {mass s t : ℝ} (hmass : 0 ≤ mass)
    (hwindow : G t ≤ s * |t|) :
    let q := derivWithin G (Ioi 0) 0
    0 ≤ mass * Real.exp (G t) - mass * Real.exp (t * q) ∧
      mass * Real.exp (G t) - mass * Real.exp (t * q) ≤
        Real.exp (s * |t|) * mass * (G t + G (-t)) := by
  dsimp only
  let q := derivWithin G (Ioi 0) 0
  change 0 ≤ mass * Real.exp (G t) - mass * Real.exp (t * q) ∧ _
  have ht : t * q ≤ G t := by
    simpa [q, mul_comm] using rightDeriv_mul_le_profile hG hzero t
  have hneg : (-t) * q ≤ G (-t) := by
    simpa [q, mul_comm] using rightDeriv_mul_le_profile hG hzero (-t)
  have hdefect : G t - t * q ≤ G t + G (-t) := by linarith
  have hnonneg : 0 ≤ G t - t * q := sub_nonneg.mpr ht
  have hexp : 1 - Real.exp (t * q - G t) ≤ G t - t * q := by
    linarith [Real.add_one_le_exp (t * q - G t)]
  have hfactor : Real.exp (G t) * Real.exp (t * q - G t) = Real.exp (t * q) := by
    rw [← Real.exp_add, add_sub_cancel]
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hmass)
  calc
    mass * Real.exp (G t) - mass * Real.exp (t * q) =
        mass * Real.exp (G t) * (1 - Real.exp (t * q - G t)) := by
      rw [mul_sub, mul_one, mul_assoc, hfactor]
    _ ≤ mass * Real.exp (G t) * (G t - t * q) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hmass (Real.exp_nonneg _))
    _ ≤ mass * Real.exp (s * |t|) * (G t - t * q) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hwindow) hmass) hnonneg
    _ ≤ Real.exp (s * |t|) * mass * (G t + G (-t)) := by
      rw [mul_comm (Real.exp (s * |t|)) mass]
      exact mul_le_mul_of_nonneg_left hdefect (mul_nonneg hmass (Real.exp_nonneg _))

end Axioms2
