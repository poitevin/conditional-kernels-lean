import Axioms2.IndicatorMeasure
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Right derivatives of the modular along positive exponential rays. -/

namespace Axioms2

open Filter Set GurarijBanachLattice
open scoped Topology

noncomputable section

/-- The real scalar estimates obtained from OL2, OL3 and the power window. -/
structure ScalingModular (E : Type*) [TopologicalSpace E] [AddCommGroup E] [Lattice E]
    [SMul ℝ E] (r s : ℝ) extends IndicatorModular E where
  monotone_abs : ∀ ⦃x y : E⦄, |x| ≤ |y| → value x ≤ value y
  convex : ConvexOn ℝ univ value
  power_window : ∀ (t : ℝ), 0 < t → ∀ x,
    min (t ^ r) (t ^ s) * value x ≤ value (t • x) ∧
      value (t • x) ≤ max (t ^ r) (t ^ s) * value x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {r s : ℝ} (Θ : ScalingModular E r s)

/-- Exponential modular profile, based at scale one. -/
def exponentialProfile (x : E) (t : ℝ) : ℝ :=
  Θ.value (Real.exp t • x)

omit [RealBanachLattice E] in
@[simp]
theorem exponentialProfile_zero (x : E) : exponentialProfile Θ x 0 = Θ.value x := by
  simp [exponentialProfile]

theorem exponentialProfile_add {x y : E} (hd : |x| ⊓ |y| = 0) (t : ℝ) :
    exponentialProfile Θ (x + y) t = exponentialProfile Θ x t + exponentialProfile Θ y t := by
  unfold exponentialProfile
  rw [smul_add]
  apply Θ.disjoint_add
  rw [latticeAbs_smul_of_nonneg _ (Real.exp_nonneg _),
    latticeAbs_smul_of_nonneg _ (Real.exp_nonneg _), ← smul_latticeInf_of_nonneg _ (Real.exp_nonneg _),
    hd, smul_zero]

/-- Ordinary convexity on the scalar line and monotonicity along positive
scales suffice for convexity of the exponential profile. -/
theorem exponentialProfile_convex {x : E} (hx : 0 ≤ x) :
    ConvexOn ℝ univ (exponentialProfile Θ x) := by
  let g (t : ℝ) := Θ.value (t • x)
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun a _ b _ c d hc hd hcd => ?_⟩
    have h := Θ.convex.2 (mem_univ (a • x)) (mem_univ (b • x)) hc hd hcd
    change Θ.value ((c * a + d * b) • x) ≤ c * Θ.value (a • x) + d * Θ.value (b • x)
    rwa [add_smul, mul_smul, mul_smul]
  have hrange : Real.exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hc : ConvexOn ℝ (Real.exp '' univ) g := by
    rw [hrange]
    exact hg.subset (subset_univ _) (convex_Ioi _)
  have hm : MonotoneOn g (Real.exp '' univ) := by
    rw [hrange]
    intro a ha b hb hab
    have ha' : 0 ≤ a • x := smul_nonneg (le_of_lt ha) hx
    have hb' : 0 ≤ b • x := smul_nonneg (le_of_lt hb) hx
    exact Θ.monotone_abs (by
      simpa only [abs_of_nonneg ha', abs_of_nonneg hb'] using smul_le_smul_of_nonneg_right hab hx)
  exact hc.comp convexOn_exp hm

/-- Right derivative of the exponential profile at scale one. -/
def exponentialProfileRightDeriv (x : E) : ℝ :=
  derivWithin (exponentialProfile Θ x) (Ioi 0) 0

theorem hasRightDeriv_exponentialProfile {x : E} (hx : 0 ≤ x) :
    HasDerivWithinAt (exponentialProfile Θ x) (exponentialProfileRightDeriv Θ x) (Ioi 0) 0 :=
  (exponentialProfile_convex Θ hx).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

omit [RealBanachLattice E] in
theorem exponentialProfileRightDeriv_zero : exponentialProfileRightDeriv Θ 0 = 0 := by
  have he : exponentialProfile Θ 0 = (0 : ℝ → ℝ) := by
    funext t
    simp only [exponentialProfile, smul_zero, Pi.zero_apply]
    exact (Θ.eq_zero_iff _).mpr rfl
  rw [exponentialProfileRightDeriv, he, derivWithin_zero]
  rfl

theorem exponentialProfileRightDeriv_add {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : |x| ⊓ |y| = 0) :
    exponentialProfileRightDeriv Θ (x + y) =
      exponentialProfileRightDeriv Θ x + exponentialProfileRightDeriv Θ y := by
  have h := (hasRightDeriv_exponentialProfile Θ hx).add (hasRightDeriv_exponentialProfile Θ hy)
  have he : exponentialProfile Θ x + exponentialProfile Θ y =
      exponentialProfile Θ (x + y) := funext fun t => (exponentialProfile_add Θ hd t).symm
  rw [he] at h
  exact h.derivWithin (uniqueDiffWithinAt_Ioi _)

private theorem hasDerivAt_exp_mul_mass (b m : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (b * t) * m) (b * m) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul b).exp.mul_const m)

theorem exponentialProfileRightDeriv_bounds (hrs : r ≤ s) {x : E} (hx : 0 ≤ x) :
    r * Θ.value x ≤ exponentialProfileRightDeriv Θ x ∧
      exponentialProfileRightDeriv Θ x ≤ s * Θ.value x := by
  let lo (t : ℝ) := Real.exp (r * t) * Θ.value x
  let hi (t : ℝ) := Real.exp (s * t) * Θ.value x
  let F := exponentialProfile Θ x
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hasRightDeriv_exponentialProfile Θ hx)
  have hlimLo : Tendsto (slope lo 0) (𝓝[Ioi 0] 0) (𝓝 (r * Θ.value x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivAt_exp_mul_mass r (Θ.value x)).hasDerivWithinAt
  have hlimHi : Tendsto (slope hi 0) (𝓝[Ioi 0] 0) (𝓝 (s * Θ.value x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivAt_exp_mul_mass s (Θ.value x)).hasDerivWithinAt
  have h0Lo : lo 0 = Θ.value x := by simp [lo]
  have h0Hi : hi 0 = Θ.value x := by simp [hi]
  have hpoint (t : ℝ) (ht : 0 < t) : lo t ≤ F t ∧ F t ≤ hi t := by
    have hw := Θ.power_window (Real.exp t) (Real.exp_pos t) x
    have hp : Real.exp t ^ r ≤ Real.exp t ^ s :=
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp ht.le) hrs
    rw [min_eq_left hp, max_eq_right hp,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp] at hw
    simpa only [F, lo, hi, exponentialProfile, mul_comm t] using hw
  have hpoint' : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0,
      slope lo 0 t ≤ slope F 0 t ∧ slope F 0 t ≤ slope hi 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [slope_def_field, sub_zero, h0Lo, h0Hi,
      show F 0 = Θ.value x from exponentialProfile_zero Θ x]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right (hpoint t ht).1 _) ht.le,
      div_le_div_of_nonneg_right (sub_le_sub_right (hpoint t ht).2 _) ht.le⟩
  exact ⟨le_of_tendsto_of_tendsto hlimLo hlim (hpoint'.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hlim hlimHi (hpoint'.mono fun _ h => h.2)⟩

theorem normalizedLogProfile_hasRightDeriv {x : E} (hx : 0 ≤ x)
    (hm : Θ.value x ≠ 0) :
    HasDerivWithinAt (fun t => Real.log (exponentialProfile Θ x t) - Real.log (Θ.value x))
      (exponentialProfileRightDeriv Θ x / Θ.value x) (Ioi 0) 0 := by
  simpa only [exponentialProfile_zero] using
    ((hasRightDeriv_exponentialProfile Θ hx).log (by simpa using hm)).sub_const (Real.log (Θ.value x))

end
end Axioms2
