import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.MeanInequalities

/-!
# Finite power and scalar-profile comparison

This file formalizes the elementary real-analysis core of the normalized
finite-dimensional Nakano comparison.  It contains the two-sided convex
secant-window estimate, cutoff decompositions for finite scalar profiles, and
the finite Hölder estimate which compares a variable exponent family with a
common rescaling of that family.

The results are independent of the continuous-logic syntax and of the
measure-space realization of Nakano lattices.  A later adapter will supply
the scalar profiles of normalized disjoint vectors and pass these modular
bounds to Luxemburg gauges.
-/

open scoped BigOperators

namespace Nakano.Analysis

noncomputable section

variable {iota : Type*} [Fintype iota]

/-- The finite variable-power modular on a coefficient family. -/
def finitePowerModular (p c : iota → ℝ) : ℝ :=
  ∑ i, |c i| ^ p i

/-- The finite modular associated to arbitrary scalar coordinate profiles. -/
def finiteProfileModular (profile : iota → ℝ → ℝ) (c : iota → ℝ) : ℝ :=
  ∑ i, profile i |c i|

/-- A convex logarithmic profile whose outer endpoint secant slopes lie
between `a` and `b` is trapped between the corresponding power lines
throughout the window. -/
theorem twoSidedSecantWindow
    {H : ℝ → ℝ} {L a b : ℝ}
    (hL : 0 < L)
    (hconv : ConvexOn ℝ (Set.Icc (-L) L) H)
    (hzero : H 0 = 0)
    (hnegLower : a ≤ H (-L) / (-L))
    (hposUpper : H L / L ≤ b) :
    (∀ t ∈ Set.Icc (0 : ℝ) L, a * t ≤ H t ∧ H t ≤ b * t) ∧
      ∀ t ∈ Set.Icc (-L) 0, b * t ≤ H t ∧ H t ≤ a * t := by
  have hzeroMem : (0 : ℝ) ∈ Set.Icc (-L) L := ⟨by linarith, hL.le⟩
  have hnegMem : -L ∈ Set.Icc (-L) L := ⟨le_rfl, by linarith⟩
  have hposMem : L ∈ Set.Icc (-L) L := ⟨by linarith, le_rfl⟩
  constructor
  · intro t ht
    rcases ht with ⟨ht0, htL⟩
    rcases ht0.eq_or_lt with rfl | htpos
    · simp [hzero]
    have htMem : t ∈ Set.Icc (-L) L := ⟨by linarith, htL⟩
    have hnegSlope : H (-L) / (-L) ≤ H t / t := by
      have h := hconv.secant_mono hzeroMem hnegMem htMem
        (by linarith) (by linarith) (by linarith)
      simpa [hzero] using h
    have hposSlope : H t / t ≤ H L / L := by
      have h := hconv.secant_mono hzeroMem htMem hposMem
        (by linarith) (by linarith) htL
      simpa [hzero] using h
    exact ⟨(le_div_iff₀ htpos).mp (hnegLower.trans hnegSlope),
      (div_le_iff₀ htpos).mp (hposSlope.trans hposUpper)⟩
  · intro t ht
    rcases ht with ⟨hnegL, ht0⟩
    rcases ht0.eq_or_lt with rfl | htneg
    · simp [hzero]
    have htMem : t ∈ Set.Icc (-L) L := ⟨hnegL, by linarith⟩
    have hnegSlope : H (-L) / (-L) ≤ H t / t := by
      have h := hconv.secant_mono hzeroMem hnegMem htMem
        (by linarith) (by linarith) hnegL
      simpa [hzero] using h
    have hposSlope : H t / t ≤ H L / L := by
      have h := hconv.secant_mono hzeroMem htMem hposMem
        (by linarith) (by linarith) (by linarith)
      simpa [hzero] using h
    exact ⟨(div_le_iff_of_neg htneg).mp (hposSlope.trans hposUpper),
      (le_div_iff_of_neg htneg).mp (hnegLower.trans hnegSlope)⟩

/-- Exponentiating a pair of affine logarithmic bounds gives the associated
pair of power bounds. -/
theorem powerWindow_of_logBounds
    {profile lambda a b : ℝ} (hlambda : 0 < lambda) (hprofile : 0 < profile)
    (hlower : b * Real.log lambda ≤ Real.log profile)
    (hupper : Real.log profile ≤ a * Real.log lambda) :
    lambda ^ b ≤ profile ∧ profile ≤ lambda ^ a := by
  constructor
  · rw [Real.rpow_def_of_pos hlambda, ← Real.exp_log hprofile]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hlower)
  · rw [Real.rpow_def_of_pos hlambda, ← Real.exp_log hprofile]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hupper)

/-- Split a finite coefficient family at `tau`.  A power comparison above the
cutoff and a uniform profile bound below it give a global modular bound. -/
theorem finiteProfileModular_le_add_card_mul
    (profile : iota → ℝ → ℝ) (c p : iota → ℝ) {tau r : ℝ}
    (htau : 0 ≤ tau)
    (hsmall : ∀ i, |c i| < tau → profile i |c i| ≤ tau ^ r)
    (hlarge : ∀ i, tau ≤ |c i| → profile i |c i| ≤ |c i| ^ p i) :
    finiteProfileModular profile c ≤
      finitePowerModular p c + (Fintype.card iota : ℝ) * tau ^ r := by
  calc
    finiteProfileModular profile c ≤ ∑ i, (|c i| ^ p i + tau ^ r) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : |c i| < tau
      · exact (hsmall i hi).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
      · exact (hlarge i (le_of_not_gt hi)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg htau _))
    _ = finitePowerModular p c + (Fintype.card iota : ℝ) * tau ^ r := by
      simp [finitePowerModular, Finset.sum_add_distrib]

/-- Unit-ball form of `finiteProfileModular_le_add_card_mul`. -/
theorem finiteProfileModular_le_one_add_card_mul
    (profile : iota → ℝ → ℝ) (c p : iota → ℝ) {tau r : ℝ}
    (htau : 0 ≤ tau)
    (hsmall : ∀ i, |c i| < tau → profile i |c i| ≤ tau ^ r)
    (hlarge : ∀ i, tau ≤ |c i| → profile i |c i| ≤ |c i| ^ p i)
    (hpower : finitePowerModular p c ≤ 1) :
    finiteProfileModular profile c ≤
      1 + (Fintype.card iota : ℝ) * tau ^ r := by
  exact (finiteProfileModular_le_add_card_mul profile c p htau hsmall hlarge).trans (by
    gcongr)

/-- Reverse split estimate: a profile comparison above `tau` and a uniform
power bound below it control the whole finite power modular. -/
theorem finitePowerModular_le_profile_add_card_mul
    (profile : iota → ℝ → ℝ) (c q : iota → ℝ) {tau r : ℝ}
    (htau : 0 ≤ tau) (hprofile : ∀ i, 0 ≤ profile i |c i|)
    (hsmall : ∀ i, |c i| < tau → |c i| ^ q i ≤ tau ^ r)
    (hlarge : ∀ i, tau ≤ |c i| → |c i| ^ q i ≤ profile i |c i|) :
    finitePowerModular q c ≤
      finiteProfileModular profile c + (Fintype.card iota : ℝ) * tau ^ r := by
  calc
    finitePowerModular q c ≤ ∑ i, (profile i |c i| + tau ^ r) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : |c i| < tau
      · exact (hsmall i hi).trans (le_add_of_nonneg_left (hprofile i))
      · exact (hlarge i (le_of_not_gt hi)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg htau _))
    _ = finiteProfileModular profile c + (Fintype.card iota : ℝ) * tau ^ r := by
      simp [finiteProfileModular, Finset.sum_add_distrib]

/-- Below a cutoff in `[0,1]`, increasing exponents from `p` to
`(1 + gamma) p` gives the uniform bound `tau ^ r` whenever `r ≤ p`. -/
theorem rescaledPower_le_cutoffPower
    {x tau r p gamma : ℝ} (hx : 0 ≤ x) (hxtau : x ≤ tau)
    (htau : tau ≤ 1) (hr : 0 ≤ r) (hrp : r ≤ p) (hgamma : 0 ≤ gamma) :
    x ^ ((1 + gamma) * p) ≤ tau ^ r := by
  have hp : 0 ≤ p := hr.trans hrp
  have hscale : r ≤ (1 + gamma) * p := by nlinarith
  exact (Real.rpow_le_rpow_of_exponent_ge' hx (hxtau.trans htau) hr hscale).trans
    (Real.rpow_le_rpow hx hxtau hr)

/-- The reverse split estimate with its small-coordinate bound discharged by
the exponent hypotheses occurring in Nakano comparison arguments. -/
theorem finiteRescaledPowerModular_le_profile_add_card_mul
    (profile : iota → ℝ → ℝ) (c p : iota → ℝ) {tau r gamma : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (hr : 0 ≤ r)
    (hrp : ∀ i, r ≤ p i) (hgamma : 0 ≤ gamma)
    (hprofile : ∀ i, 0 ≤ profile i |c i|)
    (hlarge : ∀ i, tau ≤ |c i| →
      |c i| ^ ((1 + gamma) * p i) ≤ profile i |c i|) :
    finitePowerModular (fun i ↦ (1 + gamma) * p i) c ≤
      finiteProfileModular profile c + (Fintype.card iota : ℝ) * tau ^ r := by
  apply finitePowerModular_le_profile_add_card_mul profile c
    (fun i ↦ (1 + gamma) * p i) htau0 hprofile
  · intro i hi
    exact rescaledPower_le_cutoffPower (abs_nonneg _) hi.le htau1 hr (hrp i) hgamma
  · exact hlarge

/-- Unit-profile form of
`finiteRescaledPowerModular_le_profile_add_card_mul`. -/
theorem finiteRescaledPowerModular_le_one_add_card_mul
    (profile : iota → ℝ → ℝ) (c p : iota → ℝ) {tau r gamma : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (hr : 0 ≤ r)
    (hrp : ∀ i, r ≤ p i) (hgamma : 0 ≤ gamma)
    (hprofile : ∀ i, 0 ≤ profile i |c i|)
    (hlarge : ∀ i, tau ≤ |c i| →
      |c i| ^ ((1 + gamma) * p i) ≤ profile i |c i|)
    (hunit : finiteProfileModular profile c ≤ 1) :
    finitePowerModular (fun i ↦ (1 + gamma) * p i) c ≤
      1 + (Fintype.card iota : ℝ) * tau ^ r := by
  exact (finiteRescaledPowerModular_le_profile_add_card_mul profile c p htau0
    htau1 hr hrp hgamma hprofile hlarge).trans (by gcongr)

/-- Finite Hölder comparison for coordinatewise variable powers.  This is
the exponent-change estimate used in normalized finite Nakano comparisons. -/
theorem finitePowerModular_le_card_rpow
    (c p : iota → ℝ) {gamma : ℝ}
    (hgamma : 0 ≤ gamma)
    (hhigher : finitePowerModular (fun i ↦ (1 + gamma) * p i) c ≤ 1) :
    finitePowerModular p c ≤
      (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) := by
  let q : ℝ := 1 + gamma
  let f : iota → ℝ := fun i ↦ |c i| ^ p i
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hf : ∀ i ∈ Finset.univ, 0 ≤ f i :=
    fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpowers : ∑ i, f i ^ q = ∑ i, |c i| ^ ((1 + gamma) * p i) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f, q]
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := f) hq1 hf
  change ∑ i, |c i| ^ ((1 + gamma) * p i) ≤ 1 at hhigher
  have hbound : (∑ i, f i) ^ q ≤ (Fintype.card iota : ℝ) ^ gamma := by
    rw [Finset.card_univ, show q - 1 = gamma by dsimp [q]; ring, hpowers] at hholder
    exact hholder.trans (by
      simpa using mul_le_mul_of_nonneg_left hhigher
        (Real.rpow_nonneg (by positivity) gamma))
  have hsum : 0 ≤ ∑ i, f i :=
    Finset.sum_nonneg fun i _ ↦ hf i (Finset.mem_univ i)
  have hcard : 0 ≤ (Fintype.card iota : ℝ) := by positivity
  have hroot : ∑ i, f i ≤ ((Fintype.card iota : ℝ) ^ gamma) ^ q⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos hsum (Real.rpow_nonneg hcard gamma) hq).2 hbound
  change ∑ i, f i ≤ (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma))
  calc
    ∑ i, f i ≤ ((Fintype.card iota : ℝ) ^ gamma) ^ q⁻¹ := hroot
    _ = (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) := by
      rw [← Real.rpow_mul hcard]
      dsimp [q]
      congr 1

end
end Nakano.Analysis
