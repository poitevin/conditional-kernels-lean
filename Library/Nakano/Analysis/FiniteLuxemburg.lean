import Nakano.Analysis.FinitePowerComparison
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Finite Luxemburg gauges for scalar modular profiles

This file packages normalized continuous convex scalar profiles and derives
their finite Luxemburg gauges from Mathlib's Minkowski functional.  The
closed gauge-unit-ball equivalence is proved from continuity and convexity,
then used to transport the finite modular comparisons of
`FinitePowerComparison` with their exact constants.

The construction is purely finite-dimensional.  It does not depend on the
continuous-logic language or on a concrete measure-space realization.
-/

open scoped BigOperators Pointwise Topology

namespace Nakano.Analysis

noncomputable section

variable {iota : Type*} [Fintype iota]

/-- A normalized scalar modular profile whose even extension is continuous
and convex. -/
structure NormalizedConvexProfile where
  toFun : ℝ → ℝ
  continuous_abs : Continuous (fun x ↦ toFun |x|)
  nonneg_abs : ∀ x, 0 ≤ toFun |x|
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  convex_abs : ConvexOn ℝ Set.univ (fun x ↦ toFun |x|)

namespace NormalizedConvexProfile

instance : CoeFun NormalizedConvexProfile (fun _ ↦ ℝ → ℝ) := ⟨toFun⟩

@[simp]
theorem apply_zero (profile : NormalizedConvexProfile) : profile 0 = 0 :=
  profile.map_zero

@[simp]
theorem apply_one (profile : NormalizedConvexProfile) : profile 1 = 1 :=
  profile.map_one

/-- Convexity at zero gives the modular scaling bound below one. -/
theorem scale_le (profile : NormalizedConvexProfile) {t x : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    profile |t * x| ≤ t * profile |x| := by
  have h := profile.convex_abs.2 (Set.mem_univ x) (Set.mem_univ 0)
    ht0 (sub_nonneg.mpr ht1) (by ring)
  simpa [smul_eq_mul, abs_mul, abs_of_nonneg ht0] using h

/-- A normalized convex profile is strictly above one beyond scale one. -/
theorem one_lt_apply_of_one_lt (profile : NormalizedConvexProfile)
    {x : ℝ} (hx : 1 < x) : 1 < profile x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hslope := profile.convex_abs.secant_mono
    (a := 0) (x := 1) (y := x)
    (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ x)
    one_ne_zero (ne_of_gt hx0) hx.le
  have hslope' : 1 ≤ profile x / x := by
    simpa [abs_of_nonneg hx0.le] using hslope
  exact hx.trans_le (by simpa using (le_div_iff₀ hx0).mp hslope')

/-- The normalized power profile for an exponent at least one. -/
def power (p : ℝ) (hp : 1 ≤ p) : NormalizedConvexProfile where
  toFun := fun x ↦ x ^ p
  continuous_abs :=
    (Real.continuous_rpow_const (zero_le_one.trans hp)).comp _root_.continuous_abs
  nonneg_abs := fun x ↦ Real.rpow_nonneg (abs_nonneg x) p
  map_zero := Real.zero_rpow (ne_of_gt (zero_lt_one.trans_le hp))
  map_one := Real.one_rpow p
  convex_abs := by
    have hrange : (norm : ℝ → ℝ) '' Set.univ = Set.Ici 0 := by
      simpa only [Set.image_univ] using (range_norm ℝ)
    have houter : ConvexOn ℝ ((norm : ℝ → ℝ) '' Set.univ)
        (fun x : ℝ ↦ x ^ p) := by
      rw [hrange]
      exact convexOn_rpow hp
    have hmono : MonotoneOn (fun x : ℝ ↦ x ^ p)
        ((norm : ℝ → ℝ) '' Set.univ) := by
      rw [hrange]
      exact Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hp)
    simpa [Function.comp_def, Real.norm_eq_abs] using
      houter.comp (convexOn_univ_norm (E := ℝ)) hmono

end NormalizedConvexProfile

def normalizedProfileFamily (profile : iota → NormalizedConvexProfile) :
    iota → ℝ → ℝ :=
  fun i ↦ profile i

@[simp]
theorem finiteProfileModular_zero (profile : iota → NormalizedConvexProfile) :
    finiteProfileModular (normalizedProfileFamily profile) 0 = 0 := by
  simp [finiteProfileModular, normalizedProfileFamily]

theorem finiteProfileModular_nonneg (profile : iota → NormalizedConvexProfile)
    (c : iota → ℝ) :
    0 ≤ finiteProfileModular (normalizedProfileFamily profile) c := by
  exact Finset.sum_nonneg fun i _ ↦ (profile i).nonneg_abs (c i)

theorem finiteProfileModular_continuous
    (profile : iota → NormalizedConvexProfile) :
    Continuous (finiteProfileModular (normalizedProfileFamily profile)) := by
  unfold finiteProfileModular normalizedProfileFamily
  apply continuous_finset_sum
  intro i _
  simpa [Function.comp_def] using
    (profile i).continuous_abs.comp (continuous_apply i)

theorem finiteProfileModular_convex
    (profile : iota → NormalizedConvexProfile) :
    ConvexOn ℝ Set.univ (finiteProfileModular (normalizedProfileFamily profile)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  unfold finiteProfileModular normalizedProfileFamily
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa [smul_eq_mul] using
    (profile i).convex_abs.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

def finiteProfileUnitBall (profile : iota → NormalizedConvexProfile) :
    Set (iota → ℝ) :=
  {c | finiteProfileModular (normalizedProfileFamily profile) c ≤ 1}

def finiteProfileGauge (profile : iota → NormalizedConvexProfile)
    (c : iota → ℝ) : ℝ :=
  gauge (finiteProfileUnitBall profile) c

theorem finiteProfileUnitBall_convex
    (profile : iota → NormalizedConvexProfile) :
    Convex ℝ (finiteProfileUnitBall profile) := by
  simpa [finiteProfileUnitBall] using
    (finiteProfileModular_convex profile).convex_le 1

theorem finiteProfileUnitBall_isClosed
    (profile : iota → NormalizedConvexProfile) :
    IsClosed (finiteProfileUnitBall profile) := by
  exact isClosed_le (finiteProfileModular_continuous profile) continuous_const

theorem finiteProfileUnitBall_mem_nhds_zero
    (profile : iota → NormalizedConvexProfile) :
    finiteProfileUnitBall profile ∈ 𝓝 (0 : iota → ℝ) := by
  let U : Set (iota → ℝ) :=
    {c | finiteProfileModular (normalizedProfileFamily profile) c < 1}
  have hUopen : IsOpen U :=
    isOpen_lt (finiteProfileModular_continuous profile) continuous_const
  have hzero : (0 : iota → ℝ) ∈ U := by
    simp [U]
  apply Filter.mem_of_superset (hUopen.mem_nhds hzero)
  intro c hc
  change finiteProfileModular (normalizedProfileFamily profile) c < 1 at hc
  change finiteProfileModular (normalizedProfileFamily profile) c ≤ 1
  exact hc.le

theorem finiteProfileGauge_le_one_iff
    (profile : iota → NormalizedConvexProfile) (c : iota → ℝ) :
    finiteProfileGauge profile c ≤ 1 ↔
      finiteProfileModular (normalizedProfileFamily profile) c ≤ 1 := by
  rw [finiteProfileGauge,
    gauge_le_one_iff_mem_closure (finiteProfileUnitBall_convex profile)
      (finiteProfileUnitBall_mem_nhds_zero profile),
    (finiteProfileUnitBall_isClosed profile).closure_eq]
  rfl

theorem finiteProfileModular_smul_le
    (profile : iota → NormalizedConvexProfile) (c : iota → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    finiteProfileModular (normalizedProfileFamily profile) (t • c) ≤
      t * finiteProfileModular (normalizedProfileFamily profile) c := by
  unfold finiteProfileModular normalizedProfileFamily
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa [smul_eq_mul] using (profile i).scale_le (x := c i) ht0 ht1

theorem finiteProfileGauge_le_of_modular_le
    (profile : iota → NormalizedConvexProfile) (c : iota → ℝ)
    {A : ℝ} (hA : 1 ≤ A)
    (hmodular : finiteProfileModular (normalizedProfileFamily profile) c ≤ A) :
    finiteProfileGauge profile c ≤ A := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hinv0 : 0 ≤ A⁻¹ := inv_nonneg.mpr hApos.le
  have hinv1 : A⁻¹ ≤ 1 := (inv_le_one₀ hApos).2 hA
  have hscaled : finiteProfileModular (normalizedProfileFamily profile) (A⁻¹ • c) ≤ 1 :=
    (finiteProfileModular_smul_le profile c hinv0 hinv1).trans
      ((inv_mul_le_one₀ hApos).2 hmodular)
  apply gauge_le_of_mem hApos.le
  refine ⟨A⁻¹ • c, hscaled, ?_⟩
  change A • (A⁻¹ • c) = c
  rw [smul_smul, mul_inv_cancel₀ hApos.ne', one_smul]

theorem abs_le_one_of_finiteProfileModular_le_one
    (profile : iota → NormalizedConvexProfile) (c : iota → ℝ)
    (hmodular : finiteProfileModular (normalizedProfileFamily profile) c ≤ 1)
    (i : iota) : |c i| ≤ 1 := by
  have hi : profile i |c i| ≤
      finiteProfileModular (normalizedProfileFamily profile) c := by
    unfold finiteProfileModular normalizedProfileFamily
    exact Finset.single_le_sum
      (fun j _ ↦ (profile j).nonneg_abs (c j)) (Finset.mem_univ i)
  by_contra hnot
  have hone := (profile i).one_lt_apply_of_one_lt (lt_of_not_ge hnot)
  exact (not_lt_of_ge (hi.trans hmodular)) hone

theorem abs_le_one_of_finiteProfileGauge_le_one
    (profile : iota → NormalizedConvexProfile) (c : iota → ℝ)
    (hgauge : finiteProfileGauge profile c ≤ 1) (i : iota) :
    |c i| ≤ 1 := by
  exact abs_le_one_of_finiteProfileModular_le_one profile c
    ((finiteProfileGauge_le_one_iff profile c).1 hgauge) i

/-- The Luxemburg gauge attached to a finite family of normalized profiles is
separating. -/
theorem finiteProfileGauge_eq_zero_iff
    (profile : iota → NormalizedConvexProfile) (c : iota → ℝ) :
    finiteProfileGauge profile c = 0 ↔ c = 0 := by
  constructor
  · intro hgauge
    funext i
    by_contra hci
    have habspos : 0 < |c i| := abs_pos.mpr hci
    let a : ℝ := 2 * |c i|⁻¹
    have ha : 0 ≤ a := mul_nonneg (by norm_num) (inv_nonneg.mpr habspos.le)
    have hscaledGauge : finiteProfileGauge profile (a • c) = 0 := by
      change gauge (finiteProfileUnitBall profile) c = 0 at hgauge
      change gauge (finiteProfileUnitBall profile) (a • c) = 0
      rw [gauge_smul_of_nonneg ha, hgauge]
      simp
    have hcoordinate := abs_le_one_of_finiteProfileGauge_le_one profile (a • c)
      (by rw [hscaledGauge]; norm_num) i
    have hcoordinateEq : |(a • c) i| = 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha]
      dsimp [a]
      rw [mul_assoc, inv_mul_cancel₀ habspos.ne', mul_one]
    linarith
  · rintro rfl
    simp [finiteProfileGauge]

def finitePowerUnitBall (p : iota → ℝ) : Set (iota → ℝ) :=
  {c | finitePowerModular p c ≤ 1}

def finitePowerGauge (p c : iota → ℝ) : ℝ :=
  gauge (finitePowerUnitBall p) c

theorem finitePowerGauge_eq_profileGauge
    (p : iota → ℝ) (hp : ∀ i, 1 ≤ p i) (c : iota → ℝ) :
    finitePowerGauge p c =
      finiteProfileGauge (fun i ↦ NormalizedConvexProfile.power (p i) (hp i)) c := by
  rfl

theorem finitePowerGauge_le_one_iff
    (p : iota → ℝ) (hp : ∀ i, 1 ≤ p i) (c : iota → ℝ) :
    finitePowerGauge p c ≤ 1 ↔ finitePowerModular p c ≤ 1 := by
  rw [finitePowerGauge_eq_profileGauge p hp c,
    finiteProfileGauge_le_one_iff]
  rfl

theorem abs_le_one_of_finitePowerGauge_le_one
    (p : iota → ℝ) (hp : ∀ i, 1 ≤ p i) (c : iota → ℝ)
    (hgauge : finitePowerGauge p c ≤ 1) (i : iota) : |c i| ≤ 1 := by
  rw [finitePowerGauge_eq_profileGauge p hp c] at hgauge
  exact abs_le_one_of_finiteProfileGauge_le_one
    (fun i ↦ NormalizedConvexProfile.power (p i) (hp i)) c hgauge i

theorem finitePowerGauge_le_of_modular_le
    (p : iota → ℝ) (hp : ∀ i, 1 ≤ p i) (c : iota → ℝ)
    {A : ℝ} (hA : 1 ≤ A) (hmodular : finitePowerModular p c ≤ A) :
    finitePowerGauge p c ≤ A := by
  rw [finitePowerGauge_eq_profileGauge p hp c]
  apply finiteProfileGauge_le_of_modular_le
  · exact hA
  · exact hmodular

/-- The forward cutoff estimate transported from modulars to Luxemburg
gauges. -/
theorem finiteProfileGauge_le_one_add_card_mul_of_powerGauge_le_one
    (profile : iota → NormalizedConvexProfile) (c p : iota → ℝ)
    {tau r : ℝ} (hp : ∀ i, 1 ≤ p i) (htau : 0 ≤ tau)
    (hsmall : ∀ i, |c i| < tau → profile i |c i| ≤ tau ^ r)
    (hlarge : ∀ i, tau ≤ |c i| → profile i |c i| ≤ |c i| ^ p i)
    (hpower : finitePowerGauge p c ≤ 1) :
    finiteProfileGauge profile c ≤
      1 + (Fintype.card iota : ℝ) * tau ^ r := by
  have hpowerModular := (finitePowerGauge_le_one_iff p hp c).1 hpower
  have hprofileModular := finiteProfileModular_le_one_add_card_mul
    (normalizedProfileFamily profile) c p htau hsmall hlarge hpowerModular
  apply finiteProfileGauge_le_of_modular_le
  · exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Real.rpow_nonneg htau r))
  · exact hprofileModular

/-- The reverse cutoff estimate transported to the Luxemburg gauge for the
commonly rescaled exponents. -/
theorem finiteRescaledPowerGauge_le_one_add_card_mul_of_profileGauge_le_one
    (profile : iota → NormalizedConvexProfile) (c p : iota → ℝ)
    {tau r gamma : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (hr : 1 ≤ r)
    (hrp : ∀ i, r ≤ p i) (hgamma : 0 ≤ gamma)
    (hlarge : ∀ i, tau ≤ |c i| →
      |c i| ^ ((1 + gamma) * p i) ≤ profile i |c i|)
    (hprofile : finiteProfileGauge profile c ≤ 1) :
    finitePowerGauge (fun i ↦ (1 + gamma) * p i) c ≤
      1 + (Fintype.card iota : ℝ) * tau ^ r := by
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ zero_le_one.trans (hr.trans (hrp i))
  have hq : ∀ i, 1 ≤ (1 + gamma) * p i := by
    intro i
    have hgp : 0 ≤ gamma * p i := mul_nonneg hgamma (hp0 i)
    nlinarith [hr.trans (hrp i)]
  have hprofileModular := (finiteProfileGauge_le_one_iff profile c).1 hprofile
  have hpowerModular := finiteRescaledPowerModular_le_one_add_card_mul
    (normalizedProfileFamily profile) c p htau0 htau1 (zero_le_one.trans hr)
      hrp hgamma (fun i ↦ (profile i).nonneg_abs (c i)) hlarge hprofileModular
  apply finitePowerGauge_le_of_modular_le _ hq
  · exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Real.rpow_nonneg htau0 r))
  · exact hpowerModular

/-- The finite Hölder estimate transported between the two power Luxemburg
gauges. -/
theorem finitePowerGauge_le_card_rpow_of_rescaledGauge_le_one
    [Nonempty iota] (c p : iota → ℝ) {gamma : ℝ}
    (hp : ∀ i, 1 ≤ p i) (hgamma : 0 ≤ gamma)
    (hhigher : finitePowerGauge (fun i ↦ (1 + gamma) * p i) c ≤ 1) :
    finitePowerGauge p c ≤
      (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) := by
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ zero_le_one.trans (hp i)
  have hq : ∀ i, 1 ≤ (1 + gamma) * p i := by
    intro i
    have hgp : 0 ≤ gamma * p i := mul_nonneg hgamma (hp0 i)
    nlinarith [hp i]
  have hhigherModular :=
    (finitePowerGauge_le_one_iff (fun i ↦ (1 + gamma) * p i) hq c).1 hhigher
  have hlowerModular := finitePowerModular_le_card_rpow c p hgamma hhigherModular
  apply finitePowerGauge_le_of_modular_le p hp c
  · have hcard : 1 ≤ (Fintype.card iota : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card iota)
    exact Real.one_le_rpow hcard (div_nonneg hgamma (by positivity))
  · exact hlowerModular

/-- The reverse normalized comparison estimate, including the product of the
cutoff and Hölder constants. -/
theorem finitePowerGauge_le_comparisonConstant_of_profileGauge_le_one
    [Nonempty iota]
    (profile : iota → NormalizedConvexProfile) (c p : iota → ℝ)
    {tau r gamma : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (hr : 1 ≤ r)
    (hrp : ∀ i, r ≤ p i) (hgamma : 0 ≤ gamma)
    (hlarge : ∀ i, tau ≤ |c i| →
      |c i| ^ ((1 + gamma) * p i) ≤ profile i |c i|)
    (hprofile : finiteProfileGauge profile c ≤ 1) :
    finitePowerGauge p c ≤
      (1 + (Fintype.card iota : ℝ) * tau ^ r) *
        (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) := by
  let A : ℝ := 1 + (Fintype.card iota : ℝ) * tau ^ r
  let q : iota → ℝ := fun i ↦ (1 + gamma) * p i
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Real.rpow_nonneg htau0 r))
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hqGauge : finitePowerGauge q c ≤ A := by
    exact finiteRescaledPowerGauge_le_one_add_card_mul_of_profileGauge_le_one
      profile c p htau0 htau1 hr hrp hgamma hlarge hprofile
  let d : iota → ℝ := A⁻¹ • c
  have hqUnit : finitePowerGauge q d ≤ 1 := by
    change gauge (finitePowerUnitBall q) (A⁻¹ • c) ≤ 1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hApos.le)]
    exact (inv_mul_le_one₀ hApos).2 hqGauge
  have hp : ∀ i, 1 ≤ p i := fun i ↦ hr.trans (hrp i)
  have hd := finitePowerGauge_le_card_rpow_of_rescaledGauge_le_one
    d p hp hgamma hqUnit
  change finitePowerGauge p c ≤ A *
    (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma))
  calc
    finitePowerGauge p c = finitePowerGauge p (A • d) := by
      congr 2
      dsimp [d]
      rw [smul_smul, mul_inv_cancel₀ hApos.ne', one_smul]
    _ = A * finitePowerGauge p d := by
      change gauge (finitePowerUnitBall p) (A • d) =
        A * gauge (finitePowerUnitBall p) d
      simpa using gauge_smul_of_nonneg hApos.le d
    _ ≤ A * (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) :=
      mul_le_mul_of_nonneg_left hd hApos.le

end
end Nakano.Analysis
