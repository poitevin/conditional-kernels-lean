import Nakano.Analysis.FiniteLuxemburg
import Nakano.Analysis.LuxemburgComplete
import Mathlib.Analysis.Convex.Continuous

/-!
# Finite disjoint spans in a Nakano space

This file proves exact finite additivity of the variable-exponent modular on
pairwise-disjoint measurable functions and transports it to the real modular
on the finite-modular Nakano space.  A modular-normalized disjoint family then
defines normalized convex scalar profiles.  The coordinate sum has exactly
the corresponding finite profile modular and its ambient Luxemburg norm is
exactly the finite profile gauge.  For a positive family the coordinate map
is simultaneously a linear equivalence and an order isomorphism onto its
range, and the finite profile comparisons give ambient norm bounds.

The development is measure-theoretic and independent of continuous-logic
syntax.  It supplies the application adapter for the pure finite comparison
results in `FinitePowerComparison` and `FiniteLuxemburg`.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {iota Omega : Type*}

/-- The scalar integrand underlying `variablePower`. -/
def scalarVariablePower (p x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |x| ^ p

@[simp]
theorem scalarVariablePower_zero {p : ℝ} (hp : 0 < p) :
    scalarVariablePower p 0 = 0 := by
  simp [scalarVariablePower, ENNReal.zero_rpow_of_pos hp]

theorem scalarVariablePower_add_of_min_abs_eq_zero
    {p x y : ℝ} (hp : 0 < p) (hdisjoint : min |x| |y| = 0) :
    scalarVariablePower p (x + y) =
      scalarVariablePower p x + scalarVariablePower p y := by
  rcases le_total |x| |y| with hxy | hyx
  · rw [min_eq_left hxy] at hdisjoint
    have hx : x = 0 := abs_eq_zero.mp hdisjoint
    simp [hx, scalarVariablePower, ENNReal.zero_rpow_of_pos hp]
  · rw [min_eq_right hyx] at hdisjoint
    have hy : y = 0 := abs_eq_zero.mp hdisjoint
    simp [hy, scalarVariablePower, ENNReal.zero_rpow_of_pos hp]

theorem variablePower_add_of_min_abs_eq_zero
    (p u v : Omega → ℝ) (omega : Omega) (hp : 0 < p omega)
    (hdisjoint : min |u omega| |v omega| = 0) :
    variablePower p (u + v) omega =
      variablePower p u omega + variablePower p v omega := by
  simpa [variablePower, scalarVariablePower, Pi.add_apply] using
    scalarVariablePower_add_of_min_abs_eq_zero hp hdisjoint

theorem min_abs_mul_eq_zero_of_min_abs_eq_zero
    (a b x y : ℝ) (hdisjoint : min |x| |y| = 0) :
    min |a * x| |b * y| = 0 := by
  rcases le_total |x| |y| with hxy | hyx
  · rw [min_eq_left hxy] at hdisjoint
    have hx : x = 0 := abs_eq_zero.mp hdisjoint
    simp [hx, mul_nonneg (abs_nonneg b) (abs_nonneg y)]
  · rw [min_eq_right hyx] at hdisjoint
    have hy : y = 0 := abs_eq_zero.mp hdisjoint
    simp [hy, mul_nonneg (abs_nonneg a) (abs_nonneg x)]

theorem scalarVariablePower_finset_sum_of_pairwise
    {p : ℝ} (hp : 0 < p) (x : iota → ℝ)
    (hpair : Pairwise fun i j ↦ min |x i| |x j| = 0) (s : Finset iota) :
    scalarVariablePower p (∑ i ∈ s, x i) =
      ∑ i ∈ s, scalarVariablePower p (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalarVariablePower_zero hp]
  | @insert a s ha ih =>
      have hsumDisjoint : min |x a| |∑ i ∈ s, x i| = 0 := by
        by_cases hxa : x a = 0
        · simp [hxa]
        · have hsum : ∑ i ∈ s, x i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hia : a ≠ i := by
              intro hai
              apply ha
              simpa [hai] using hi
            have hmin := hpair hia
            change min |x a| |x i| = 0 at hmin
            by_cases hai : |x a| ≤ |x i|
            · rw [min_eq_left hai] at hmin
              exact False.elim (hxa (abs_eq_zero.mp hmin))
            · rw [min_eq_right (le_of_not_ge hai)] at hmin
              exact abs_eq_zero.mp hmin
          simp [hsum]
      rw [Finset.sum_insert ha, scalarVariablePower_add_of_min_abs_eq_zero hp hsumDisjoint,
        ih, Finset.sum_insert ha]

/-- The absolute value of a finite sum of pairwise-disjoint scalars is the sum
of their absolute values. -/
theorem abs_finset_sum_of_pairwise_min_abs_eq_zero
    (x : iota → ℝ)
    (hpair : Pairwise fun i j ↦ min |x i| |x j| = 0) (s : Finset iota) :
    |∑ i ∈ s, x i| = ∑ i ∈ s, |x i| := by
  have h := scalarVariablePower_finset_sum_of_pairwise
    (p := (1 : ℝ)) (by norm_num) x hpair s
  simp only [scalarVariablePower, ENNReal.rpow_one] at h
  have hreal := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_sum] using hreal

theorem variablePower_finset_sum_of_pairwise
    (p : Omega → ℝ) (u : iota → Omega → ℝ) (omega : Omega)
    (hp : 0 < p omega)
    (hpair : Pairwise fun i j ↦ min |u i omega| |u j omega| = 0)
    (s : Finset iota) :
    variablePower p (fun omega' ↦ ∑ i ∈ s, u i omega') omega =
      ∑ i ∈ s, variablePower p (u i) omega := by
  simpa [variablePower, scalarVariablePower] using
    scalarVariablePower_finset_sum_of_pairwise hp (fun i ↦ u i omega) hpair s

variable [MeasurableSpace Omega]

theorem modular_add_of_disjoint (p : Exponent Omega) (mu : Measure Omega)
    (f g : Omega →ₘ[mu] ℝ) (hdisjoint : |f| ⊓ |g| = 0) :
    p.modular mu (f + g) = p.modular mu f + p.modular mu g := by
  unfold Exponent.modular
  rw [Nakano.Analysis.modular_congr_ae (ae_eq_refl p) (AEEqFun.coeFn_add f g)]
  unfold Nakano.Analysis.modular
  have hzero : ((|f| ⊓ |g| : Omega →ₘ[mu] ℝ) : Omega → ℝ) =ᵐ[mu] 0 := by
    rw [hdisjoint]
    exact AEEqFun.coeFn_zero
  have hpointwise : ∀ᵐ omega ∂mu, min |f omega| |g omega| = 0 := by
    filter_upwards [hzero, AEEqFun.coeFn_inf |f| |g|,
      AEEqFun.coeFn_abs f, AEEqFun.coeFn_abs g] with omega hzero hinf hfabs hgabs
    simpa [hinf, hfabs, hgabs] using hzero
  calc
    (∫⁻ omega, variablePower p (f + g) omega ∂mu) =
        ∫⁻ omega, variablePower p f omega + variablePower p g omega ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [hpointwise] with omega homega
      exact variablePower_add_of_min_abs_eq_zero p f g omega
        (zero_lt_one.trans_le (p.one_le omega)) homega
    _ = (∫⁻ omega, variablePower p f omega ∂mu) +
        ∫⁻ omega, variablePower p g omega ∂mu := by
      rw [lintegral_add_left']
      exact (variablePower_measurable (p := p) (u := f)
        p.measurable_toFun f.measurable p.one_le).aemeasurable

theorem aeEqFun_coe_finset_sum (mu : Measure Omega)
    (u : iota → Omega →ₘ[mu] ℝ) (s : Finset iota) :
    (((∑ i ∈ s, u i : Omega →ₘ[mu] ℝ) : Omega → ℝ)) =ᵐ[mu]
      fun omega ↦ ∑ i ∈ s, u i omega := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (AEEqFun.coeFn_zero :
      (((0 : Omega →ₘ[mu] ℝ) : Omega → ℝ)) =ᵐ[mu] 0)
  | @insert a s ha ih =>
      filter_upwards [AEEqFun.coeFn_add (u a) (∑ i ∈ s, u i), ih] with
        omega hadd hsum
      simpa [Finset.sum_insert ha, hsum] using hadd

theorem ae_pairwise_min_abs_of_pairwise_inf_eq_zero [Fintype iota]
    (mu : Measure Omega) (u : iota → Omega →ₘ[mu] ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0) :
    ∀ᵐ omega ∂mu, Pairwise fun i j ↦ min |u i omega| |u j omega| = 0 := by
  change ∀ᵐ omega ∂mu, ∀ i j, i ≠ j → min |u i omega| |u j omega| = 0
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _omega hne ↦ (hne hij).elim
  · have hzero : (((|u i| ⊓ |u j| : Omega →ₘ[mu] ℝ) : Omega → ℝ)) =ᵐ[mu] 0 := by
      rw [hpair hij]
      exact AEEqFun.coeFn_zero
    filter_upwards [hzero, AEEqFun.coeFn_inf |u i| |u j|,
      AEEqFun.coeFn_abs (u i), AEEqFun.coeFn_abs (u j)] with
        omega hzero hinf hiabs hjabs
    intro _hne
    simpa [hinf, hiabs, hjabs] using hzero

theorem modular_finset_sum_of_pairwise
    [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → Omega →ₘ[mu] ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (s : Finset iota) :
    p.modular mu (∑ i ∈ s, u i) = ∑ i ∈ s, p.modular mu (u i) := by
  classical
  have hpairAE := ae_pairwise_min_abs_of_pairwise_inf_eq_zero mu u hpair
  have hsumAE := aeEqFun_coe_finset_sum mu u s
  unfold Exponent.modular Nakano.Analysis.modular
  calc
    (∫⁻ omega, variablePower p
        (((∑ i ∈ s, u i : Omega →ₘ[mu] ℝ) : Omega → ℝ)) omega ∂mu) =
        ∫⁻ omega, variablePower p (fun omega ↦ ∑ i ∈ s, u i omega) omega ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [hsumAE] with omega hsum
      simp [variablePower, hsum]
    _ = ∫⁻ omega, ∑ i ∈ s, variablePower p (u i) omega ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [hpairAE] with omega hpairOmega
      exact variablePower_finset_sum_of_pairwise p (fun i ↦ (u i : Omega → ℝ))
        omega (zero_lt_one.trans_le (p.one_le omega)) hpairOmega s
    _ = ∑ i ∈ s, ∫⁻ omega, variablePower p (u i) omega ∂mu := by
      rw [lintegral_finset_sum']
      intro i _hi
      exact (variablePower_measurable p.measurable_toFun (u i).measurable p.one_le).aemeasurable

theorem modular_finset_smul_sum_of_pairwise [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → Omega →ₘ[mu] ℝ) (c : iota → ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (s : Finset iota) :
    p.modular mu (∑ i ∈ s, c i • u i) =
      ∑ i ∈ s, p.modular mu (c i • u i) := by
  classical
  let v : iota → Omega →ₘ[mu] ℝ := fun i ↦ c i • u i
  have hpairAE := ae_pairwise_min_abs_of_pairwise_inf_eq_zero mu u hpair
  have hsumAE := aeEqFun_coe_finset_sum mu v s
  have hsmulAE : ∀ᵐ omega ∂mu, ∀ i ∈ s, v i omega = c i * u i omega := by
    rw [Finset.eventually_all]
    intro i _hi
    filter_upwards [AEEqFun.coeFn_smul (c i) (u i)] with omega hsmul
    simpa [v, Pi.smul_apply, smul_eq_mul] using hsmul
  unfold Exponent.modular Nakano.Analysis.modular
  calc
    (∫⁻ omega, variablePower p
        (((∑ i ∈ s, c i • u i : Omega →ₘ[mu] ℝ) : Omega → ℝ)) omega ∂mu) =
        ∫⁻ omega, variablePower p (fun omega ↦ ∑ i ∈ s, c i * u i omega) omega ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [hsumAE, hsmulAE] with omega hsum hsmul
      apply congrArg (fun x ↦ ENNReal.ofReal |x| ^ p omega)
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hsmul i hi
    _ = ∫⁻ omega, ∑ i ∈ s, variablePower p (c i • (u i : Omega → ℝ)) omega ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [hpairAE] with omega hpairOmega
      apply variablePower_finset_sum_of_pairwise p
        (fun i ↦ c i • (u i : Omega → ℝ)) omega
        (zero_lt_one.trans_le (p.one_le omega))
      intro i j hij
      simpa [Pi.smul_apply, smul_eq_mul] using
        min_abs_mul_eq_zero_of_min_abs_eq_zero
          (c i) (c j) (u i omega) (u j omega) (hpairOmega hij)
    _ = ∫⁻ omega, ∑ i ∈ s, variablePower p
        (((c i • u i : Omega →ₘ[mu] ℝ) : Omega → ℝ)) omega ∂mu := by
      apply lintegral_congr_ae
      filter_upwards [hsmulAE] with omega hsmul
      apply Finset.sum_congr rfl
      intro i hi
      unfold variablePower
      apply congrArg (fun x ↦ ENNReal.ofReal |x| ^ p omega)
      simpa [v] using (hsmul i hi).symm
    _ = ∑ i ∈ s, ∫⁻ omega, variablePower p
        (((c i • u i : Omega →ₘ[mu] ℝ) : Omega → ℝ)) omega ∂mu := by
      rw [lintegral_finset_sum']
      intro i _hi
      exact (variablePower_measurable p.measurable_toFun
        (AEEqFun.measurable (c i • u i)) p.one_le).aemeasurable

theorem eq_of_nonneg_of_smul_eq_mul_of_le_one_iff
    {E : Type*} [SMul ℝ E] (f g : E → ℝ)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_smul : ∀ (a : ℝ), 0 ≤ a → ∀ x, f (a • x) = a * f x)
    (hg_smul : ∀ (a : ℝ), 0 ≤ a → ∀ x, g (a • x) = a * g x)
    (hunit : ∀ x, f x ≤ 1 ↔ g x ≤ 1) (x : E) :
    f x = g x := by
  have hle (F G : E → ℝ)
      (hF_nonneg : ∀ y, 0 ≤ F y) (hG_nonneg : ∀ y, 0 ≤ G y)
      (hF_smul : ∀ (a : ℝ), 0 ≤ a → ∀ y, F (a • y) = a * F y)
      (hG_smul : ∀ (a : ℝ), 0 ≤ a → ∀ y, G (a • y) = a * G y)
      (hFGunit : ∀ y, F y ≤ 1 ↔ G y ≤ 1) : F x ≤ G x := by
    by_cases hGzero : G x = 0
    · have hFzero : F x = 0 := by
        by_contra hFzero
        have hFpos : 0 < F x := lt_of_le_of_ne (hF_nonneg x) (Ne.symm hFzero)
        let a : ℝ := 2 * (F x)⁻¹
        have ha : 0 ≤ a := mul_nonneg (by norm_num) (inv_nonneg.mpr hFpos.le)
        have hGunit : G (a • x) ≤ 1 := by
          rw [hG_smul a ha x, hGzero]
          norm_num
        have hFunit := (hFGunit (a • x)).2 hGunit
        rw [hF_smul a ha x] at hFunit
        have haF : a * F x = 2 := by
          dsimp [a]
          rw [mul_assoc, inv_mul_cancel₀ hFpos.ne', mul_one]
        rw [haF] at hFunit
        norm_num at hFunit
      simp [hFzero, hGzero]
    · have hGpos : 0 < G x := lt_of_le_of_ne (hG_nonneg x) (Ne.symm hGzero)
      let a : ℝ := (G x)⁻¹
      have ha : 0 ≤ a := inv_nonneg.mpr hGpos.le
      have hGunit : G (a • x) ≤ 1 := by
        rw [hG_smul a ha x]
        dsimp [a]
        rw [inv_mul_cancel₀ hGpos.ne']
      have hFunit := (hFGunit (a • x)).2 hGunit
      rw [hF_smul a ha x] at hFunit
      exact (inv_mul_le_one₀ hGpos).1 hFunit
  exact le_antisymm
    (hle f g hf_nonneg hg_nonneg hf_smul hg_smul hunit)
    (hle g f hg_nonneg hf_nonneg hg_smul hf_smul fun y ↦ (hunit y).symm)

namespace Exponent

def realModular (p : Exponent Omega) (mu : Measure Omega) (f : p.Space mu) : ℝ :=
  (p.modular mu f).toReal

theorem realModular_nonneg (p : Exponent Omega) (mu : Measure Omega)
    (f : p.Space mu) : 0 ≤ p.realModular mu f :=
  ENNReal.toReal_nonneg

theorem realModular_eq_zero_iff (p : Exponent Omega) (mu : Measure Omega)
    (f : p.Space mu) : p.realModular mu f = 0 ↔ f = 0 := by
  constructor
  · intro hreal
    have hmodular : p.modular mu f = 0 :=
      ((ENNReal.toReal_eq_zero_iff (p.modular mu f)).1 hreal).resolve_right
        (ne_of_lt f.property)
    apply Subtype.ext
    exact (p.modular_eq_zero_iff mu (f : Omega →ₘ[mu] ℝ)).1 hmodular
  · rintro rfl
    simp [realModular, p.modular_zero mu]

theorem norm_le_one_iff_realModular_le_one (p : Exponent Omega)
    (mu : Measure Omega) (f : p.Space mu) :
    ‖f‖ ≤ 1 ↔ p.realModular mu f ≤ 1 := by
  rw [Space.norm_eq_luxemburgGauge,
    p.luxemburgGauge_le_one_iff_modular_le_one]
  unfold realModular
  exact (ENNReal.toReal_le_toReal (ne_of_lt f.property) (by simp)).symm

theorem realModular_convex (p : Exponent Omega) (mu : Measure Omega)
    (f g : p.Space mu) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    p.realModular mu (a • f + b • g) ≤
      a * p.realModular mu f + b * p.realModular mu g := by
  have h := p.modular_convex mu (f : Omega →ₘ[mu] ℝ) (g : Omega →ₘ[mu] ℝ) ha hb hab
  have hleft : p.modular mu (a • (f : Omega →ₘ[mu] ℝ) + b • (g : Omega →ₘ[mu] ℝ)) ≠ ∞ :=
    ne_of_lt (show p.MemFinite mu
      (a • (f : Omega →ₘ[mu] ℝ) + b • (g : Omega →ₘ[mu] ℝ)) from
        (a • f + b • g).property)
  have hright : ENNReal.ofReal a * p.modular mu f +
      ENNReal.ofReal b * p.modular mu g ≠ ∞ := by
    rw [ENNReal.add_ne_top]
    exact ⟨ENNReal.mul_ne_top (by simp) (ne_of_lt f.property),
      ENNReal.mul_ne_top (by simp) (ne_of_lt g.property)⟩
  have hreal := (ENNReal.toReal_le_toReal hleft hright).2 h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hright).1
    (ENNReal.add_ne_top.mp hright).2, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  simpa [realModular, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using hreal

theorem realModular_smul_abs (p : Exponent Omega) (mu : Measure Omega)
    (f : p.Space mu) (a : ℝ) :
    p.realModular mu (a • f) = p.realModular mu (|a| • f) := by
  unfold realModular
  exact congrArg ENNReal.toReal (p.modular_smul_abs mu f a)

theorem realModular_add_of_disjoint (p : Exponent Omega) (mu : Measure Omega)
    (f g : p.Space mu) (hdisjoint : |f| ⊓ |g| = 0) :
    p.realModular mu (f + g) = p.realModular mu f + p.realModular mu g := by
  have hdisjoint' : |f.1| ⊓ |g.1| = 0 := by
    have h := congrArg Subtype.val hdisjoint
    simpa only [Space.coe_abs] using h
  have hmod : p.modular mu ((f + g : p.Space mu) : Omega →ₘ[mu] ℝ) =
      p.modular mu f + p.modular mu g := by
    change p.modular mu (f.1 + g.1) = p.modular mu f.1 + p.modular mu g.1
    exact Nakano.Analysis.modular_add_of_disjoint p mu f g hdisjoint'
  unfold realModular
  rw [hmod]
  rw [ENNReal.toReal_add (ne_of_lt f.property) (ne_of_lt g.property)]

theorem realModular_finset_sum_of_pairwise [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (s : Finset iota) :
    p.realModular mu (∑ i ∈ s, u i) = ∑ i ∈ s, p.realModular mu (u i) := by
  classical
  have hpair' : Pairwise fun i j ↦ |(u i : Omega →ₘ[mu] ℝ)| ⊓ |(u j : Omega →ₘ[mu] ℝ)| = 0 := by
    intro i j hij
    have h := congrArg Subtype.val (hpair hij)
    simpa only [Space.coe_abs] using h
  have hmod : p.modular mu ((∑ i ∈ s, u i : p.Space mu) : Omega →ₘ[mu] ℝ) =
      ∑ i ∈ s, p.modular mu (u i) := by
    rw [(p.finiteModularSubmodule mu).coe_sum u s]
    exact modular_finset_sum_of_pairwise p mu
      (fun i ↦ (u i : Omega →ₘ[mu] ℝ)) hpair' s
  unfold realModular
  rw [hmod, ENNReal.toReal_sum]
  intro i _hi
  exact ne_of_lt (u i).property

theorem realModular_finset_smul_sum_of_pairwise [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (c : iota → ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (s : Finset iota) :
    p.realModular mu (∑ i ∈ s, c i • u i) =
      ∑ i ∈ s, p.realModular mu (c i • u i) := by
  classical
  have hpair' : Pairwise fun i j ↦ |(u i : Omega →ₘ[mu] ℝ)| ⊓ |(u j : Omega →ₘ[mu] ℝ)| = 0 := by
    intro i j hij
    have h := congrArg Subtype.val (hpair hij)
    simpa only [Space.coe_abs] using h
  have hmod : p.modular mu
      (((∑ i ∈ s, c i • u i : p.Space mu) : Omega →ₘ[mu] ℝ)) =
      ∑ i ∈ s, p.modular mu
        (((c i • u i : p.Space mu) : Omega →ₘ[mu] ℝ)) := by
    rw [(p.finiteModularSubmodule mu).coe_sum]
    simpa only [Submodule.coe_smul] using
      modular_finset_smul_sum_of_pairwise p mu
        (fun i ↦ (u i : Omega →ₘ[mu] ℝ)) c hpair' s
  unfold realModular
  rw [hmod, ENNReal.toReal_sum]
  intro i _hi
  exact ne_of_lt (c i • u i).property

/-- The modular profile `a ↦ Θ_p(a u)` of a modular-normalized vector. -/
def normalizedScalarProfile (p : Exponent Omega) (mu : Measure Omega)
    (u : p.Space mu) (hu : p.realModular mu u = 1) :
    NormalizedConvexProfile := by
  let phi : ℝ → ℝ := fun x ↦ p.realModular mu (|x| • u)
  have hconv : ConvexOn ℝ Set.univ phi := by
    refine ⟨convex_univ, ?_⟩
    intro x _hx y _hy a b ha hb hab
    have h := p.realModular_convex mu (x • u) (y • u) ha hb hab
    change phi (a • x + b • y) ≤ a * phi x + b * phi y
    calc
      phi (a • x + b • y) =
          p.realModular mu ((a * x + b * y) • u) := by
        dsimp [phi]
        symm
        exact p.realModular_smul_abs mu u (a * x + b * y)
      _ = p.realModular mu (a • (x • u) + b • (y • u)) := by
        congr 2
        module
      _ ≤ a * p.realModular mu (x • u) + b * p.realModular mu (y • u) := h
      _ = a * phi x + b * phi y := by
        dsimp [phi]
        rw [← p.realModular_smul_abs mu u x,
          ← p.realModular_smul_abs mu u y]
  exact
    { toFun := fun x ↦ p.realModular mu (x • u)
      continuous_abs := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
      nonneg_abs := fun x ↦ p.realModular_nonneg mu (|x| • u)
      map_zero := by simp [realModular, p.modular_zero mu]
      map_one := by simpa using hu
      convex_abs := hconv }

/-- The coordinate sum of a finite family in a Nakano space. -/
def finiteDisjointCombination [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (c : iota → ℝ) : p.Space mu :=
  ∑ i, c i • u i

/-- For a positive pairwise-disjoint family, the coordinate-sum map preserves
absolute values. -/
theorem finiteDisjointCombination_abs [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnonneg : ∀ i, 0 ≤ u i) (c : iota → ℝ) :
    |p.finiteDisjointCombination mu u c| =
      p.finiteDisjointCombination mu u (fun i ↦ |c i|) := by
  apply Subtype.ext
  change |(∑ i, c i • u i : p.Space mu).1| =
    (∑ i, |c i| • u i : p.Space mu).1
  rw [(p.finiteModularSubmodule mu).coe_sum,
    (p.finiteModularSubmodule mu).coe_sum]
  simp only [Submodule.coe_smul]
  apply AEEqFun.ext
  have hpairAE := ae_pairwise_min_abs_of_pairwise_inf_eq_zero mu
    (fun i ↦ (u i : Omega →ₘ[mu] ℝ)) (by
      intro i j hij
      have h := congrArg Subtype.val (hpair hij)
      simpa only [Space.coe_abs] using h)
  have hnonnegAE : ∀ᵐ omega ∂mu, ∀ i,
      0 ≤ (u i : Omega →ₘ[mu] ℝ) omega := by
    rw [ae_all_iff]
    intro i
    have hui : (0 : Omega →ₘ[mu] ℝ) ≤ (u i : Omega →ₘ[mu] ℝ) := by
      exact_mod_cast hnonneg i
    filter_upwards [AEEqFun.coeFn_le.mpr hui,
      (AEEqFun.coeFn_zero :
        (((0 : Omega →ₘ[mu] ℝ) : Omega → ℝ)) =ᵐ[mu] 0)] with omega hui hzero
    simpa [hzero] using hui
  have hleftSum := aeEqFun_coe_finset_sum mu
    (fun i ↦ c i • (u i : Omega →ₘ[mu] ℝ)) Finset.univ
  have hrightSum := aeEqFun_coe_finset_sum mu
    (fun i ↦ |c i| • (u i : Omega →ₘ[mu] ℝ)) Finset.univ
  have hleftSmul : ∀ᵐ omega ∂mu, ∀ i,
      (c i • (u i : Omega →ₘ[mu] ℝ)) omega =
        c i * (u i : Omega →ₘ[mu] ℝ) omega := by
    rw [ae_all_iff]
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using
      AEEqFun.coeFn_smul (c i) (u i : Omega →ₘ[mu] ℝ)
  have hrightSmul : ∀ᵐ omega ∂mu, ∀ i,
      (|c i| • (u i : Omega →ₘ[mu] ℝ)) omega =
        |c i| * (u i : Omega →ₘ[mu] ℝ) omega := by
    rw [ae_all_iff]
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using
      AEEqFun.coeFn_smul |c i| (u i : Omega →ₘ[mu] ℝ)
  filter_upwards [AEEqFun.coeFn_abs
      (∑ i, c i • (u i : Omega →ₘ[mu] ℝ)),
    hleftSum, hrightSum, hleftSmul, hrightSmul, hpairAE, hnonnegAE] with
      omega habs hleft hright hleftSmul hrightSmul hpairOmega hnonnegOmega
  rw [habs, hleft, hright]
  calc
    |∑ i, (c i • (u i : Omega →ₘ[mu] ℝ)) omega| =
        ∑ i, |(c i • (u i : Omega →ₘ[mu] ℝ)) omega| := by
      apply abs_finset_sum_of_pairwise_min_abs_eq_zero
      intro i j hij
      rw [hleftSmul i, hleftSmul j]
      exact min_abs_mul_eq_zero_of_min_abs_eq_zero
        (c i) (c j) ((u i : Omega →ₘ[mu] ℝ) omega)
          ((u j : Omega →ₘ[mu] ℝ) omega) (hpairOmega hij)
    _ = ∑ i, (|c i| • (u i : Omega →ₘ[mu] ℝ)) omega := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [hleftSmul i, hrightSmul i, abs_mul,
        abs_of_nonneg (hnonnegOmega i)]

/-- The coordinate-sum map associated with a finite family in a Nakano
space. -/
def finiteDisjointCombinationLinearMap [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu) :
    (iota → ℝ) →ₗ[ℝ] p.Space mu where
  toFun := p.finiteDisjointCombination mu u
  map_add' := by
    intro c d
    simp [finiteDisjointCombination, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a c
    simp [finiteDisjointCombination, Finset.smul_sum, smul_smul]

@[simp]
theorem finiteDisjointCombinationLinearMap_apply [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (c : iota → ℝ) :
    p.finiteDisjointCombinationLinearMap mu u c =
      p.finiteDisjointCombination mu u c :=
  rfl

/-- The family of normalized scalar profiles attached to a modular-normalized
finite family. -/
def finiteDisjointProfile [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1) :
    iota → NormalizedConvexProfile :=
  fun i ↦ p.normalizedScalarProfile mu (u i) (hnormalized i)

/-- Exact identification of the ambient modular on a pairwise-disjoint
coordinate sum with its finite scalar-profile modular. -/
theorem realModular_finiteDisjointCombination_eq_profileModular
    [Fintype iota] (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → p.Space mu) (c : iota → ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1) :
    p.realModular mu (p.finiteDisjointCombination mu u c) =
      finiteProfileModular
        (normalizedProfileFamily (p.finiteDisjointProfile mu u hnormalized)) c := by
  rw [finiteDisjointCombination,
    p.realModular_finset_smul_sum_of_pairwise mu u c hpair Finset.univ]
  unfold finiteProfileModular normalizedProfileFamily
  apply Finset.sum_congr rfl
  intro i _hi
  exact p.realModular_smul_abs mu (u i) (c i)

/-- The ambient Luxemburg norm on a pairwise-disjoint coordinate sum is the
finite Luxemburg gauge of its scalar profiles. -/
theorem norm_finiteDisjointCombination_eq_profileGauge
    [Fintype iota] (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → p.Space mu) (c : iota → ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1) :
    ‖p.finiteDisjointCombination mu u c‖ =
      finiteProfileGauge (p.finiteDisjointProfile mu u hnormalized) c := by
  apply eq_of_nonneg_of_smul_eq_mul_of_le_one_iff
      (fun d ↦ ‖p.finiteDisjointCombination mu u d‖)
      (finiteProfileGauge (p.finiteDisjointProfile mu u hnormalized))
  · exact fun _ ↦ norm_nonneg _
  · exact fun _ ↦ gauge_nonneg _
  · intro a ha d
    have hcombination : p.finiteDisjointCombination mu u (a • d) =
        a • p.finiteDisjointCombination mu u d := by
      simp [finiteDisjointCombination, Finset.smul_sum, smul_smul]
    rw [hcombination, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  · intro a ha d
    unfold finiteProfileGauge
    exact gauge_smul_of_nonneg ha d
  · intro d
    calc
      ‖p.finiteDisjointCombination mu u d‖ ≤ 1 ↔
          p.realModular mu (p.finiteDisjointCombination mu u d) ≤ 1 :=
        p.norm_le_one_iff_realModular_le_one mu _
      _ ↔ finiteProfileModular
          (normalizedProfileFamily (p.finiteDisjointProfile mu u hnormalized)) d ≤ 1 := by
        rw [p.realModular_finiteDisjointCombination_eq_profileModular
          mu u d hpair hnormalized]
      _ ↔ finiteProfileGauge (p.finiteDisjointProfile mu u hnormalized) d ≤ 1 :=
        (finiteProfileGauge_le_one_iff _ _).symm

/-- The forward finite-profile comparison estimate, transported to the
ambient norm of a disjoint Nakano coordinate sum. -/
theorem norm_finiteDisjointCombination_le_one_add_card_mul_of_powerGauge_le_one
    [Fintype iota] (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → p.Space mu) (c q : iota → ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1)
    {tau r : ℝ} (hq : ∀ i, 1 ≤ q i) (htau : 0 ≤ tau)
    (hsmall : ∀ i, |c i| < tau →
      (p.finiteDisjointProfile mu u hnormalized) i |c i| ≤ tau ^ r)
    (hlarge : ∀ i, tau ≤ |c i| →
      (p.finiteDisjointProfile mu u hnormalized) i |c i| ≤ |c i| ^ q i)
    (hpower : finitePowerGauge q c ≤ 1) :
    ‖p.finiteDisjointCombination mu u c‖ ≤
      1 + (Fintype.card iota : ℝ) * tau ^ r := by
  rw [p.norm_finiteDisjointCombination_eq_profileGauge
    mu u c hpair hnormalized]
  exact finiteProfileGauge_le_one_add_card_mul_of_powerGauge_le_one
    (p.finiteDisjointProfile mu u hnormalized) c q hq htau
      hsmall hlarge hpower

/-- The reverse finite-profile comparison estimate, transported from the
ambient unit ball of a disjoint Nakano coordinate sum. -/
theorem finitePowerGauge_le_comparisonConstant_of_norm_finiteDisjointCombination_le_one
    [Fintype iota] [Nonempty iota]
    (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → p.Space mu) (c q : iota → ℝ)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1)
    {tau r gamma : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (hr : 1 ≤ r)
    (hrq : ∀ i, r ≤ q i) (hgamma : 0 ≤ gamma)
    (hlarge : ∀ i, tau ≤ |c i| →
      |c i| ^ ((1 + gamma) * q i) ≤
        (p.finiteDisjointProfile mu u hnormalized) i |c i|)
    (hnorm : ‖p.finiteDisjointCombination mu u c‖ ≤ 1) :
    finitePowerGauge q c ≤
      (1 + (Fintype.card iota : ℝ) * tau ^ r) *
        (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) := by
  apply finitePowerGauge_le_comparisonConstant_of_profileGauge_le_one
    (p.finiteDisjointProfile mu u hnormalized) c q htau0 htau1 hr hrq
      hgamma hlarge
  rw [← p.norm_finiteDisjointCombination_eq_profileGauge
    mu u c hpair hnormalized]
  exact hnorm

/-- The two unit-ball bounds needed for the normalized finite-dimensional
comparison, after imposing the manuscript's final distortion inequality. -/
theorem finiteDisjointComparison_of_profileWindows
    [Fintype iota] [Nonempty iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1)
    (q : iota → ℝ) {tau r gamma epsilon : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) (hr : 1 ≤ r)
    (hrq : ∀ i, r ≤ q i) (hgamma : 0 ≤ gamma)
    (hsmall : ∀ i x, |x| < tau →
      (p.finiteDisjointProfile mu u hnormalized) i |x| ≤ tau ^ r)
    (hforwardLarge : ∀ i x, tau ≤ |x| →
      (p.finiteDisjointProfile mu u hnormalized) i |x| ≤ |x| ^ q i)
    (hreverseLarge : ∀ i x, tau ≤ |x| →
      |x| ^ ((1 + gamma) * q i) ≤
        (p.finiteDisjointProfile mu u hnormalized) i |x|)
    (hconstant :
      (1 + (Fintype.card iota : ℝ) * tau ^ r) *
        (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) ≤
          1 + epsilon) :
    (∀ c, finitePowerGauge q c ≤ 1 →
      ‖p.finiteDisjointCombination mu u c‖ ≤ 1 + epsilon) ∧
    (∀ c, ‖p.finiteDisjointCombination mu u c‖ ≤ 1 →
      finitePowerGauge q c ≤ 1 + epsilon) := by
  have hq : ∀ i, 1 ≤ q i := fun i ↦ hr.trans (hrq i)
  have hcard : 1 ≤ (Fintype.card iota : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card iota)
  have hexponent : 0 ≤ gamma / (1 + gamma) :=
    div_nonneg hgamma (by positivity)
  have hfactor : 1 ≤
      (Fintype.card iota : ℝ) ^ (gamma / (1 + gamma)) :=
    Real.one_le_rpow hcard hexponent
  have hbase : 0 ≤ 1 + (Fintype.card iota : ℝ) * tau ^ r := by
    positivity
  constructor
  · intro c hpower
    have hforward :=
      p.norm_finiteDisjointCombination_le_one_add_card_mul_of_powerGauge_le_one
        mu u c q hpair hnormalized hq htau0
          (fun i hi ↦ hsmall i (c i) hi)
          (fun i hi ↦ hforwardLarge i (c i) hi) hpower
    exact hforward.trans <|
      (le_mul_of_one_le_right hbase hfactor).trans hconstant
  · intro c hnorm
    exact (p.finitePowerGauge_le_comparisonConstant_of_norm_finiteDisjointCombination_le_one
      mu u c q hpair hnormalized htau0 htau1 hr hrq hgamma
        (fun i hi ↦ hreverseLarge i (c i) hi) hnorm).trans hconstant

/-- Modular normalization and disjointness make the coordinate-sum map
injective. -/
theorem finiteDisjointCombinationLinearMap_injective
    [Fintype iota] (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1) :
    Function.Injective (p.finiteDisjointCombinationLinearMap mu u) := by
  intro c d hcd
  have hmapZero : p.finiteDisjointCombination mu u (c - d) = 0 := by
    change p.finiteDisjointCombinationLinearMap mu u (c - d) = 0
    rw [map_sub, hcd, sub_self]
  have hnormGauge := p.norm_finiteDisjointCombination_eq_profileGauge
    mu u (c - d) hpair hnormalized
  rw [hmapZero, norm_zero] at hnormGauge
  have hcoeffZero : c - d = 0 :=
    (finiteProfileGauge_eq_zero_iff
      (p.finiteDisjointProfile mu u hnormalized) (c - d)).1 hnormGauge.symm
  exact sub_eq_zero.mp hcoeffZero

/-- The coordinate linear equivalence onto the span of a modular-normalized
pairwise-disjoint finite family. -/
def finiteDisjointCombinationLinearEquiv
    [Fintype iota] (p : Exponent Omega) (mu : Measure Omega)
    (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1) :
    (iota → ℝ) ≃ₗ[ℝ] (p.finiteDisjointCombinationLinearMap mu u).range :=
  LinearEquiv.ofInjective (p.finiteDisjointCombinationLinearMap mu u)
    (p.finiteDisjointCombinationLinearMap_injective mu u hpair hnormalized)

/-- Positivity of a coordinate sum over a positive normalized disjoint family
is exactly coordinatewise positivity. -/
theorem finiteDisjointCombination_nonneg_iff [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1)
    (hnonneg : ∀ i, 0 ≤ u i) (c : iota → ℝ) :
    0 ≤ p.finiteDisjointCombination mu u c ↔ ∀ i, 0 ≤ c i := by
  constructor
  · intro hc
    have habsCombination :
        |p.finiteDisjointCombination mu u c| =
          p.finiteDisjointCombination mu u c := abs_of_nonneg hc
    have hmapEq : p.finiteDisjointCombinationLinearMap mu u |c| =
        p.finiteDisjointCombinationLinearMap mu u c := by
      simpa only [finiteDisjointCombinationLinearMap_apply] using
        (p.finiteDisjointCombination_abs mu u hpair hnonneg c).symm.trans
          habsCombination
    have hcabs : |c| = c :=
      p.finiteDisjointCombinationLinearMap_injective mu u hpair hnormalized hmapEq
    exact fun i ↦ abs_eq_self.mp (congrFun hcabs i)
  · intro hc
    unfold finiteDisjointCombination
    exact Finset.sum_nonneg fun i _hi ↦ smul_nonneg (hc i) (hnonneg i)

/-- The coordinate-sum map over a positive normalized disjoint family
reflects and preserves the coordinatewise order. -/
theorem finiteDisjointCombination_le_iff [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1)
    (hnonneg : ∀ i, 0 ≤ u i) (c d : iota → ℝ) :
    p.finiteDisjointCombination mu u c ≤
      p.finiteDisjointCombination mu u d ↔ c ≤ d := by
  rw [← sub_nonneg]
  change 0 ≤ p.finiteDisjointCombinationLinearMap mu u d -
      p.finiteDisjointCombinationLinearMap mu u c ↔ c ≤ d
  rw [← map_sub]
  change 0 ≤ p.finiteDisjointCombination mu u (d - c) ↔ c ≤ d
  rw [p.finiteDisjointCombination_nonneg_iff mu u hpair hnormalized hnonneg]
  constructor
  · intro h i
    exact sub_nonneg.mp (h i)
  · intro h i
    exact sub_nonneg.mpr (h i)

/-- The order isomorphism onto the disjoint coordinate span.  It has the same
underlying equivalence as `finiteDisjointCombinationLinearEquiv`. -/
def finiteDisjointCombinationOrderIso [Fintype iota]
    (p : Exponent Omega) (mu : Measure Omega) (u : iota → p.Space mu)
    (hpair : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0)
    (hnormalized : ∀ i, p.realModular mu (u i) = 1)
    (hnonneg : ∀ i, 0 ≤ u i) :
    (iota → ℝ) ≃o (p.finiteDisjointCombinationLinearMap mu u).range where
  toEquiv := (p.finiteDisjointCombinationLinearEquiv
    mu u hpair hnormalized).toEquiv
  map_rel_iff' := by
    intro c d
    change p.finiteDisjointCombination mu u c ≤
        p.finiteDisjointCombination mu u d ↔ c ≤ d
    exact p.finiteDisjointCombination_le_iff
      mu u hpair hnormalized hnonneg c d

end Exponent

end

end Nakano.Analysis
