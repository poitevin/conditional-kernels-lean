import ConditionalKernelsNondividing.FixedAnchorEvents
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Modular preservation fixes the exponent cuts of a fixed Nakano anchor. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

private theorem modular_two_smul_eq_lintegral (y : p.Space μ) :
    p.modular μ ((2 : ℝ) • y).1 =
      ∫⁻ ω, (2 : ℝ≥0∞) ^ p ω * variablePower p y.1 ω ∂μ := by
  change (∫⁻ ω, variablePower p ((2 : ℝ) • y.1 : Ω →ₘ[μ] ℝ) ω ∂μ) = _
  apply lintegral_congr_ae
  filter_upwards [AEEqFun.coeFn_smul (2 : ℝ) y.1] with ω hω
  calc
    variablePower p ((2 : ℝ) • y.1 : Ω →ₘ[μ] ℝ) ω =
        variablePower p ((2 : ℝ) • (y.1 : Ω → ℝ)) ω := by rw [variablePower, variablePower, hω]
    _ = _ := by
      simpa using variablePower_smul (p : Ω → ℝ) (y.1 : Ω → ℝ) ω
        (by norm_num : 0 ≤ (2 : ℝ)) (p.nonneg ω)

private theorem const_mul_modular_eq_lintegral (y : p.Space μ) (c : ℝ≥0∞) :
    c * p.modular μ y.1 = ∫⁻ ω, c * variablePower p y.1 ω ∂μ :=
  (lintegral_const_mul c (variablePower_measurable p.measurable_toFun y.1.measurable p.one_le)).symm

/-- A positive vector is supported where the exponent is at least `r`
exactly when every smaller positive vector passes the modular comparison
at scale two. -/
theorem ae_vanishes_below_exponent_iff_modular (x : p.Space μ) (hx : 0 ≤ x) (r : ℝ) :
    (∀ᵐ ω ∂μ, p ω < r → x.1 ω = 0) ↔
      ∀ y : p.Space μ, 0 ≤ y → y ≤ x →
        (2 : ℝ≥0∞) ^ r * p.modular μ y.1 ≤ p.modular μ ((2 : ℝ) • y).1 := by
  constructor
  · intro h y hy hyx
    rw [modular_two_smul_eq_lintegral, const_mul_modular_eq_lintegral]
    apply lintegral_mono_ae
    filter_upwards [h, ae_nonneg_of_nakano_nonneg hy,
      AEEqFun.coeFn_le.mpr (show y.1 ≤ x.1 from hyx)] with ω hxω hyω hle
    by_cases hpr : r ≤ p ω
    · exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hpr) _
    · have hzero : y.1 ω = 0 := (hle.trans_eq (hxω (lt_of_not_ge hpr))).antisymm hyω
      simp [variablePower, hzero, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]
  · intro h
    let s : Set Ω := {ω | p ω < r}
    have hs : MeasurableSet s := measurableSet_lt p.measurable_toFun measurable_const
    let d := Exponent.Space.indicatorPart p x s hs
    have hd0 : 0 ≤ d := Exponent.Space.indicatorPart_nonneg p hx s hs
    have hdx : d ≤ x := Exponent.Space.indicatorPart_le p hx s hs
    let F (ω : Ω) := (2 : ℝ≥0∞) ^ p ω * variablePower p d.1 ω
    let G (ω : Ω) := (2 : ℝ≥0∞) ^ r * variablePower p d.1 ω
    have hF : (∫⁻ ω, F ω ∂μ) = p.modular μ ((2 : ℝ) • d).1 :=
      (modular_two_smul_eq_lintegral d).symm
    have hG : (∫⁻ ω, G ω ∂μ) = (2 : ℝ≥0∞) ^ r * p.modular μ d.1 :=
      (const_mul_modular_eq_lintegral d _).symm
    have hGF : (∫⁻ ω, G ω ∂μ) ≤ ∫⁻ ω, F ω ∂μ := by
      rw [hG, hF]
      exact h d hd0 hdx
    have hFG : F ≤ᵐ[μ] G := by
      filter_upwards [aeIndicator_coeFn s hs x.1] with ω hω
      change d.1 ω = _ at hω
      by_cases hmem : ω ∈ s
      · exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          (show p ω < r from hmem).le) _
      · have hz := hω.trans (indicator_of_notMem hmem _)
        simp [F, G, variablePower, hz, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (p.one_le ω))]
    have hGmeas : Measurable G := measurable_const.mul
      (variablePower_measurable p.measurable_toFun d.1.measurable p.one_le)
    have heq : F =ᵐ[μ] G := ae_eq_of_ae_le_of_lintegral_le hFG
      (hF.trans_ne (ne_of_lt ((2 : ℝ) • d : p.Space μ).property)) hGmeas.aemeasurable hGF
    filter_upwards [heq, aeIndicator_coeFn s hs x.1] with ω heω hdω hpω
    change d.1 ω = _ at hdω
    rw [indicator_of_mem (show ω ∈ s from hpω)] at hdω
    by_contra hzero
    have hw0 : variablePower p d.1 ω ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hdω.symm ▸ hzero)))
        (p.nonneg ω)).ne'
    have hwfin : variablePower p d.1 ω ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (p.nonneg ω) ENNReal.ofReal_ne_top
    have hlt : F ω < G ω := ENNReal.mul_lt_mul_left hw0 hwfin
      (ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simp) hpω)
    exact hlt.ne heω

/-- The part of an anchor on the closed upper cut of the exponent. -/
noncomputable def anchorExponentCut (a : p.Space μ) (r : ℝ) : p.Space μ :=
  Exponent.Space.indicatorPart p a {ω | r ≤ p ω}
    (measurableSet_le measurable_const p.measurable_toFun)

private theorem isGreatest_anchorExponentCut (a : p.Space μ) (ha : 0 ≤ a) (r : ℝ) :
    IsGreatest {x : p.Space μ | 0 ≤ x ∧ x ≤ a ∧
      ∀ y : p.Space μ, 0 ≤ y → y ≤ x →
        (2 : ℝ≥0∞) ^ r * p.modular μ y.1 ≤ p.modular μ ((2 : ℝ) • y).1}
      (anchorExponentCut a r) := by
  let s : Set Ω := {ω | r ≤ p ω}
  have hs : MeasurableSet s := measurableSet_le measurable_const p.measurable_toFun
  let c := anchorExponentCut a r
  have hc0 : 0 ≤ c := Exponent.Space.indicatorPart_nonneg p ha s hs
  have hca : c ≤ a := Exponent.Space.indicatorPart_le p ha s hs
  have hc : ∀ᵐ ω ∂μ, p ω < r → c.1 ω = 0 := by
    filter_upwards [aeIndicator_coeFn s hs a.1] with ω hω hpω
    exact hω.trans (indicator_of_notMem (show ω ∉ s from hpω.not_ge) _)
  refine ⟨⟨hc0, hca, (ae_vanishes_below_exponent_iff_modular c hc0 r).mp hc⟩, ?_⟩
  rintro x ⟨hx0, hxa, hx⟩
  apply AEEqFun.coeFn_le.mp
  filter_upwards [(ae_vanishes_below_exponent_iff_modular x hx0 r).mpr hx,
    AEEqFun.coeFn_le.mpr (show x.1 ≤ a.1 from hxa), aeIndicator_coeFn s hs a.1] with ω hxω hle hcω
  change x.1 ω ≤ c.1 ω
  change c.1 ω = _ at hcω
  rw [hcω]
  by_cases hmem : ω ∈ s
  · rw [indicator_of_mem hmem]
    exact hle
  · rw [indicator_of_notMem hmem, hxω (lt_of_not_ge hmem)]

/-- An onto modular-preserving lattice isometry fixing an anchor also fixes
each of its exponent cuts. -/
theorem map_anchorExponentCut_eq (J : LatticeLinearIsometry (p.Space μ) (p.Space μ))
    (hJ : Function.Surjective J) (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a) (r : ℝ) :
    J (anchorExponentCut a r) = anchorExponentCut a r := by
  let D : Set (p.Space μ) := {x | 0 ≤ x ∧ x ≤ a ∧
    ∀ y : p.Space μ, 0 ≤ y → y ≤ x →
      (2 : ℝ≥0∞) ^ r * p.modular μ y.1 ≤ p.modular μ ((2 : ℝ) • y).1}
  let c := anchorExponentCut a r
  have hc : IsGreatest D c := isGreatest_anchorExponentCut a ha r
  have hzero (x : p.Space μ) : 0 ≤ J x ↔ 0 ≤ x := by
    simpa only [J.map_zero] using (nakanoIsometry_map_le_iff J (x := 0) (y := x))
  have hbound (x : p.Space μ) : J x ≤ a ↔ x ≤ a := by
    simpa only [hJa] using (nakanoIsometry_map_le_iff J (x := x) (y := a))
  have hmoment (y : p.Space μ) :
      (2 : ℝ≥0∞) ^ r * p.modular μ (J y).1 ≤ p.modular μ ((2 : ℝ) • J y).1 ↔
        (2 : ℝ≥0∞) ^ r * p.modular μ y.1 ≤ p.modular μ ((2 : ℝ) • y).1 := by
    rw [← J.map_smul, hmod, hmod]
  have hD (x : p.Space μ) : x ∈ D ↔ J x ∈ D := by
    constructor
    · rintro ⟨hx0, hxa, hx⟩
      refine ⟨(hzero x).mpr hx0, (hbound x).mpr hxa, ?_⟩
      intro z hz0 hzx
      obtain ⟨y, rfl⟩ := hJ z
      exact (hmoment y).mpr (hx y ((hzero y).mp hz0) ((nakanoIsometry_map_le_iff J).mp hzx))
    · rintro ⟨hx0, hxa, hx⟩
      refine ⟨(hzero x).mp hx0, (hbound x).mp hxa, ?_⟩
      intro y hy0 hyx
      exact (hmoment y).mp (hx (J y) ((hzero y).mpr hy0) ((nakanoIsometry_map_le_iff J).mpr hyx))
  apply le_antisymm (hc.2 ((hD c).mp hc.1))
  obtain ⟨y, hy⟩ := hJ c
  have hyD : y ∈ D := (hD y).mpr (hy.symm ▸ hc.1)
  calc
    c = J y := hy.symm
    _ ≤ J c := (nakanoIsometry_map_le_iff J).mpr (hc.2 hyD)

/-- The exponent restricted to the anchor support is measurable in the
σ-algebra of fixed anchor components. -/
theorem measurable_exponent_fixedAnchorEvents
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ)) (hJ : Function.Surjective J)
    (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a) :
    Measurable[fixedAnchorEvents J hJ a ha hJa] ({ω | 0 < a.1 ω}.indicator p) := by
  have hcuts (r : ℝ) : MeasurableSet[fixedAnchorEvents J hJ a ha hJa] {ω | r ≤ p ω} :=
    ⟨measurableSet_le measurable_const p.measurable_toFun, map_anchorExponentCut_eq J hJ hmod a ha hJa r⟩
  have he := measurableSet_posSupport_fixedAnchorEvents J hJ a ha hJa
  letI : MeasurableSpace Ω := fixedAnchorEvents J hJ a ha hJa
  have hp : Measurable (p : Ω → ℝ) := measurable_of_Iio fun r => by
    rw [← compl_Ici]
    exact (hcuts r).compl
  exact hp.indicator he

/-- The full anchored conditioning algebra consists of fixed anchor parts
when the isometry preserves the modular and fixes the parameters. -/
theorem anchorConditioning_le_fixedAnchorEvents_of_modular {ι : Type*}
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ)) (hJ : Function.Surjective J)
    (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a)
    (b : ι → p.Space μ) (hJb : ∀ i, J (b i) = b i) :
    anchorConditioning a.1 p (fun i ω => (b i).1 ω) ≤ fixedAnchorEvents J hJ a ha hJa :=
  anchorConditioning_le_fixedAnchorEvents J hJ a ha hJa b hJb
    (measurable_exponent_fixedAnchorEvents J hJ hmod a ha hJa)

/-- The norm closure of the bounded conditioning-measurable multiples
of a fixed anchor is pointwise fixed. -/
theorem map_eq_of_mem_closure_conditioningMultiples {ι : Type*}
    (J : LatticeLinearIsometry (p.Space μ) (p.Space μ)) (hJ : Function.Surjective J)
    (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a)
    (b : ι → p.Space μ) (hJb : ∀ i, J (b i) = b i) {f : p.Space μ}
    (hf : f ∈ closure (boundedAnchorMultiples a (anchorConditioning a.1 p (fun i ω => (b i).1 ω)))) :
    J f = f := by
  have hm := anchorConditioning_le_ambient a.1.measurable p.measurable_toFun
    (fun i => (b i).1.measurable)
  have hfixed := anchorConditioning_le_fixedAnchorEvents_of_modular J hJ hmod a ha hJa b hJb
  obtain ⟨hfBand, r, hr, hratio⟩ :=
    (mem_closure_boundedAnchorMultiples_iff hm (ae_nonneg_of_nakano_nonneg ha)).mp hf
  exact map_eq_of_measurable_anchorRatio J hJ a ha hJa hfBand (hr.mono hfixed le_rfl) hratio

end ConditionalKernelsNondividing
