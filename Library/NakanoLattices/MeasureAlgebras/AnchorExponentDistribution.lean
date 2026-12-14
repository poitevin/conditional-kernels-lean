import NakanoLattices.MeasureAlgebras.CoordinateDistribution
import NakanoLattices.MeasureAlgebras.DyadicMoments
import NakanoLattices.MeasureAlgebras.FiniteDensity
import Mathlib.MeasureTheory.Measure.Comap

/-! The distribution of the restricted exponent for the original weighted measure. -/

namespace NakanoLattices.BooleanNakanoData

open ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {K : CompactNakanoRange} (B : BooleanNakanoData K) (a : B.Space) (ha : 0 ≤ a)

local instance anchorExponentEventsBoolean : BooleanAlgebra (B.AnchorEvents a) :=
  principalIdealBooleanAlgebra (intrinsicSupportEvent B.countableSup B.isLUB_countableSup B.measure a.1)

local notation "D" => B.weightedNakanoData a ha
local notation "β" => booleanStoneUnaryBorelEvaluation
  (BooleanNakanoData.countableSup D) (BooleanNakanoData.isLUB_countableSup D)
  (BooleanNakanoData.measure D) (BooleanNakanoData.exponent D)
local notation "v" => (Subtype.val : K.values → ℝ)
local notation "μ" => BooleanNakanoData.stoneMeasure D
local notation "P" => BooleanNakanoData.representedExponent D
local notation "E" => BooleanNakanoData.linearIsometryEquiv D
local notation "J" => B.ratioIsometry a ha

private theorem exponentSet_measurable : MeasurableSet K.values :=
  K.compact.isClosed.measurableSet

/-- The weighted exponent distribution on the Borel subspace `K`. Its masses
are defined using the restricted exponent on the original relative algebra. -/
def anchorExponentDistribution : Measure K.values :=
  (coordinateDistribution β (D).isLUB_countableSup (D).measure).comap v

/-- The mass of a Borel subset of `K` is the weighted mass of its Boolean value. -/
theorem anchorExponentDistribution_apply {s : Set K.values} (hs : MeasurableSet s) :
    B.anchorExponentDistribution a ha s =
      (B.weightedMeasureData a ha).mass
        ((β).value (v '' s) ((MeasurableEmbedding.subtype_coe exponentSet_measurable).measurableSet_image' hs)) := by
  unfold anchorExponentDistribution
  rw [comap_subtype_coe_apply exponentSet_measurable, coordinateDistribution_apply _ _ _
    ((MeasurableEmbedding.subtype_coe exponentSet_measurable).measurableSet_image' hs)]
  rfl

@[simp] theorem anchorExponentDistribution_univ :
    B.anchorExponentDistribution a ha univ = B.modular a.1 B.exponent := by
  have hfull : (β).value (v '' univ)
      ((MeasurableEmbedding.subtype_coe exponentSet_measurable).measurableSet_image'
        MeasurableSet.univ) = ⊤ :=
    calc
      _ = (β).value K.values exponentSet_measurable := by
        congr 1
        exact image_univ.trans Subtype.range_coe
      _ = ⊤ := (D).exponent_mem
  rw [B.anchorExponentDistribution_apply a ha MeasurableSet.univ, hfull]
  exact B.weightedMeasure_total a ha

instance anchorExponentDistribution_finite :
    IsFiniteMeasure (B.anchorExponentDistribution a ha) where
  measure_univ_lt_top := (B.anchorExponentDistribution_univ a ha).trans_lt a.property

/-- Viewed as a measure on the real line, the original weighted exponent
distribution is the pushforward in the ambient weighted representation. -/
theorem map_anchorExponentDistribution :
    Measure.map v (B.anchorExponentDistribution a ha) =
      Measure.map B.representedExponent (B.anchorWeight a) := by
  let ν := B.anchorWeight a
  let d := B.weightedEventIso a ha
  let d₀ := B.weightedEventIso_bot a ha
  let d₁ := B.weightedEventIso_top a ha
  have heq : coordinateDistribution β (D).isLUB_countableSup (D).measure =
      Measure.map B.representedExponent ν := by
    ext s hs
    rw [coordinateDistribution_apply _ _ _ hs,
      Measure.map_apply B.representedExponent.measurable_toFun hs]
    have h := intrinsicUnaryBorelEvaluation_independent μ (D).eventIso
      (D).eventIso_bot (D).eventIso_top (D).isLUB_countableSup ν d d₀ d₁ (D).exponent hs
    change MeasureAlgebra.mass ν (d ((β).value s hs)) = _
    change (β).value s hs = _ at h
    rw [h]
    let R := intrinsicScalarRepresentation ν d d₀ d₁
    change MeasureAlgebra.mass ν (d (d.symm
      (MeasureAlgebra.ofSet ν ((R (D).exponent : BooleanStonePoint B.Events → ℝ) ⁻¹' s)
        ((R (D).exponent).measurable hs)))) = _
    rw [d.apply_symm_apply, MeasureAlgebra.mass_ofSet]
    apply measure_congr
    exact (B.weightedExponent_rep a ha).mono fun _ hx => congrArg (· ∈ s) hx
  unfold anchorExponentDistribution
  rw [map_comap_subtype_coe exponentSet_measurable, heq]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (ae_map_iff B.representedExponent.measurable_toFun.aemeasurable
    exponentSet_measurable).mpr (Eventually.of_forall B.representedExponent_mem)

private def exponentOnK (x : BooleanStonePoint (D).Events) : K.values :=
  ⟨P x, (D).representedExponent_mem x⟩

private theorem measurable_exponentOnK : Measurable (B.exponentOnK a ha) :=
  (P).measurable_toFun.subtype_mk

private theorem anchorExponentDistribution_eq_map :
    B.anchorExponentDistribution a ha = Measure.map (B.exponentOnK a ha) μ := by
  ext s hs
  rw [B.anchorExponentDistribution_apply a ha hs, Measure.map_apply (B.measurable_exponentOnK a ha) hs]
  let hS := (MeasurableEmbedding.subtype_coe exponentSet_measurable).measurableSet_image' hs
  change (D).measure.mass ((β).value (v '' s) hS) = _
  rw [(D).mass_eq]
  change MeasureAlgebra.mass μ
    ((D).eventIso ((D).eventIso.symm (MeasureAlgebra.ofSet μ
      ((D).scalarIso (D).exponent ⁻¹' (v '' s)) (((D).scalarIso (D).exponent).measurable hS)))) = _
  rw [(D).eventIso.apply_symm_apply, MeasureAlgebra.mass_ofSet]
  apply measure_congr
  filter_upwards [(D).exponent_rep] with x hx
  apply propext
  change (D).scalarIso (D).exponent x ∈ v '' s ↔ B.exponentOnK a ha x ∈ s
  rw [hx]
  exact ⟨fun ⟨y, hy, hxy⟩ => (Subtype.ext hxy : y = B.exponentOnK a ha x) ▸ hy,
    fun h => ⟨B.exponentOnK a ha x, h, rfl⟩⟩

/-- In the weighted representation the ratio isometry sends `t • a` to the
constant `t`, so its modular is the integral of the corresponding power. -/
theorem modular_smul_anchor_eq_weighted_lintegral {t : ℝ} (ht : 0 < t) :
    B.modular (t • a).1 B.exponent = ∫⁻ x, ENNReal.ofReal (t ^ P x) ∂μ := by
  let u : (principalClosedBand a).Space := ⟨a, generator_mem_principalBand a⟩
  have hconst : (E (J u)).1 = AEEqFun.const _ (1 : ℝ) := by
    change (D).scalarIso (J u).1 = _
    rw [B.ratioIsometry_anchor a ha]
    exact intrinsicScalarConst_rep μ (D).eventIso (D).eventIso_bot (D).eventIso_top 1
  calc
    B.modular (t • a).1 B.exponent = (D).modular (J (t • u)).1 (D).exponent :=
      (B.ratioIsometry_modular a ha (t • u)).symm
    _ = (P).modular μ (E (J (t • u))).1 := (D).modular_rep _
    _ = ∫⁻ x, ENNReal.ofReal (t ^ P x) ∂μ := by
      rw [map_smul (J), map_smul (E)]
      change (P).modular μ (t • (E (J u)).1) = _
      have hsmul := AEEqFun.coeFn_smul t ((E (J u)).1)
      rw [hconst] at hsmul ⊢
      unfold Exponent.modular Nakano.Analysis.modular
      apply lintegral_congr_ae
      have hOne : (AEEqFun.const _ (1 : ℝ) : BooleanStonePoint (D).Events →ₘ[μ] ℝ) =ᵐ[μ]
          fun _ => (1 : ℝ) := AEEqFun.coeFn_const _ _
      filter_upwards [hsmul, hOne] with x hx hxOne
      simp only [variablePower, hx, Pi.smul_apply, smul_eq_mul, hxOne, mul_one, abs_of_pos ht,
        ENNReal.ofReal_rpow_of_nonneg ht.le ((P).nonneg x)]

private theorem measurable_exponentPower {t : ℝ} (ht : 0 < t) :
    Measurable (fun q : K.values => t ^ (q : ℝ)) :=
  (Real.continuous_const_rpow ht.ne').measurable.comp measurable_subtype_coe

/-- Chapter 1's scaling identity with the extended nonnegative modular. -/
theorem modular_smul_anchor_eq_lintegral_exponentDistribution {t : ℝ} (ht : 0 < t) :
    B.modular (t • a).1 B.exponent =
      ∫⁻ q, ENNReal.ofReal (t ^ (q : ℝ)) ∂B.anchorExponentDistribution a ha := by
  rw [B.anchorExponentDistribution_eq_map a ha,
    lintegral_map (measurable_exponentPower ht).ennreal_ofReal (B.measurable_exponentOnK a ha)]
  exact B.modular_smul_anchor_eq_weighted_lintegral a ha ht

theorem integrable_exponentPower {t : ℝ} (ht : 0 < t) :
    Integrable (fun q : K.values => t ^ (q : ℝ)) (B.anchorExponentDistribution a ha) := by
  refine ⟨(measurable_exponentPower ht).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun q : K.values => Real.rpow_nonneg ht.le q.val)).mpr ?_⟩
  rw [← B.modular_smul_anchor_eq_lintegral_exponentDistribution a ha ht]
  exact (t • a).property

/-- The real-valued form is the ordinary integral of `t ^ q` over `K`. -/
theorem modular_smul_anchor_toReal_eq_integral_exponentDistribution {t : ℝ} (ht : 0 < t) :
    (B.modular (t • a).1 B.exponent).toReal =
      ∫ q, t ^ (q : ℝ) ∂B.anchorExponentDistribution a ha := by
  rw [B.modular_smul_anchor_eq_lintegral_exponentDistribution a ha ht]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun q : K.values => Real.rpow_nonneg ht.le q.val)
    (measurable_exponentPower ht).aestronglyMeasurable).symm

/-- The modular values at the scales `2^j` determine the original weighted exponent
distribution. The two anchors may come from different measure algebras over the same `K`. -/
theorem anchorExponentDistribution_eq_of_dyadicModular_eq (C : BooleanNakanoData K)
    (b : C.Space) (hb : 0 ≤ b)
    (h : ∀ j : ℕ, B.modular (((2 : ℝ) ^ j) • a).1 B.exponent =
      C.modular (((2 : ℝ) ^ j) • b).1 C.exponent) :
    B.anchorExponentDistribution a ha = C.anchorExponentDistribution b hb := by
  letI : CompactSpace K.values := isCompact_iff_compactSpace.mp K.compact
  apply measure_eq_of_dyadicMoments_eq
  intro j
  have ht : 0 < (2 : ℝ) ^ j := by positivity
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← B.modular_smul_anchor_toReal_eq_integral_exponentDistribution a ha ht,
    ← C.modular_smul_anchor_toReal_eq_integral_exponentDistribution b hb ht, h j]

end
end NakanoLattices.BooleanNakanoData
