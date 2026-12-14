import NakanoLattices.CanonicalBases.NormalizedLebesgueCopies
import NakanoLattices.Conditioning.ConditionalEventAgreement
import NakanoLattices.Conditioning.ConditionalExponentHalving
import NakanoLattices.Conditioning.IndicatorQuantiles
import NakanoLattices.Conditioning.ConditionalQuantileEquivariance
import NakanoLattices.ParameterBands.TwoEventScalar
import NakanoLattices.CanonicalBases.ConditionalSlices

/-! The Bernoulli laws and slice table in the one-vector nonalgebraicity example. -/

namespace NakanoLattices.NormalizedLebesgueProduct

open Axioms2 BooleanNakanoSpace ConditionalKernelsNondividing MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

section Product

variable {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W]
  (μ : Measure Z) (ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

local notation "ρ" => μ.prod ν
local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance : BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance : Min (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toLattice.toSemilatticeInf.toMin
local notation "β" => canonicalCoordinate ρ
local notation "π" => firstCoordinate ρ
local notation "M" => coordinateModelMeasureData ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "hj" => coordinateModelCountableSup_isLUB ρ
local notation "H" => firstCoordinateSubalgebra ρ
local notation "hH" => firstCoordinateSubalgebra_countableSupClosed ρ
local notation "hfin" => MeasureAlgebra.mass_ne_top ρ ⊤
local notation "Pr" => booleanEventProbability M hfin H hH
local notation "χ" => booleanScalarIndicator j hj
local notation "Q" => booleanConditionalLowerQuantile M hfin H hH

/-- A cylinder test records the exact mass on which the rectangle indicator is one. -/
theorem rectangle_inter_cylinder_mass {V U : Set Z} {S : Set W}
    (hV : MeasurableSet V) (hU : MeasurableSet U) (hS : MeasurableSet S) :
    (M).mass ((π).value V hV ⊓ (β).value (U ×ˢ S) (hU.prod hS)) =
      μ (V ∩ U) * ν S := by
  change (M).mass ((β).value (Prod.fst ⁻¹' V) (measurable_fst hV) ⊓ _) = _
  rw [← (β).map_inter hj _ _ (measurable_fst hV) (hU.prod hS)]
  have hset : (Prod.fst ⁻¹' V) ∩ (U ×ˢ S) = (V ∩ U) ×ˢ S := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  change MeasureAlgebra.mass ρ (MeasureAlgebra.ofSet ρ ((Prod.fst ⁻¹' V) ∩ (U ×ˢ S))
    ((measurable_fst hV).inter (hU.prod hS))) = _
  rw [MeasureAlgebra.mass_ofSet, hset, Measure.prod_prod]

private theorem cylinder_inter_rectangle {U : Set Z} {S : Set W}
    (hU : MeasurableSet U) (hS : MeasurableSet S) :
    (π).value U hU ⊓ (β).value (univ ×ˢ S) (MeasurableSet.univ.prod hS) =
      (β).value (U ×ˢ S) (hU.prod hS) := by
  change (β).value (Prod.fst ⁻¹' U) (measurable_fst hU) ⊓ _ = _
  rw [← (β).map_inter hj _ _ (measurable_fst hU) (MeasurableSet.univ.prod hS)]
  congr 1
  ext x
  simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and]

private theorem fullRectangle_probability_half {S : Set W}
    (hS : MeasurableSet S) (hhalf : ν S = 1 / 2) :
    Pr ((β).value (univ ×ˢ S) (MeasurableSet.univ.prod hS)) = booleanScalarConst j hj (1 / 2) := by
  apply (booleanEventProbability_eq_half_iff M hfin H hH _).mpr
  intro d hd
  obtain ⟨V, hV, rfl⟩ := (mem_firstCoordinateSubalgebra_iff ρ d).mp hd
  rw [rectangle_inter_cylinder_mass μ ν hV MeasurableSet.univ hS, inter_univ, hhalf]
  change μ V * (1 / 2) = (1 / 2) * MeasureAlgebra.mass ρ
    (MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' V) (measurable_fst hV))
  rw [MeasureAlgebra.mass_ofSet, measurePreserving_fst.measure_preimage hV.nullMeasurableSet, mul_comm]

/-- The conditional mass at one is one half on the first-coordinate event
`U`, and zero on its complement. -/
theorem rectangle_probability_half {U : Set Z} {S : Set W}
    (hU : MeasurableSet U) (hS : MeasurableSet S) (hhalf : ν S = 1 / 2) :
    Pr ((β).value (U ×ˢ S) (hU.prod hS)) =
      booleanScalarMul j hj (χ ((π).value U hU)) (booleanScalarConst j hj (1 / 2)) := by
  rw [← cylinder_inter_rectangle μ ν hU hS,
    booleanEventProbability_inf_of_mem M hfin H hH _ _
      ((mem_firstCoordinateSubalgebra_iff ρ _).mpr ⟨U, hU, rfl⟩),
    fullRectangle_probability_half μ ν hS hhalf]

/-- The conditional mass at zero is the complementary probability.
Together the two masses determine the law of the indicator. -/
theorem rectangle_probability_zero_add_one {U : Set Z} {S : Set W}
    (hU : MeasurableSet U) (hS : MeasurableSet S) (hhalf : ν S = 1 / 2) :
    booleanScalarAdd j hj
      (booleanScalarMul j hj (χ ((π).value U hU)) (booleanScalarConst j hj (1 / 2)))
      (Pr (((β).value (U ×ˢ S) (hU.prod hS))ᶜ)) =
        booleanScalarConst j hj 1 := by
  rw [← rectangle_probability_half μ ν hU hS hhalf]
  exact booleanEventProbability_add_compl M hfin H hH _

/-- The lower quantile is zero through the median and the indicator of
the cylinder `U` at every higher interior level. -/
theorem rectangle_quantile {U : Set Z} {S : Set W}
    (hU : MeasurableSet U) (hS : MeasurableSet S) (hhalf : ν S = 1 / 2)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Q (χ ((β).value (U ×ˢ S) (hU.prod hS))) t ht₀ ht₁ =
      χ (if t ≤ 1 / 2 then ⊥ else (π).value U hU) := by
  classical
  let D : Set (Z × W) := Prod.fst ⁻¹' U
  have hD : MeasurableSet D := measurable_fst hU
  rw [booleanConditionalLowerQuantile_indicator, rectangle_probability_half μ ν hU hS hhalf]
  change χ ((booleanScalarReal j hj (booleanScalarMul j hj
    (χ ((β).value D hD)) (booleanScalarConst j hj (1 / 2)))).cut (1 - t)) = _
  rw [← coordinateScalar_indicator_one (β) D hD, booleanScalarConst_coordinate j hj (β),
    booleanScalarMul_coordinate, booleanScalarReal_coordinate, coordinateScalar_cut]
  have hpre : MeasurableSet
      ((fun x => D.indicator (fun _ => (1 : ℝ)) x * (1 / 2 : ℝ)) ⁻¹' Ioi (1 - t)) :=
    ((measurable_const.indicator hD).mul measurable_const) measurableSet_Ioi
  have he : (fun x => D.indicator (fun _ => (1 : ℝ)) x * (1 / 2 : ℝ)) ⁻¹' Ioi (1 - t) =
      if t ≤ 1 / 2 then ∅ else D := by
    ext x
    by_cases hx : x ∈ D
    · simp only [mem_preimage, mem_Ioi, indicator_of_mem hx, one_mul]
      split_ifs with ht
      · exact iff_false_intro (by linarith)
      · exact iff_of_true (by linarith) hx
    · simp only [mem_preimage, mem_Ioi, indicator_of_notMem hx, zero_mul]
      split_ifs <;> simp [hx, show ¬ 1 - t < 0 by linarith]
  congr 1
  split_ifs with ht
  · rw [← (β).map_empty]
    apply (MeasureAlgebra.ofSet_eq_iff ρ hpre MeasurableSet.empty).mpr
    exact Filter.Eventually.of_forall fun x => congrArg (x ∈ ·) (he.trans (if_pos ht))
  · apply (MeasureAlgebra.ofSet_eq_iff ρ hpre hD).mpr
    exact Filter.Eventually.of_forall fun x => congrArg (x ∈ ·) (he.trans (if_neg ht))

end Product

variable (I : WeightedDefect.ExponentInterval) (hne : I.lower < I.upper)

local notation "K" => Icc I.lower I.upper
local notation "η" => diffuseIntervalMeasure I hne
local notation "λ₁" => (volume : Measure unitInterval)
local notation "ρ" => (η).prod λ₁
local instance : CompleteBooleanAlgebra (MeasureAlgebra η) := coordinateModelBooleanAlgebra η
local instance : BooleanAlgebra (MeasureAlgebra η) := (coordinateModelBooleanAlgebra η).toBooleanAlgebra
local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance : BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance : Min (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toLattice.toSemilatticeInf.toMin
local instance : CompleteLattice (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toCompleteLattice
local instance : SemilatticeInf (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toLattice.toSemilatticeInf
local instance : OrderTop (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toBoundedOrder.toOrderTop

theorem volume_halfInterval : (λ₁) (Iic unitIntervalHalf) = 1 / 2 := by
  norm_num [unitInterval.volume_Iic, unitIntervalHalf, ENNReal.ofReal_div_of_pos]

/-- The conditional experiment gives precisely `m_K(V ∩ U) / 2` on every test cylinder. -/
theorem halfEvent_cylinder_mass {U V : Set K} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (coordinateModelMeasureData ρ).mass ((firstCoordinate ρ).value V hV ⊓
      (canonicalCoordinate ρ).value (halfEvent I U) (measurableSet_halfEvent I hU)) =
        (η) (V ∩ U) / 2 := by
  change (coordinateModelMeasureData ρ).mass ((firstCoordinate ρ).value V hV ⊓
    (canonicalCoordinate ρ).value (U ×ˢ Iic unitIntervalHalf) (hU.prod measurableSet_Iic)) =
      (η) (V ∩ U) / 2
  rw [rectangle_inter_cylinder_mass η λ₁ hV hU measurableSet_Iic, volume_halfInterval]
  simp only [div_eq_mul_inv, one_mul]

local notation "ρ∞" => diffuseCountableMeasure I hne
local notation "λ∞" => independentIntervalMeasure
local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ∞) := coordinateModelBooleanAlgebra ρ∞
local instance : BooleanAlgebra (MeasureAlgebra ρ∞) := (coordinateModelBooleanAlgebra ρ∞).toBooleanAlgebra

private theorem volume_halfCoordinate (n : ℕ) :
    (λ∞) ((fun z : ℕ → unitInterval => z n) ⁻¹' Iic unitIntervalHalf) = 1 / 2 := by
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => (λ₁)) n).measure_preimage
    measurableSet_Iic.nullMeasurableSet, volume_halfInterval]

/-- Each independent copy has the same conditional lower-quantile table
when tested on the first-coordinate algebra of the larger product. -/
theorem halfCopy_quantile {U : Set K} (hU : MeasurableSet U) (n : ℕ)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanConditionalLowerQuantile (coordinateModelMeasureData ρ∞) (MeasureAlgebra.mass_ne_top ρ∞ ⊤)
      (firstCoordinateSubalgebra ρ∞) (firstCoordinateSubalgebra_countableSupClosed ρ∞)
      (halfCopy I hne hU n).scalar t ht₀ ht₁ =
    booleanScalarIndicator (coordinateModelCountableSup ρ∞) (coordinateModelCountableSup_isLUB ρ∞)
      (if t ≤ 1 / 2 then ⊥ else (firstCoordinate ρ∞).value U hU) := by
  rw [halfCopy_eq_indicator]
  exact rectangle_quantile η λ∞ hU (measurable_pi_apply n measurableSet_Iic)
    (volume_halfCoordinate n) t ht₀ ht₁

local notation "P" => exponent ρ I Prod.fst measurable_fst
local notation "Y" => BooleanNakanoSpace (coordinateModelMeasureData ρ) P
local notation "β" => canonicalCoordinate ρ
local notation "π" => firstCoordinate ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "hj" => coordinateModelCountableSup_isLUB ρ
local notation "σ" => fun (x : Y) => booleanScalarSupport j hj x.scalar
local notation "χ" => booleanScalarIndicator j hj

/-- The component `a_U` of the constant one on the exponent cylinder `U`. -/
def cylinderVector (U : Set K) (hU : MeasurableSet U) : Y :=
  indicatorVector ρ I Prod.fst measurable_fst (Prod.fst ⁻¹' U) (measurable_fst hU)

/-- The unit in the original two-coordinate product lattice. -/
def productUnit : Y := indicatorVector ρ I Prod.fst measurable_fst univ MeasurableSet.univ

local notation "a" => productUnit I hne

theorem productUnit_scalar : (a).scalar = χ ⊤ := by
  change χ ((β).value univ MeasurableSet.univ) = χ ⊤
  rw [(β).map_univ]

theorem productUnit_coordinate :
    (a).scalar = (coordinateModelScalar ρ (fun _ => (1 : ℝ)) measurable_const).toRational := by
  simpa only [productUnit, indicator_univ] using
    indicatorVector_scalar ρ I Prod.fst measurable_fst univ MeasurableSet.univ

theorem productUnit_eq_firstIsometry : a = firstIsometry I hne (unitVector I hne) := by
  apply BooleanNakanoSpace.ext
  have hu := coordinateScalar_indicator_one (canonicalCoordinate η) univ MeasurableSet.univ
  have he : (unitVector I hne).scalar =
      (coordinateModelScalar η (fun _ => (1 : ℝ)) measurable_const).toRational := by
    simpa only [indicator_univ, (canonicalCoordinate η).map_univ, unitVector] using hu.symm
  rw [productUnit_coordinate, firstIsometry_scalar I hne _ _ _ he]
  rfl

theorem productUnit_nonneg : (0 : Y) ≤ a := by
  rw [productUnit_eq_firstIsometry, ← (firstIsometry I hne).map_zero]
  exact (firstIsometry I hne).toLatticeLinearMap.monotone (unitVector_nonneg I hne)

theorem productUnit_support : σ a = ⊤ := by
  change booleanScalarSupport j hj (a).scalar = _
  rw [productUnit_scalar, booleanScalarSupport_indicator]

/-- The cylinder vector is exactly the projection of the unit to its exponent cylinder. -/
theorem cylinderVector_eq_projection (U : Set K) (hU : MeasurableSet U) :
    cylinderVector I hne U hU = eventProjection ((π).value U hU) a := by
  apply BooleanNakanoSpace.ext
  rw [scalar_eventProjection, productUnit_scalar]
  change χ ((π).value U hU) = booleanScalarOnEvent (cSup := j) (hcSup := hj) ((π).value U hU) (χ ⊤)
  apply IntrinsicRationalScalar.ext
  intro q
  rw [booleanScalarOnEvent_cut, booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  split_ifs <;> simp

theorem cylinderVector_univ : cylinderVector I hne univ MeasurableSet.univ = a := by
  rw [cylinderVector_eq_projection, (π).map_univ]
  exact (eventProjection_eq_self_iff _ _).mpr le_top

local instance supportComplete (b : MeasureAlgebra ρ) : CompleteBooleanAlgebra (Iic b) :=
  principalIdealCompleteBooleanAlgebra b
local instance supportLattice (b : MeasureAlgebra ρ) : CompleteLattice (Iic b) :=
  (principalIdealCompleteBooleanAlgebra b).toCompleteLattice

private def unitSupportIso : MeasureAlgebra ρ ≃o Iic (σ a) where
  toFun b := ⟨b, show b ≤ σ a from by
    rw [productUnit_support]
    exact le_top⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

local notation "J" => unitSupportIso I hne
local notation "liftS" => intrinsicScalarOrderIsoOfBooleanIso (J)
local notation "ν" => conditionalScaleSupportMeasure a
local notation "H" => firstCoordinateSubalgebra ρ
local notation "Hₐ" => supportRatioAlgebra ({a} : Set Y) a

private theorem unitSupportIso_mass (b : MeasureAlgebra ρ) :
    (ν).mass (J b) = (coordinateModelMeasureData ρ).mass b := by
  change (weightOn a le_rfl).mass (J b) = (coordinateModelMeasureData ρ).mass (J b).1
  exact weightOn_mass_of_indicator a (productUnit_scalar I hne) (J b)

private theorem unitSupport_exponentEvent (U : Set K) (hU : MeasurableSet U) :
    (positiveGeneratorExponentCoordinate a measurableSet_Icc (P).full).value U hU =
      J ((π).value U hU) := by
  apply Subtype.ext
  let f : K × unitInterval → ℝ := fun x => x.1
  have hf : Measurable f := measurable_subtype_coe.comp measurable_fst
  let E : Set ℝ := Subtype.val '' U
  have hE : MeasurableSet E := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hU
  have he : f ⁻¹' E = Prod.fst ⁻¹' U := by
    ext x
    change (x.1 : ℝ) ∈ Subtype.val '' U ↔ x.1 ∈ U
    exact ⟨fun ⟨u, hu, he⟩ => Subtype.val_injective he ▸ hu, fun hx => ⟨_, hx, rfl⟩⟩
  have hevent : (booleanScalarEvaluation j hj (P).scalar).value E hE = (π).value U hU := by
    change (booleanScalarEvaluation j hj (coordinateModelScalar ρ f hf).toRational).value E hE = _
    rw [booleanScalarEvaluation_coordinate (β) f hf]
    apply (MeasureAlgebra.ofSet_eq_iff ρ (hf hE) (measurable_fst hU)).mpr
    exact Filter.Eventually.of_forall fun x => congrArg (x ∈ ·) he
  have hrestrict := booleanScalarEvaluation_restrict_value j hj
    (σ a) (P).scalar (fun f => ⨆ n, f n) (fun _ => isLUB_iSup) hE
  have hfull : σ a ⊓ (booleanScalarEvaluation j hj (P).scalar).value E hE =
      (π).value U hU := by
    rw [productUnit_support, top_inf_eq, hevent]
  simp only [positiveGeneratorExponentCoordinate, coordinateOnFullSubtype,
    conditionalScaleSupportExponent, unitSupportIso]
  exact hrestrict.trans hfull

/-- The singleton conditioning algebra is precisely the first-coordinate
cylinder algebra under the identification of the unit's support with the whole product. -/
theorem unitSupportIso_map_conditioning :
    (H).map (booleanHomOfOrderIso (J)) = Hₐ := by
  apply SetLike.ext
  intro b
  rw [mem_supportRatioAlgebra_singleton_iff_exponentEvent a measurableSet_Icc (P).full b]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨U, hU, rfl⟩ := (mem_firstCoordinateSubalgebra_iff ρ c).mp hc
    exact ⟨U, hU, unitSupport_exponentEvent I hne U hU⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨_, (mem_firstCoordinateSubalgebra_iff ρ _).mpr ⟨U, hU, rfl⟩,
      (unitSupport_exponentEvent I hne U hU).symm⟩

private theorem supportRatio_productUnit (x : Y) : supportRatio a x = liftS x.scalar := by
  obtain ⟨f, hf, hx⟩ := exists_coordinateModelScalar_toRational_eq ρ x.scalar
  have hdiv : booleanScalarDiv j hj x.scalar (a).scalar = x.scalar := by
    rw [← hx, productUnit_coordinate, booleanScalarDiv_coordinate]
    simp only [div_one]
  rw [supportRatio, hdiv]
  apply IntrinsicRationalScalar.ext
  intro q
  apply Subtype.ext
  rw [booleanScalarRestrict_cut, intrinsicScalarOrderIsoOfBooleanIso_cut]
  change σ a ⊓ x.scalar.cut q = x.scalar.cut q
  rw [productUnit_support, top_inf_eq]

private theorem unit_supportRatio_injective : Function.Injective (supportRatio (a)) := by
  intro x y h
  apply BooleanNakanoSpace.ext
  apply (liftS).injective
  simpa only [supportRatio_productUnit I hne] using h

private theorem support_le_productUnit (x : Y) : σ x ≤ σ a :=
  (productUnit_support I hne).symm ▸ le_top

/-- The slices of the example are zero up to the median and `a_U` above it,
on the original weighted support of the constant one. -/
theorem halfVector_sliceAtProductUnit {U : Set K} (hU : MeasurableSet U)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor ({a} : Set Y) a (halfVector I hne hU)
      (support_le_productUnit I hne _) t ht₀ ht₁ =
        if t ≤ 1 / 2 then 0 else cylinderVector I hne U hU := by
  have hQ := booleanConditionalLowerQuantile_transport (coordinateModelMeasureData ρ)
    (MeasureAlgebra.mass_ne_top ρ ⊤) H (firstCoordinateSubalgebra_countableSupClosed ρ)
    ν (conditionalScaleSupportMeasure_finite a) J (unitSupportIso_mass I hne)
    (halfVector I hne hU).scalar t ht₀ ht₁
  have hcond := unitSupportIso_map_conditioning I hne
  simp only [hcond, ← supportRatio_productUnit I hne] at hQ
  apply unit_supportRatio_injective I hne
  rw [conditionalSliceAtAnchor_ratio, ← hQ]
  change liftS (booleanConditionalLowerQuantile _ _ H _ (χ ((β).value (U ×ˢ Iic unitIntervalHalf)
    (hU.prod measurableSet_Iic))) t ht₀ ht₁) = _
  rw [rectangle_quantile η λ₁ hU measurableSet_Iic volume_halfInterval]
  split_ifs with ht
  · rw [supportRatio_productUnit]
    congr 1
    apply IntrinsicRationalScalar.ext
    intro q
    rw [booleanScalarIndicator_cut, scalar_zero, booleanScalarConst_cut]
    by_cases h : q < 0
    · simp [h, Rat.cast_lt_zero.mpr h]
    · simp [h, show ¬ (q : ℝ) < 0 by exact_mod_cast h]
  · rw [supportRatio_productUnit]
    rfl

end
end NakanoLattices.NormalizedLebesgueProduct
