import ConditionalKernelsNondividing.DiffuseCountableSeparation
import NakanoLattices.ParameterBands.NormalizedLebesgueProduct
import ContinuousLogic.Types.AlgebraicElementaryExtension

/-! The original Boolean product algebras and separated copies in the
one-vector nonalgebraicity example of Chapter 10. -/

namespace NakanoLattices.NormalizedLebesgueProduct

open Axioms2 BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal symmDiff

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

section Pullback

variable {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : W → Z} (hg : MeasurePreserving g ν μ)

local instance : CompleteBooleanAlgebra (MeasureAlgebra μ) := coordinateModelBooleanAlgebra μ
local instance : CompleteBooleanAlgebra (MeasureAlgebra ν) := coordinateModelBooleanAlgebra ν
local instance : BooleanAlgebra (MeasureAlgebra μ) := (coordinateModelBooleanAlgebra μ).toBooleanAlgebra
local instance : BooleanAlgebra (MeasureAlgebra ν) := (coordinateModelBooleanAlgebra ν).toBooleanAlgebra
local instance : Lattice (MeasureAlgebra μ) :=
  (coordinateModelBooleanAlgebra μ).toBooleanAlgebra.toLattice
local instance : Lattice (MeasureAlgebra ν) :=
  (coordinateModelBooleanAlgebra ν).toBooleanAlgebra.toLattice
local instance : BoundedOrder (MeasureAlgebra μ) :=
  (coordinateModelBooleanAlgebra μ).toBooleanAlgebra.toBoundedOrder
local instance : BoundedOrder (MeasureAlgebra ν) :=
  (coordinateModelBooleanAlgebra ν).toBooleanAlgebra.toBoundedOrder

private def eventPreimage (a : MeasureAlgebra μ) : MeasureAlgebra ν :=
  let s := MeasureAlgebra.representative μ a
  MeasureAlgebra.ofSet ν (g ⁻¹' s.1) (hg.measurable s.2)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem eventPreimage_ofSet {s : Set Z} (hs : MeasurableSet s) :
    eventPreimage hg (MeasureAlgebra.ofSet μ s hs) =
      MeasureAlgebra.ofSet ν (g ⁻¹' s) (hg.measurable hs) := by
  let a := MeasureAlgebra.ofSet μ s hs
  let t := MeasureAlgebra.representative μ a
  apply (MeasureAlgebra.ofSet_eq_iff ν (hg.measurable t.2) (hg.measurable hs)).mpr
  apply hg.quasiMeasurePreserving.preimage_ae_eq
  exact (MeasureAlgebra.ofSet_eq_iff μ t.2 hs).mp (MeasureAlgebra.ofSet_representative μ a)

local notation "β" => canonicalCoordinate μ
local notation "γ" => (canonicalCoordinate ν).comap g hg.measurable
local notation "hm" => coordinateModelCountableSup_isLUB μ
local notation "hn" => coordinateModelCountableSup_isLUB ν

private def preimageHom : BoundedLatticeHom (MeasureAlgebra μ) (MeasureAlgebra ν) where
  toFun := eventPreimage hg
  map_sup' := by
    intro a b
    obtain ⟨s, hs, rfl⟩ := canonicalCoordinate_generates μ a
    obtain ⟨t, ht, rfl⟩ := canonicalCoordinate_generates μ b
    rw [← (β).map_union hm s t hs ht]
    exact (eventPreimage_ofSet hg (hs.union ht)).trans
      ((γ).map_union hn s t hs ht |>.trans
        (congrArg₂ (· ⊔ ·) (eventPreimage_ofSet hg hs).symm (eventPreimage_ofSet hg ht).symm))
  map_inf' := by
    intro a b
    obtain ⟨s, hs, rfl⟩ := canonicalCoordinate_generates μ a
    obtain ⟨t, ht, rfl⟩ := canonicalCoordinate_generates μ b
    rw [← (β).map_inter hm s t hs ht]
    exact (eventPreimage_ofSet hg (hs.inter ht)).trans
      ((γ).map_inter hn s t hs ht |>.trans
        (congrArg₂ (· ⊓ ·) (eventPreimage_ofSet hg hs).symm (eventPreimage_ofSet hg ht).symm))
  map_top' := (congrArg (eventPreimage hg) (β).map_univ.symm).trans
    ((eventPreimage_ofSet hg MeasurableSet.univ).trans (γ).map_univ)
  map_bot' := (congrArg (eventPreimage hg) (β).map_empty.symm).trans
    ((eventPreimage_ofSet hg MeasurableSet.empty).trans (γ).map_empty)

private theorem preimageHom_mass (a : MeasureAlgebra μ) :
    (coordinateModelMeasureData ν).mass (preimageHom hg a) =
      (coordinateModelMeasureData μ).mass a := by
  obtain ⟨s, hs, rfl⟩ := canonicalCoordinate_generates μ a
  change MeasureAlgebra.mass ν (eventPreimage hg (MeasureAlgebra.ofSet μ s hs)) =
    MeasureAlgebra.mass μ (MeasureAlgebra.ofSet μ s hs)
  rw [eventPreimage_ofSet hg hs, MeasureAlgebra.mass_ofSet, MeasureAlgebra.mass_ofSet,
    hg.measure_preimage hs.nullMeasurableSet]

private theorem preimageHom_leftOrdContinuous : LeftOrdContinuous (preimageHom hg) := by
  apply finiteBoolean_leftOrdContinuous _ hm (coordinateModelMeasureData μ)
    (MeasureAlgebra.mass_ne_top μ ⊤) _ hn (preimageHom hg)
  intro a
  choose s hs he using fun n => canonicalCoordinate_generates μ (a n)
  rw [← funext he, ← (β).map_iUnion s hs]
  change eventPreimage hg ((β).value (⋃ n, s n) (MeasurableSet.iUnion hs)) = _
  rw [show eventPreimage hg ((β).value (⋃ n, s n) (MeasurableSet.iUnion hs)) =
    (γ).value (⋃ n, s n) (MeasurableSet.iUnion hs) from eventPreimage_ofSet hg (MeasurableSet.iUnion hs),
    (γ).map_iUnion s hs]
  congr 1
  funext n
  exact (eventPreimage_ofSet hg (hs n)).symm

private theorem preimageHom_scalar (f : Z → ℝ) (hf : Measurable f) :
    intrinsicScalarMap (preimageHom hg) (preimageHom_leftOrdContinuous hg)
      (coordinateModelScalar μ f hf).toRational =
      (coordinateModelScalar ν (f ∘ g) (hf.comp hg.measurable)).toRational := by
  apply IntrinsicRationalScalar.ext
  intro t
  rw [intrinsicScalarMap_cut, IntrinsicRealScalar.toRational_cut, coordinateModelScalar_cut,
    IntrinsicRealScalar.toRational_cut, coordinateModelScalar_cut]
  exact eventPreimage_ofSet hg _

end Pullback

section Indicators

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
  (I : WeightedDefect.ExponentInterval) (z : Z → Icc I.lower I.upper) (hz : Measurable z)

local instance : CompleteBooleanAlgebra (MeasureAlgebra μ) := coordinateModelBooleanAlgebra μ
local instance : BooleanAlgebra (MeasureAlgebra μ) := (coordinateModelBooleanAlgebra μ).toBooleanAlgebra

local notation "B" => canonicalCoordinate μ
local notation "m" => coordinateModelMeasureData μ
local notation "j" => coordinateModelCountableSup μ
local notation "hj" => coordinateModelCountableSup_isLUB μ
local notation "X" => BooleanNakanoSpace m (exponent μ I z hz)

/-- An indicator in the original cut lattice of a probability measure. -/
def indicatorVector (A : Set Z) (hA : MeasurableSet A) : X :=
  ⟨booleanScalarIndicator j hj ((B).value A hA), by
    rw [booleanNakanoModular_indicator]
    exact (MeasureAlgebra.mass_ne_top μ _).lt_top⟩

theorem indicatorVector_scalar (A : Set Z) (hA : MeasurableSet A) :
    (indicatorVector μ I z hz A hA).scalar =
      (coordinateModelScalar μ (A.indicator (fun _ => (1 : ℝ)))
        (measurable_const.indicator hA)).toRational :=
  (coordinateScalar_indicator_one (B) A hA).symm

theorem cutModular_indicatorVector (A : Set Z) (hA : MeasurableSet A) :
    cutModular (indicatorVector μ I z hz A hA) = μ A := by
  change booleanNakanoModular j hj m (booleanScalarIndicator j hj ((B).value A hA))
    (exponent μ I z hz).scalar = μ A
  rw [booleanNakanoModular_indicator]
  exact MeasureAlgebra.mass_ofSet μ A hA

theorem norm_indicatorVector_le_one (A : Set Z) (hA : MeasurableSet A) :
    ‖indicatorVector μ I z hz A hA‖ ≤ 1 := by
  apply (norm_le_one_iff_modular_le_one _).mpr
  change cutModular (indicatorVector μ I z hz A hA) ≤ 1
  rw [cutModular_indicatorVector]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem abs_sub_indicatorVector {A D : Set Z} (hA : MeasurableSet A) (hD : MeasurableSet D) :
    |indicatorVector μ I z hz A hA - indicatorVector μ I z hz D hD| =
      indicatorVector μ I z hz (A ∆ D) (hA.symmDiff hD) := by
  apply BooleanNakanoSpace.ext
  rw [BooleanNakanoSpace.scalar_abs, BooleanNakanoSpace.scalar_sub]
  simp only [indicatorVector_scalar, booleanScalarSub_coordinate, booleanScalarAbs_coordinate]
  have he : (fun x => |A.indicator (fun _ => (1 : ℝ)) x - D.indicator (fun _ => 1) x|) =
      (A ∆ D).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ D <;> simp [symmDiff_def, hx, hy]
  simp only [he]

end Indicators

variable (I : WeightedDefect.ExponentInterval) (hne : I.lower < I.upper)

local notation "K" => Icc I.lower I.upper
local notation "η" => diffuseIntervalMeasure I hne
local notation "ρ" => (η).prod (volume : Measure unitInterval)
local notation "ρ∞" => diffuseCountableMeasure I hne
local notation "P" => exponent ρ I Prod.fst measurable_fst
local notation "P∞" => exponent ρ∞ I Prod.fst measurable_fst
local notation "Y" => BooleanNakanoSpace (coordinateModelMeasureData ρ) P
local notation "Y∞" => BooleanNakanoSpace (coordinateModelMeasureData ρ∞) P∞

local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ∞) := coordinateModelBooleanAlgebra ρ∞
local instance : BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance : BooleanAlgebra (MeasureAlgebra ρ∞) := (coordinateModelBooleanAlgebra ρ∞).toBooleanAlgebra

local notation "g" => diffuseCoordinate I
local notation "hg" => measurePreserving_diffuseCoordinate I hne

private theorem coordinateExponent_pullback (n : ℕ) :
    intrinsicScalarMap (preimageHom (hg n)) (preimageHom_leftOrdContinuous (hg n))
      (P).scalar = (P∞).scalar :=
  preimageHom_scalar (hg n) (fun x : K × unitInterval => (x.1 : ℝ))
    (measurable_subtype_coe.comp measurable_fst)

/-- Pullback in the original product Boolean algebra along `(t,z) ↦ (t,z n)`. -/
def coordinateIsometry (n : ℕ) : LatticeLinearIsometry Y Y∞ :=
  latticeIsometryOfMeasurePreserving _ _ (preimageHom_mass (hg n))
    (coordinateExponent_pullback I hne n)

theorem coordinateIsometry_modular (n : ℕ) (x : Y) :
    cutModular (coordinateIsometry I hne n x) = cutModular x :=
  latticeIsometryOfMeasurePreserving_modular _ _ _ _ _

theorem coordinateIsometry_indicator (n : ℕ) (A : Set (K × unitInterval)) (hA : MeasurableSet A) :
    coordinateIsometry I hne n (indicatorVector ρ I Prod.fst measurable_fst A hA) =
      indicatorVector ρ∞ I Prod.fst measurable_fst (g n ⁻¹' A) ((hg n).measurable hA) := by
  apply BooleanNakanoSpace.ext
  rw [coordinateIsometry, latticeIsometryOfMeasurePreserving_scalar, indicatorVector_scalar,
    preimageHom_scalar, indicatorVector_scalar]
  rfl

/-- The event in the two-coordinate product giving the vector `f_U`. -/
def halfEvent (U : Set K) : Set (K × unitInterval) := U ×ˢ Iic unitIntervalHalf

theorem measurableSet_halfEvent {U : Set K} (hU : MeasurableSet U) :
    MeasurableSet (halfEvent I U) := hU.prod measurableSet_Iic

/-- The original indicator `f_U` in the two-coordinate product. -/
def halfVector {U : Set K} (hU : MeasurableSet U) : Y :=
  indicatorVector ρ I Prod.fst measurable_fst (halfEvent I U) (measurableSet_halfEvent I hU)

/-- The null class gives the actual zero vector in the product. -/
theorem halfVector_zero_of_null {U : Set K} (hU : MeasurableSet U) (h₀ : (η) U = 0) :
    halfVector I hne hU = 0 := by
  have hmod := cutModular_indicatorVector ρ I Prod.fst measurable_fst
    (halfEvent I U) (measurableSet_halfEvent I hU)
  have hm : (ρ) (halfEvent I U) = 0 := by
    change (ρ) (U ×ˢ Iic unitIntervalHalf) = 0
    rw [Measure.prod_prod, h₀, zero_mul]
  rw [hm] at hmod
  apply BooleanNakanoSpace.ext
  rw [scalar_zero]
  exact (booleanNakanoModular_eq_zero_iff _ _ _ _ (P).one_le_lower (P).full _).mp hmod

/-- The (n)-th copy in the countable product. -/
def halfCopy {U : Set K} (hU : MeasurableSet U) (n : ℕ) : Y∞ :=
  coordinateIsometry I hne n (halfVector I hne hU)

theorem halfCopy_eq_indicator {U : Set K} (hU : MeasurableSet U) (n : ℕ) :
    halfCopy I hne hU n =
      indicatorVector ρ∞ I Prod.fst measurable_fst (g n ⁻¹' halfEvent I U)
        ((hg n).measurable (measurableSet_halfEvent I hU)) :=
  coordinateIsometry_indicator I hne n _ _

theorem cutModular_halfCopy_sub {U : Set K} (hU : MeasurableSet U) {i j : ℕ} (hij : i ≠ j) :
    cutModular (halfCopy I hne hU i - halfCopy I hne hU j) = (η) U / 2 := by
  have habs (x : Y∞) : cutModular |x| = cutModular x := by
    simp only [cutModular, scalar_abs, booleanNakanoModular_abs]
  rw [← habs,
    halfCopy_eq_indicator, halfCopy_eq_indicator, abs_sub_indicatorVector, cutModular_indicatorVector]
  have hset : (g i ⁻¹' halfEvent I U) ∆ (g j ⁻¹' halfEvent I U) =
      diffuseCountableDisagreement I (E := U) i j := by
    ext x
    simp only [Set.mem_symmDiff, mem_preimage, halfEvent, mem_prod, mem_Iic,
      diffuseCoordinate, diffuseCountableDisagreement, intervalBitDisagreement, mem_union, mem_Ioi,
      ← not_le]
    tauto
  rw [hset]
  exact diffuseCountableDisagreement_mass I hne hij

theorem norm_halfCopy_sub_lowerBound {U : Set K} (hU : MeasurableSet U) {i j : ℕ} (hij : i ≠ j) :
    (((η) U).toReal / 2) ^ (1 / I.lower) ≤
      ‖halfCopy I hne hU i - halfCopy I hne hU j‖ := by
  let x := halfCopy I hne hU i - halfCopy I hne hU j
  have hlower : 0 < I.lower := zero_lt_one.trans_le I.one_le_lower
  have hmod : cutModular x = (η) U / 2 := cutModular_halfCopy_sub I hne hU hij
  have hx : ‖x‖ ≤ 1 := by
    apply (norm_le_one_iff_modular_le_one x).mpr
    change cutModular x ≤ 1
    rw [hmod, div_eq_mul_inv]
    calc
      _ ≤ 1 * 1 := mul_le_mul'
        ((measure_mono (subset_univ _)).trans_eq measure_univ)
        (ENNReal.inv_le_one.mpr (by norm_num))
      _ = 1 := one_mul _
  have h := (booleanNakanoLuxemburgGauge_modular_bounds (coordinateModelCountableSup ρ∞)
    (coordinateModelCountableSup_isLUB ρ∞) (coordinateModelMeasureData ρ∞)
    (P∞).scalar (P∞).one_le_lower (P∞).lower_le_upper (P∞).full x.scalar x.finite_modular).2
  rw [← BooleanNakanoSpace.norm_eq_gauge] at h
  change cutModular x ≤ ENNReal.ofReal (max (‖x‖ ^ I.lower) (‖x‖ ^ I.upper)) at h
  rw [hmod, max_eq_left (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hx
    (zero_le_one.trans I.one_le_lower) I.lower_le_upper)] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at hr
  simpa only [one_div] using
    (Real.rpow_inv_le_iff_of_pos (by positivity) (norm_nonneg _) hlower).mpr hr

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ I.upper ≤ L.k₀)

local notation "T" => originalBallStructure (m := coordinateModelMeasureData ρ) (p := P) L hL
local notation "T∞" => originalBallStructure (m := coordinateModelMeasureData ρ∞) (p := P∞) L hL

theorem countableProduct_models : (atomlessCompactRangeTheory L (intervalRange I)).Models
    (T∞).toPrestructure := by
  apply coordinateStructure_models ρ∞ I Prod.fst measurable_fst L hL
    (diffuseCountableMeasure_atomless I hne)
  intro t ht ε hε
  change (ρ∞) (Prod.fst ⁻¹' (Subtype.val ⁻¹' Metric.ball t ε : Set K)) ≠ 0
  rw [measurePreserving_fst.measure_preimage
    (measurable_subtype_coe measurableSet_ball).nullMeasurableSet]
  exact (intervalCoordinateExponent_hasEssentialRange_diffuse I hne t ht ε hε).ne'

/-- Each coordinate inclusion is elementary by the compact-range model completeness theorem. -/
def coordinateElementaryEmbedding (n : ℕ) :
    ElementaryEmbedding (T).toPrestructure (T∞).toPrestructure :=
  let f := modularBallEmbedding (cutModular (m := coordinateModelMeasureData ρ) (p := P))
    (cutModular (m := coordinateModelMeasureData ρ∞) (p := P∞))
    (cutModular_toReal_le_modularBound L hL) (cutModular_toReal_le_modularBound L hL)
    (abs_cutModular_toReal_sub_le_on_ball L hL) (abs_cutModular_toReal_sub_le_on_ball L hL)
    (coordinateIsometry I hne n) (coordinateIsometry_modular I hne n)
  ⟨f, atomlessCompact_embedding_isElementary (product_models I hne L hL)
    (countableProduct_models I hne L hL) f⟩

local notation "P₀" => exponent η I id measurable_id
local notation "T₀" => originalBallStructure (m := coordinateModelMeasureData η) (p := P₀) L hL
local instance : CompleteBooleanAlgebra (MeasureAlgebra η) := coordinateModelBooleanAlgebra η
local instance : BooleanAlgebra (MeasureAlgebra η) := (coordinateModelBooleanAlgebra η).toBooleanAlgebra
local notation "e" => coordinateElementaryEmbedding I hne L hL
local notation "e₀" => firstElementaryEmbedding I hne L hL

/-- All coordinate inclusions agree on the entire first-coordinate model. -/
theorem coordinateElementaryEmbedding_agree_on_first (i j : ℕ) (s : BallRadius)
    (x : (T₀).Carrier s) : e i s (e₀ s x) = e j s (e₀ s x) := by
  apply Subtype.ext
  change coordinateIsometry I hne i (firstIsometry I hne x.1) =
    coordinateIsometry I hne j (firstIsometry I hne x.1)
  obtain ⟨f, hf, hx⟩ := exists_coordinateModelScalar_toRational_eq η x.1.scalar
  have hfx := firstIsometry_scalar I hne x.1 f hf hx.symm
  apply BooleanNakanoSpace.ext
  simp only [coordinateIsometry, latticeIsometryOfMeasurePreserving_scalar, hfx, preimageHom_scalar]
  rfl

/-- The half-event vector, in the unit ball of the two-coordinate model. -/
def halfName {U : Set K} (hU : MeasurableSet U) : (T).Carrier (1 : BallRadius) :=
  ⟨halfVector I hne hU, by
    simpa using norm_indicatorVector_le_one ρ I Prod.fst measurable_fst (halfEvent I U)
      (measurableSet_halfEvent I hU)⟩

/-- The countable copy, in the unit ball of the countable product model. -/
def halfCopyName {U : Set K} (hU : MeasurableSet U) (i : ℕ) : (T∞).Carrier (1 : BallRadius) :=
  e i (1 : BallRadius) (halfName I hne L hL hU)

@[simp] theorem halfCopyName_val {U : Set K} (hU : MeasurableSet U) (i : ℕ) :
    (halfCopyName I hne L hL hU i).1 = halfCopy I hne hU i := rfl

/-- Parameters in the first-coordinate elementary submodel. -/
def firstSourceImage (s : BallRadius) : Set ((T).Carrier s) := range (e₀ s)

local notation "A" => firstSourceImage I hne L hL
local notation "B" => (e 0).parameterImage A

private theorem coordinateElementaryEmbedding_agree_on_image (i : ℕ) (s : BallRadius)
    (x : A s) : e i s x.1 = e 0 s x.1 := by
  obtain ⟨y, hy⟩ := x.2
  exact hy ▸ coordinateElementaryEmbedding_agree_on_first I hne L hL i 0 s y

/-- All copies have the complete type of the original over the shared
first-coordinate model, hence also over its constant unit. -/
theorem halfCopy_profiles_eq_original {U : Set K} (hU : MeasurableSet U) (i : ℕ) :
    realizedCompleteTypeProfile (T∞).toPrestructure (fun s (x : A s) => e 0 s x.1)
        (fun _ : Fin 1 => halfCopyName I hne L hL hU i) =
      realizedCompleteTypeProfile (T).toPrestructure (fun s (x : A s) => x.1)
        (fun _ : Fin 1 => halfName I hne L hL hU) := by
  have h := congrArg Subtype.val (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
    (parameter := fun s (x : A s) => x.1) (e i)
    (fun _ : Fin 1 => halfName I hne L hL hU))
  change realizedCompleteTypeProfile (T∞).toPrestructure (fun s (x : A s) => e i s x.1)
    (fun _ : Fin 1 => halfCopyName I hne L hL hU i) = _ at h
  simpa only [coordinateElementaryEmbedding_agree_on_image I hne L hL i] using h

private theorem halfCopy_profiles_eq_image {U : Set K} (hU : MeasurableSet U) (i j : ℕ) :
    realizedCompleteTypeProfile (T∞).toPrestructure (fun s (x : B s) => x.1)
        (fun _ : Fin 1 => halfCopyName I hne L hL hU i) =
      realizedCompleteTypeProfile (T∞).toPrestructure (fun s (x : B s) => x.1)
        (fun _ : Fin 1 => halfCopyName I hne L hL hU j) := by
  let name (s : BallRadius) (x : B s) : A s :=
    ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩
  have hname (s : BallRadius) (x : B s) : e 0 s (name s x).1 = x.1 :=
    (Classical.choose_spec x.2).2
  have h := (halfCopy_profiles_eq_original I hne L hL hU i).trans
    (halfCopy_profiles_eq_original I hne L hL hU j).symm
  simpa only [CompleteTypeProfile.restrictParameters_realizedCompleteTypeProfile, hname] using
    congrArg (CompleteTypeProfile.restrictParameters name) h

/-- The actual original vector is nonalgebraic even over the whole elementary
first-coordinate model. Its unit-ball type has a uniformly separated sequence. -/
theorem halfName_not_mem_algebraicClosure {U : Set K} (hU : MeasurableSet U) (hpos : 0 < (η) U) :
    halfName I hne L hL hU ∉ algebraicClosure (T) A (1 : BallRadius) := by
  letI : CompleteSpace ((T).Carrier (1 : BallRadius)) := by
    change CompleteSpace (ClosedBall Y (1 : BallRadius))
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  letI : CompleteSpace ((T∞).Carrier (1 : BallRadius)) := by
    change CompleteSpace (ClosedBall Y∞ (1 : BallRadius))
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  letI : T2Space ((T∞).Carrier (1 : BallRadius)) := by
    change T2Space (ClosedBall Y∞ (1 : BallRadius))
    infer_instance
  intro halg
  obtain ⟨S, hcompact, hzero, d, hd⟩ :=
    (e 0).map_mem_algebraicClosure A (1 : BallRadius) (halfName I hne L hL hU) halg
  let f := halfCopyName I hne L hL hU
  have hmem (i : ℕ) : f i ∈ S := by
    have ht : CompleteTypeSpace.realizedType (T∞).toPrestructure
        (fun s (x : B s) => x.1) (fun _ : Fin 1 => f i) =
        CompleteTypeSpace.realizedType (T∞).toPrestructure
          (fun s (x : B s) => x.1) (fun _ : Fin 1 => f 0) :=
      Subtype.ext (halfCopy_profiles_eq_image I hne L hL hU i 0)
    have he := (d.toTypeSpace_realizedType (fun _ : Fin 1 => f i)).symm.trans
      ((congrArg d.toTypeSpace ht).trans (d.toTypeSpace_realizedType (fun _ : Fin 1 => f 0)))
    change d.toFun _ = d.toFun _ at he
    rw [hd] at he
    have hS := normalizedSetDistance_eq_trueValue_iff_mem (T∞).toPrestructure
      (1 : BallRadius) (set := S) ⟨f 0, hzero⟩ hcompact.isClosed
    exact (hS (f i)).mp (he.trans ((hS (f 0)).mpr hzero))
  let δ := (((η) U).toReal / 2) ^ (1 / I.lower)
  have hδ : 0 < δ := Real.rpow_pos_of_pos
    (div_pos (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)) (by norm_num)) _
  obtain ⟨a, _, φ, hφ, ht⟩ := hcompact.tendsto_subseq hmem
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht (δ / 2) (by positivity)
  have hnear₁ := hn n le_rfl
  have hnear₂ := hn (n + 1) (Nat.le_succ n)
  have hsep := norm_halfCopy_sub_lowerBound I hne hU
    (hφ.injective.ne (ne_of_lt (Nat.lt_succ_self n)))
  rw [← halfCopyName_val I hne L hL hU (φ n),
    ← halfCopyName_val I hne L hL hU (φ (n + 1)), ← dist_eq_norm] at hsep
  have htri := dist_triangle (f (φ n)) a (f (φ (n + 1)))
  rw [dist_comm a] at htri
  change dist (f (φ n)) a < δ / 2 at hnear₁
  change dist (f (φ (n + 1))) a < δ / 2 at hnear₂
  change δ ≤ dist (f (φ n)) (f (φ (n + 1))) at hsep
  linarith

/-- The same nonalgebraicity holds in a complete elementary extension
of the original two-coordinate model. -/
theorem halfName_image_not_mem_algebraicClosure
    {M : Structure.{0, 0, 0, 0} (nakanoSignature L)}
    [CompleteSpace (M.Carrier (1 : BallRadius))]
    (k : ElementaryEmbedding (T).toPrestructure M.toPrestructure)
    {U : Set K} (hU : MeasurableSet U) (hpos : 0 < (η) U) :
    k (1 : BallRadius) (halfName I hne L hL hU) ∉
      algebraicClosure M (k.parameterImage A) (1 : BallRadius) := by
  letI : CompleteSpace ((T).Carrier (1 : BallRadius)) := by
    change CompleteSpace (ClosedBall Y (1 : BallRadius))
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  intro h
  rw [← k.parameterImage_algebraicClosure A (1 : BallRadius)] at h
  obtain ⟨x, hx, hxeq⟩ := h
  exact halfName_not_mem_algebraicClosure I hne L hL hU hpos
    ((k.toEmbedding.injective (1 : BallRadius) hxeq) ▸ hx)

end
end NakanoLattices.NormalizedLebesgueProduct
