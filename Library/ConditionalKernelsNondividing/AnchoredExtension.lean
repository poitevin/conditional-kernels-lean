import Axioms2.GlobalNakano
import Axioms2.LocalizedModular
import ConditionalKernelsNondividing.AnchorNormalization
import ConditionalKernelsNondividing.LocalizableMeasures
import ConditionalKernelsNondividing.MeasurePreservingBase
import ConditionalKernelsNondividing.MeasurePreservingNakano

/-! Gluing a weighted extension on an anchor to its original complement. -/

namespace ConditionalKernelsNondividing

open Axioms2.SigmaMeasure Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

universe u v

/-- The weighted product fiber and the original complementary fiber. -/
def AnchorExtensionFiber (Ω : Type (max u v)) (Z : Type v) : Bool → Type (max u v)
  | false => Ω × Z
  | true => Ω

instance {Ω : Type (max u v)} {Z : Type v} [MeasurableSpace Ω] [MeasurableSpace Z] (i : Bool) :
    MeasurableSpace (AnchorExtensionFiber Ω Z i) := by
  cases i
  · exact (inferInstance : MeasurableSpace (Ω × Z))
  · exact (inferInstance : MeasurableSpace Ω)

variable {Ω : Type (max u v)} {Z : Type v} [MeasurableSpace Ω] [MeasurableSpace Z]
  {p : Exponent Ω} {μ : Measure Ω}

/-- On the product fiber the exponent is pulled back by the first
projection. On the complement it is the original exponent. -/
def anchorExtensionFiberExponent (p : Exponent Ω) (Z : Type v) [MeasurableSpace Z] :
    (i : Bool) → Exponent (AnchorExtensionFiber Ω Z i)
  | false => pullbackExponent p (measurable_fst : Measurable (Prod.fst : Ω × Z → Ω))
  | true => p

/-- The common exponent on the two fibers. -/
def anchorExtensionExponent (p : Exponent Ω) (Z : Type v) [MeasurableSpace Z] :
    Exponent (Sigma (AnchorExtensionFiber Ω Z)) where
  lower := p.lower
  upper := p.upper
  one_le_lower := p.one_le_lower
  lower_le_upper := p.lower_le_upper
  toFun x := anchorExtensionFiberExponent p Z x.1 x.2
  measurable_toFun := Axioms2.SigmaMeasure.measurable_iff.mpr fun i =>
    (anchorExtensionFiberExponent p Z i).measurable_toFun
  lower_le x := by
    rcases x with ⟨i, x⟩
    cases i <;> exact (anchorExtensionFiberExponent p Z _).lower_le x
  le_upper x := by
    rcases x with ⟨i, x⟩
    cases i <;> exact (anchorExtensionFiberExponent p Z _).le_upper x

/-- The projection to the first factor on the product fiber and the
original coordinate on the complementary fiber. -/
def anchorExtensionFirstBase : Sigma (AnchorExtensionFiber Ω Z) → Ω
  | ⟨false, x⟩ => x.1
  | ⟨true, x⟩ => x

theorem measurable_anchorExtensionFirstBase :
    Measurable (anchorExtensionFirstBase : Sigma (AnchorExtensionFiber Ω Z) → Ω) := by
  apply Axioms2.SigmaMeasure.measurable_iff.mpr
  intro i
  cases i
  · exact measurable_fst
  · exact measurable_id

theorem measurableEmbedding_anchorExtensionInclusion :
    MeasurableEmbedding (Sigma.mk (β := AnchorExtensionFiber Ω Z) false) := by
  let e := Sigma.mk (β := AnchorExtensionFiber Ω Z) false
  have he : Function.Injective e := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  refine ⟨he, measurable_mk false, fun s hs => ?_⟩
  apply Axioms2.SigmaMeasure.measurableSet_iff.mpr
  intro i
  cases i
  · rwa [Set.preimage_image_eq _ he]
  · have hempty : Sigma.mk (β := AnchorExtensionFiber Ω Z) true ⁻¹' (e '' s) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, _, hx⟩
      exact Bool.false_ne_true (congrArg Sigma.fst hx)
    rw [hempty]
    exact MeasurableSet.empty

/-- Replace the weighted anchor band with the given product measure
and retain the original restriction off the anchor. -/
def anchorExtensionMeasures (a : p.Space μ) (ρ : Measure (Ω × Z)) :
    (i : Bool) → Measure (AnchorExtensionFiber Ω Z i)
  | false => ρ
  | true => anchorComplementMeasure a

/-- The measure formed by the two fibers of the anchor extension. -/
def anchorExtensionMeasure (a : p.Space μ) (ρ : Measure (Ω × Z)) :
    Measure (Sigma (AnchorExtensionFiber Ω Z)) :=
  measure (anchorExtensionMeasures a ρ)

variable (a : p.Space μ) (ρ : Measure (Ω × Z))

local notation "extensionExp" => anchorExtensionExponent p Z
local notation "q₀" => anchorExtensionFiberExponent p Z false
local notation "Q" => anchorExtensionMeasure a ρ
local notation "weights" => anchorExtensionMeasures a ρ

/-- A copy of the normalized anchor space inside the product fiber. -/
abbrev AnchorWeightedCopy := LatticeLinearIsometry (p.Space (anchorMeasure μ p a.1)) (Exponent.Space q₀ ρ)

private def anchorExtensionCoordinates (L : AnchorWeightedCopy a ρ) :
    (i : Bool) → p.Space μ →ₗ[ℝ] (AnchorExtensionFiber Ω Z i →ₘ[weights i] ℝ)
  | false => ((q₀).finiteModularSubmodule ρ).subtype.comp
      (L.toLinearIsometry.toLinearMap.comp (anchorRatioLinear a))
  | true => (p.finiteModularSubmodule (anchorComplementMeasure a)).subtype.comp
      (anchorComplementLinear a)

private theorem modular_glue_anchorExtension (L : AnchorWeightedCopy a ρ)
    (hL : ∀ g, (q₀).modular ρ (L g).1 = p.modular (anchorMeasure μ p a.1) g.1) (f : p.Space μ) :
    (extensionExp).modular Q (glue weights (fun i => anchorExtensionCoordinates a ρ L i f)) =
      p.modular μ f.1 := by
  change (extensionExp).modular (measure weights) _ = _
  rw [modular_glue weights (p := extensionExp) (q := anchorExtensionFiberExponent p Z)
    (fun _ _ => rfl), tsum_bool]
  change (q₀).modular ρ (L (anchorRatioLinear a f)).1 +
    p.modular (anchorComplementMeasure a) (anchorComplementLinear a f).1 = _
  rw [hL, modular_anchorRatio_add_complement]

/-- Glue a modular-preserving copy of the weighted space to the
original complement. -/
def joinAnchorExtension (ha : 0 ≤ a) (L : AnchorWeightedCopy a ρ)
    (hL : ∀ g, (q₀).modular ρ (L g).1 = p.modular (anchorMeasure μ p a.1) g.1) :
    LatticeLinearIsometry (p.Space μ) (Exponent.Space extensionExp Q) :=
  gluedIsometry weights extensionExp (anchorExtensionCoordinates a ρ L) (p.realModular μ)
    (fun f => (modular_glue_anchorExtension a ρ L hL f).trans
      (ENNReal.ofReal_toReal (ne_of_lt f.property)).symm)
    (p.norm_le_one_iff_realModular_le_one μ) (fun i f => by
      cases i
      · change (L (anchorRatioLinear a |f|)).1 = |(L (anchorRatioLinear a f)).1|
        rw [anchorRatioLinear_abs a f ha, L.map_latticeAbs]
        rfl
      · exact congrArg Subtype.val (anchorComplementLinear_abs a f))

theorem modular_joinAnchorExtension (ha : 0 ≤ a) (L : AnchorWeightedCopy a ρ)
    (hL : ∀ g, (q₀).modular ρ (L g).1 = p.modular (anchorMeasure μ p a.1) g.1) (f : p.Space μ) :
    (extensionExp).modular Q (joinAnchorExtension a ρ ha L hL f).1 = p.modular μ f.1 :=
  modular_glue_anchorExtension a ρ L hL f

theorem fiber_joinAnchorExtension_product (ha : 0 ≤ a) (L : AnchorWeightedCopy a ρ)
    (hL : ∀ g, (q₀).modular ρ (L g).1 = p.modular (anchorMeasure μ p a.1) g.1) (f : p.Space μ) :
    fiber weights false (joinAnchorExtension a ρ ha L hL f).1 =
      (L (anchorRatioLinear a f)).1 := by
  change fiber weights false (glue weights (fun i => anchorExtensionCoordinates a ρ L i f)) = _
  rw [fiber_glue]
  rfl

theorem fiber_joinAnchorExtension_complement (ha : 0 ≤ a) (L : AnchorWeightedCopy a ρ)
    (hL : ∀ g, (q₀).modular ρ (L g).1 = p.modular (anchorMeasure μ p a.1) g.1) (f : p.Space μ) :
    fiber weights true (joinAnchorExtension a ρ ha L hL f).1 =
      (anchorComplementLinear a f).1 := by
  change fiber weights true (glue weights (fun i => anchorExtensionCoordinates a ρ L i f)) = _
  rw [fiber_glue]
  rfl

/-- An anchor represented by one on the product fiber and zero elsewhere
has weight exactly the pushforward of the product-fiber measure. -/
theorem anchorMeasure_eq_map_anchorExtensionFiber (image : (anchorExtensionExponent p Z).Space Q)
    (hprod : (fun x : Ω × Z => image.1 ⟨false, x⟩) =ᵐ[ρ] fun _ => 1)
    (hcomp : (fun x : Ω => image.1 ⟨true, x⟩) =ᵐ[weights true] fun _ => 0) :
    anchorMeasure Q extensionExp image.1 = Measure.map (Sigma.mk false) ρ := by
  let s : Set (Sigma (AnchorExtensionFiber Ω Z)) := piece false
  have hs : MeasurableSet s := measurableSet_piece false
  have hden : variablePower extensionExp image.1 =ᵐ[Q] s.indicator 1 := by
    apply (Axioms2.SigmaMeasure.ae_iff (weights)
      (measurableSet_eq_fun
        (variablePower_measurable (anchorExtensionExponent p Z).measurable_toFun image.1.measurable
          (anchorExtensionExponent p Z).one_le)
        (measurable_const.indicator hs))).mpr
    intro i
    cases i
    · filter_upwards [hprod] with x hx
      change image.1 ⟨false, x⟩ = 1 at hx
      simp [s, piece, variablePower, hx]
    · filter_upwards [hcomp] with x hx
      simp [s, piece, variablePower, hx,
        ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le ((anchorExtensionExponent p Z).one_le ⟨true, x⟩))]
  rw [anchorMeasure, withDensity_congr_ae hden, withDensity_indicator_one hs]
  apply Measure.ext
  intro t ht
  rw [Measure.restrict_apply ht, Measure.map_apply (measurable_mk false) ht]
  exact measure_inter_piece (weights) ht false

/-- A vector that vanishes on the complementary fiber is supported by an
image anchor that equals one on the product fiber. -/
theorem mem_principalBand_of_ae_anchorExtensionFiber
    {image f : (anchorExtensionExponent p Z).Space Q}
    (hprod : (fun x : Ω × Z => image.1 ⟨false, x⟩) =ᵐ[ρ] fun _ => 1)
    (hcomp : (fun x : Ω => f.1 ⟨true, x⟩) =ᵐ[weights true] fun _ => 0) :
    f ∈ principalBand image := by
  apply mem_principalBand_iff_ae_vanishes.mpr
  have hs : MeasurableSet {x | image.1 x = 0 → f.1 x = 0} := by
    have heq : {x | image.1 x = 0 → f.1 x = 0} =
        {x | image.1 x = 0}ᶜ ∪ {x | f.1 x = 0} := by
      ext x
      simp [imp_iff_not_or]
    rw [heq]
    exact (measurableSet_eq_fun image.1.measurable measurable_const).compl.union
      (measurableSet_eq_fun f.1.measurable measurable_const)
  apply (Axioms2.SigmaMeasure.ae_iff (weights) hs).mpr
  intro i
  cases i
  · filter_upwards [hprod] with x hx hzero
    exact (one_ne_zero (hx.symm.trans hzero)).elim
  · exact hcomp.mono fun _ h _ => h

private def supportedFiberValues (f : Exponent.Space q₀ ρ) :
    (i : Bool) → AnchorExtensionFiber Ω Z i →ₘ[weights i] ℝ
  | false => f.1
  | true => 0

/-- Regard a vector on the weighted product fiber as a vector on the
whole extension, with zero values on the complement. -/
def anchorExtensionSupportedLift (f : Exponent.Space q₀ ρ) : Exponent.Space extensionExp Q :=
  ⟨glue weights (supportedFiberValues a ρ f), by
    change (extensionExp).modular (measure weights) (glue weights _) < ∞
    rw [modular_glue weights (p := extensionExp) (q := anchorExtensionFiberExponent p Z)
      (fun _ _ => rfl), tsum_bool]
    change (q₀).modular ρ f.1 + p.modular (anchorComplementMeasure a) 0 < ∞
    rw [p.modular_zero, add_zero]
    exact f.property⟩

theorem fiber_anchorExtensionSupportedLift_product (f : Exponent.Space q₀ ρ) :
    fiber weights false (anchorExtensionSupportedLift a ρ f).1 = f.1 :=
  fiber_glue weights (supportedFiberValues a ρ f) false

theorem fiber_anchorExtensionSupportedLift_complement (f : Exponent.Space q₀ ρ) :
    fiber weights true (anchorExtensionSupportedLift a ρ f).1 = 0 :=
  fiber_glue weights (supportedFiberValues a ρ f) true

theorem modular_smul_anchorExtensionSupportedLift (c : ℝ) (f : Exponent.Space q₀ ρ) :
    (extensionExp).modular Q (c • anchorExtensionSupportedLift a ρ f).1 =
      (q₀).modular ρ (c • f).1 := by
  have hfiber (i : Bool) :
      fiber weights i (c • anchorExtensionSupportedLift a ρ f).1 =
        c • fiber weights i (anchorExtensionSupportedLift a ρ f).1 := by
    change fiberLinear weights i (c • (anchorExtensionSupportedLift a ρ f).1) =
      c • fiberLinear weights i (anchorExtensionSupportedLift a ρ f).1
    exact (fiberLinear weights i).map_smul c _
  change (extensionExp).modular (measure weights) _ = _
  rw [modular_eq_tsum weights (p := extensionExp) (q := anchorExtensionFiberExponent p Z)
    (fun _ _ => rfl), tsum_bool, hfiber false, hfiber true,
    fiber_anchorExtensionSupportedLift_product, fiber_anchorExtensionSupportedLift_complement, smul_zero]
  change (q₀).modular ρ (c • f).1 + p.modular (anchorComplementMeasure a) 0 = _
  rw [p.modular_zero, add_zero]

/-- The finite weighted product and the original complement give a
strict localization of the new space. -/
def anchorExtensionStrictLocalization [IsFiniteMeasure ρ] (D : Axioms2.StrictLocalization μ) :
    Axioms2.StrictLocalization Q := by
  apply strictLocalizationSigmaMeasure weights
  intro i
  cases i
  · exact strictLocalizationOfFiniteMeasure ρ
  · exact strictLocalizationRestrict D (measurableSet_eq_fun a.1.measurable measurable_const)

variable (hfst : MeasurePreserving (Prod.fst : Ω × Z → Ω) ρ (anchorMeasure μ p a.1))

include hfst in
/-- Atomlessness passes from the original measure to the new space. -/
theorem isAtomlessMeasure_anchorExtension (hμ : IsAtomlessMeasure μ) : IsAtomlessMeasure Q := by
  letI : IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property
  apply Axioms2.SigmaMeasure.isAtomlessMeasure
  intro i
  cases i
  · exact isAtomlessMeasure_of_measurePreserving hfst
      (Axioms2.withDensity_atomless_of_lintegral_ne_top hμ
        (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le) a.property.ne)
  · exact hμ.restrict _ (measurableSet_eq_fun a.1.measurable measurable_const)

theorem variablePower_anchor_ne_zero_iff {X : Type*} [MeasurableSpace X]
    {q : Exponent X} {ν : Measure X} (b : q.Space ν) (x : X) :
    variablePower q b.1 x ≠ 0 ↔ b.1 x ≠ 0 := by
  change ENNReal.ofReal |b.1 x| ^ q x ≠ 0 ↔ b.1 x ≠ 0
  constructor
  · intro hd hx
    apply hd
    simp only [hx, abs_zero, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le (q.one_le x))]
  · intro hx
    exact (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)) (q.nonneg x)).ne'

/-- The first projection embeds the original space in the extension. -/
def anchorExtensionFirstCopy (ha : 0 ≤ a) :
    LatticeLinearIsometry (p.Space μ) (Exponent.Space extensionExp Q) :=
  joinAnchorExtension a ρ ha (pullbackNakano hfst (ae_eq_refl _))
    (modular_pullbackNakano hfst (ae_eq_refl _))

theorem modular_anchorExtensionFirstCopy (ha : 0 ≤ a) (f : p.Space μ) :
    (extensionExp).modular Q (anchorExtensionFirstCopy a ρ hfst ha f).1 = p.modular μ f.1 :=
  modular_joinAnchorExtension a ρ ha (pullbackNakano hfst (ae_eq_refl _))
    (modular_pullbackNakano hfst (ae_eq_refl _)) f

theorem ae_anchorExtensionFirstCopy_product (ha : 0 ≤ a) (f : p.Space μ) :
    (fun x : Ω × Z => (anchorExtensionFirstCopy a ρ hfst ha f).1 ⟨false, x⟩) =ᵐ[ρ]
      fun x => f.1 x.1 / a.1 x.1 := by
  let B := anchorExtensionFirstCopy a ρ hfst ha
  have hfiber := (ae_fiber weights false (B f).1).symm
  rw [show fiber weights false (B f).1 =
    (pullbackNakano hfst (q := q₀) (ae_eq_refl _) (anchorRatioLinear a f)).1 from
      fiber_joinAnchorExtension_product a ρ ha (pullbackNakano hfst (ae_eq_refl _))
        (modular_pullbackNakano hfst (ae_eq_refl _)) f] at hfiber
  exact hfiber.trans ((ae_pullbackNakano hfst (ae_eq_refl _) (anchorRatioLinear a f)).trans
    (hfst.quasiMeasurePreserving.ae_eq_comp (ae_anchorRatioLinear a f)))

/-- The image anchor is one on the product and zero on its complement. -/
theorem anchorExtensionFirstCopy_anchor_fibers (ha : 0 ≤ a) :
    let α := anchorExtensionFirstCopy a ρ hfst ha a
    ((fun x : Ω × Z => α.1 ⟨false, x⟩) =ᵐ[ρ] fun _ => 1) ∧
      ((fun x : Ω => α.1 ⟨true, x⟩) =ᵐ[weights true] fun _ => 0) := by
  dsimp only
  let α := anchorExtensionFirstCopy a ρ hfst ha a
  have hne : ∀ᵐ x ∂anchorMeasure μ p a.1, a.1 x ≠ 0 := by
    apply (ae_withDensity_iff (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mpr
    exact Eventually.of_forall fun x hx => (variablePower_anchor_ne_zero_iff a x).mp hx
  refine ⟨(ae_anchorExtensionFirstCopy_product.{u,v} a ρ hfst ha a).trans
    (hfst.quasiMeasurePreserving.ae_eq_comp (hne.mono fun _ hx => div_self hx)), ?_⟩
  have h := (ae_fiber weights true α.1).symm
  rw [show fiber weights true α.1 = (anchorComplementLinear a a).1 from
    fiber_joinAnchorExtension_complement.{u,v} a ρ ha (pullbackNakano hfst (ae_eq_refl _))
      (modular_pullbackNakano hfst (ae_eq_refl _)) a] at h
  exact h.trans ((ae_anchorComplementLinear a a).trans
    ((ae_restrict_mem (measurableSet_eq_fun a.1.measurable measurable_const)).mono fun _ hx => hx))

include hfst in
/-- The product and complement together preserve all null exponent events. -/
theorem anchorExtensionMeasure_exponent_preimage_eq_zero_iff
    {s : Set ℝ} (hs : MeasurableSet s) : Q ((extensionExp) ⁻¹' s) = 0 ↔ μ (p ⁻¹' s) = 0 := by
  let t := p ⁻¹' s
  have ht : MeasurableSet t := p.measurable_toFun hs
  rw [anchorExtensionMeasure, measure_apply _ ((extensionExp).measurable_toFun hs), tsum_bool]
  change ρ (Prod.fst ⁻¹' t) + anchorComplementMeasure a t = 0 ↔ μ t = 0
  rw [hfst.measure_preimage ht.nullMeasurableSet, anchorComplementMeasure, Measure.restrict_apply ht,
    add_eq_zero]
  change (μ.withDensity (variablePower p a.1) t = 0 ∧ μ (t ∩ {x | a.1 x = 0}) = 0) ↔ μ t = 0
  rw [withDensity_apply_eq_zero (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)]
  have hsupport : {x | variablePower p a.1 x ≠ 0} = {x | a.1 x ≠ 0} :=
    Set.ext (variablePower_anchor_ne_zero_iff a)
  rw [hsupport]
  constructor
  · rintro ⟨hpos, hzero⟩
    apply measure_mono_null _ (measure_union_null hpos hzero)
    intro x hx
    by_cases ha : a.1 x = 0
    · exact Or.inr ⟨hx, ha⟩
    · exact Or.inl ⟨ha, hx⟩
  · intro h
    exact ⟨measure_mono_null inter_subset_right h, measure_mono_null inter_subset_left h⟩

include hfst in
/-- The glued extension has the same essential exponent range. -/
theorem hasEssentialRange_anchorExtension_iff (K : Set ℝ) :
    (extensionExp).HasEssentialRange Q K ↔ p.HasEssentialRange μ K := by
  constructor
  · intro h t ht ε hε
    exact pos_iff_ne_zero.mpr fun hz => (h t ht ε hε).ne'
      ((anchorExtensionMeasure_exponent_preimage_eq_zero_iff a ρ hfst measurableSet_ball).mpr hz)
  · intro h t ht ε hε
    exact pos_iff_ne_zero.mpr fun hz => (h t ht ε hε).ne'
      ((anchorExtensionMeasure_exponent_preimage_eq_zero_iff a ρ hfst measurableSet_ball).mp hz)

end

end ConditionalKernelsNondividing
