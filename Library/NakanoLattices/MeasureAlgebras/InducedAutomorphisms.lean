import NakanoLattices.MeasureAlgebras.CoordinateModel
import NakanoLattices.MeasureAlgebras.BooleanNakanoData
import ConditionalKernelsNondividing.IntrinsicBooleanAutomorphism
import ConditionalKernelsNondividing.IntrinsicBooleanBorelTransport
import ConditionalKernelsNondividing.IntrinsicSignedIntegral
import Mathlib.MeasureTheory.Measure.Comap

/-! Pullback on the original measure algebra and its scalars. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-- A pair of measure-preserving maps inverse to one another almost everywhere. -/
structure MeasurePreservingAEEquiv (ρ : Measure Z) where
  forward : Z → Z
  backward : Z → Z
  measurePreserving_forward : MeasurePreserving forward ρ ρ
  measurePreserving_backward : MeasurePreserving backward ρ ρ
  left_inv : backward ∘ forward =ᵐ[ρ] id
  right_inv : forward ∘ backward =ᵐ[ρ] id

namespace MeasurePreservingAEEquiv

variable {ρ : Measure Z}

/-- A measure-preserving Borel bijection of the whole space. -/
def ofMeasurableEquiv (e : Z ≃ᵐ Z) (he : MeasurePreserving e ρ ρ) :
    MeasurePreservingAEEquiv ρ where
  forward := e
  backward := e.symm
  measurePreserving_forward := he
  measurePreserving_backward := he.symm e
  left_inv := Eventually.of_forall e.symm_apply_apply
  right_inv := Eventually.of_forall e.apply_symm_apply

private def extendFrom {s : Set Z} {Y : Type*} (g : s → Y) (fallback : Z → Y) : Z → Y :=
  Function.extend (Subtype.val : s → Z) g fallback

omit [MeasurableSpace Z] in
private theorem extendFrom_apply {s : Set Z} {Y : Type*} (g : s → Y) (fallback : Z → Y)
    (x : s) : extendFrom g fallback x = g x :=
  Subtype.val_injective.extend_apply g fallback x

omit [MeasurableSpace Z] in
private theorem extendFrom_apply_of_notMem {s : Set Z} {Y : Type*}
    (g : s → Y) (fallback : Z → Y) {x : Z} (hx : x ∉ s) :
    extendFrom g fallback x = fallback x :=
  Function.extend_apply' g fallback x (by rintro ⟨y, rfl⟩; exact hx y.property)

private theorem measurable_extendFrom {s : Set Z} {Y : Type*} [MeasurableSpace Y]
    (hs : MeasurableSet s) {g : s → Y} {fallback : Z → Y}
    (hg : Measurable g) (hf : Measurable fallback) : Measurable (extendFrom g fallback) :=
  (MeasurableEmbedding.subtype_coe hs).measurable_extend hg hf

private theorem measurePreserving_subtypeVal {s : Set Z} (hs : MeasurableSet s)
    (hs' : ∀ᵐ x ∂ρ, x ∈ s) :
    MeasurePreserving (Subtype.val : s → Z) (ρ.comap Subtype.val) ρ :=
  ⟨measurable_subtype_coe, (map_comap_subtype_coe hs ρ).trans
    (Measure.restrict_eq_self_of_ae_mem hs')⟩

private theorem measurePreserving_extendFrom {s t : Set Z}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs' : ∀ᵐ x ∂ρ, x ∈ s) (ht' : ∀ᵐ x ∂ρ, x ∈ t)
    {e : s → t} (he : MeasurePreserving e (ρ.comap Subtype.val) (ρ.comap Subtype.val)) :
    MeasurePreserving (extendFrom (Subtype.val ∘ e) id) ρ ρ := by
  have hm := measurable_extendFrom hs (measurable_subtype_coe.comp he.measurable) measurable_id
  have hi := measurePreserving_subtypeVal hs hs'
  have ho := measurePreserving_subtypeVal ht ht'
  refine ⟨hm, ?_⟩
  rw [← hi.map_eq, Measure.map_map hm hi.measurable]
  have hcomp : extendFrom (Subtype.val ∘ e) id ∘ (Subtype.val : s → Z) = Subtype.val ∘ e :=
    funext (extendFrom_apply (Subtype.val ∘ e) id)
  rw [hcomp, (ho.comp he).map_eq, hi.map_eq]

/-- A Borel bijection of conull Borel subspaces induces inverse maps almost everywhere.
The maps use the identity off their respective domains. -/
def ofConull {s t : Set Z} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs' : ∀ᵐ x ∂ρ, x ∈ s) (ht' : ∀ᵐ x ∂ρ, x ∈ t)
    (e : s ≃ᵐ t) (he : MeasurePreserving e (ρ.comap Subtype.val) (ρ.comap Subtype.val)) :
    MeasurePreservingAEEquiv ρ where
  forward := extendFrom (Subtype.val ∘ e) id
  backward := extendFrom (Subtype.val ∘ e.symm) id
  measurePreserving_forward := measurePreserving_extendFrom hs ht hs' ht' he
  measurePreserving_backward := measurePreserving_extendFrom ht hs ht' hs' (he.symm e)
  left_inv := hs'.mono fun x hx => by
    change extendFrom (Subtype.val ∘ e.symm) id
      (extendFrom (Subtype.val ∘ e) id (⟨x, hx⟩ : s).val) = x
    rw [extendFrom_apply]
    change extendFrom (Subtype.val ∘ e.symm) id (e ⟨x, hx⟩).val = x
    rw [extendFrom_apply]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  right_inv := ht'.mono fun x hx => by
    change extendFrom (Subtype.val ∘ e) id
      (extendFrom (Subtype.val ∘ e.symm) id (⟨x, hx⟩ : t).val) = x
    rw [extendFrom_apply]
    change extendFrom (Subtype.val ∘ e) id (e.symm ⟨x, hx⟩).val = x
    rw [extendFrom_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

theorem ofConull_forward_apply {s t : Set Z} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs' : ∀ᵐ x ∂ρ, x ∈ s) (ht' : ∀ᵐ x ∂ρ, x ∈ t)
    (e : s ≃ᵐ t) (he : MeasurePreserving e (ρ.comap Subtype.val) (ρ.comap Subtype.val))
    (x : s) : (ofConull hs ht hs' ht' e he).forward x = (e x).val :=
  extendFrom_apply (Subtype.val ∘ e) id x

private def preimageClass {f : Z → Z} (hf : Measurable f) (a : MeasureAlgebra ρ) :
    MeasureAlgebra ρ :=
  MeasureAlgebra.ofSet ρ (f ⁻¹' (MeasureAlgebra.representative ρ a).val)
    (hf (MeasureAlgebra.representative ρ a).property)

private theorem preimageClass_ofSet {f : Z → Z} (hf : MeasurePreserving f ρ ρ)
    {s : Set Z} (hs : MeasurableSet s) :
    preimageClass hf.measurable (MeasureAlgebra.ofSet ρ s hs) =
      MeasureAlgebra.ofSet ρ (f ⁻¹' s) (hf.measurable hs) := by
  apply (MeasureAlgebra.ofSet_eq_iff ρ _ _).mpr
  apply hf.quasiMeasurePreserving.preimage_ae_eq
  exact (MeasureAlgebra.ofSet_eq_iff ρ _ _).mp (MeasureAlgebra.ofSet_representative ρ _)

private theorem preimageClass_mono {f : Z → Z} (hf : MeasurePreserving f ρ ρ) :
    Monotone (preimageClass (ρ := ρ) hf.measurable) := by
  intro a b hab
  apply (MeasureAlgebra.ofSet_le_iff ρ _ _).mpr
  apply hf.quasiMeasurePreserving.preimage_mono_ae
  rwa [← MeasureAlgebra.ofSet_le_iff ρ (MeasureAlgebra.representative ρ a).property
    (MeasureAlgebra.representative ρ b).property, MeasureAlgebra.ofSet_representative,
    MeasureAlgebra.ofSet_representative]

private theorem preimageClass_inverse {f g : Z → Z} (hf : MeasurePreserving f ρ ρ)
    (hg : MeasurePreserving g ρ ρ) (hinv : f ∘ g =ᵐ[ρ] id) :
    Function.LeftInverse (preimageClass (ρ := ρ) hg.measurable) (preimageClass hf.measurable) := by
  intro a
  rw [← MeasureAlgebra.ofSet_representative ρ a]
  rw [preimageClass_ofSet hf, preimageClass_ofSet hg]
  apply (MeasureAlgebra.ofSet_eq_iff ρ _ _).mpr
  exact hinv.mono fun x hx => by
    simpa only [mem_preimage, Function.comp_apply, id_eq] using
      congrArg (fun y => y ∈ (MeasureAlgebra.representative ρ a).val) hx

/-- Pullback is an order automorphism on the original measurable-event classes. -/
def eventPullback (φ : MeasurePreservingAEEquiv ρ) : MeasureAlgebra ρ ≃o MeasureAlgebra ρ where
  toFun := preimageClass φ.measurePreserving_forward.measurable
  invFun := preimageClass φ.measurePreserving_backward.measurable
  left_inv := preimageClass_inverse φ.measurePreserving_forward φ.measurePreserving_backward φ.right_inv
  right_inv := preimageClass_inverse φ.measurePreserving_backward φ.measurePreserving_forward φ.left_inv
  map_rel_iff' := by
    intro a b
    change preimageClass φ.measurePreserving_forward.measurable a ≤
      preimageClass φ.measurePreserving_forward.measurable b ↔ a ≤ b
    refine ⟨fun h => ?_, fun h => preimageClass_mono φ.measurePreserving_forward h⟩
    simpa only [preimageClass_inverse φ.measurePreserving_forward φ.measurePreserving_backward
      φ.right_inv _] using preimageClass_mono φ.measurePreserving_backward h

@[simp] theorem eventPullback_ofSet (φ : MeasurePreservingAEEquiv ρ)
    {s : Set Z} (hs : MeasurableSet s) :
    φ.eventPullback (MeasureAlgebra.ofSet ρ s hs) =
      MeasureAlgebra.ofSet ρ (φ.forward ⁻¹' s) (φ.measurePreserving_forward.measurable hs) :=
  preimageClass_ofSet φ.measurePreserving_forward hs

@[simp] theorem eventPullback_mass (φ : MeasurePreservingAEEquiv ρ) (a : MeasureAlgebra ρ) :
    MeasureAlgebra.mass ρ (φ.eventPullback a) = MeasureAlgebra.mass ρ a := by
  rw [← MeasureAlgebra.ofSet_representative ρ a, eventPullback_ofSet,
    MeasureAlgebra.mass_ofSet, MeasureAlgebra.mass_ofSet]
  exact φ.measurePreserving_forward.measure_preimage
    (MeasureAlgebra.representative ρ a).property.nullMeasurableSet

/-- For a conull bijection, take the preimage in its domain and view it as a set in the
original space. Its class is the pulled-back event. -/
theorem eventPullback_ofConull_ofSet {s t : Set Z} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs' : ∀ᵐ x ∂ρ, x ∈ s) (ht' : ∀ᵐ x ∂ρ, x ∈ t)
    (e : s ≃ᵐ t) (he : MeasurePreserving e (ρ.comap Subtype.val) (ρ.comap Subtype.val))
    {B : Set Z} (hB : MeasurableSet B) :
    (ofConull hs ht hs' ht' e he).eventPullback (MeasureAlgebra.ofSet ρ B hB) =
      MeasureAlgebra.ofSet ρ (Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' B)))
        ((MeasurableEmbedding.subtype_coe hs).measurableSet_image'
          (e.measurable (measurable_subtype_coe hB))) := by
  rw [eventPullback_ofSet]
  apply (MeasureAlgebra.ofSet_eq_iff ρ _ _).mpr
  filter_upwards [hs'] with x hx
  apply propext
  change (ofConull hs ht hs' ht' e he).forward (⟨x, hx⟩ : s).val ∈ B ↔
    x ∈ Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' B))
  rw [ofConull_forward_apply]
  exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, by
    rintro ⟨y, hy, hxy⟩
    obtain rfl : y = (⟨x, hx⟩ : s) := Subtype.ext hxy
    exact hy⟩

/-- The zero extension of a pulled-back representative from a Borel subspace. -/
def conullScalarRepresentative {s t : Set Z} (e : s ≃ᵐ t) (h : Z → ℝ) : Z → ℝ :=
  extendFrom (h ∘ Subtype.val ∘ e) (fun _ => 0)

theorem conullScalarRepresentative_apply {s t : Set Z} (e : s ≃ᵐ t) (h : Z → ℝ) (x : s) :
    conullScalarRepresentative e h x = h (e x).val :=
  extendFrom_apply (h ∘ Subtype.val ∘ e) _ x

theorem conullScalarRepresentative_apply_of_notMem {s t : Set Z}
    (e : s ≃ᵐ t) (h : Z → ℝ) {x : Z} (hx : x ∉ s) :
    conullScalarRepresentative e h x = 0 :=
  extendFrom_apply_of_notMem _ _ hx

theorem measurable_conullScalarRepresentative {s t : Set Z} (hs : MeasurableSet s)
    (e : s ≃ᵐ t) {h : Z → ℝ} (hh : Measurable h) :
    Measurable (conullScalarRepresentative e h) :=
  measurable_extendFrom hs (hh.comp (measurable_subtype_coe.comp e.measurable)) measurable_const

variable [SigmaFinite ρ]

local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local notation "S" => IntrinsicRationalScalar (MeasureAlgebra ρ) ⊥ ⊤
local notation "T" => IntrinsicRealScalar (MeasureAlgebra ρ) ⊥ ⊤

/-- Pullback on scalars with rational cuts. -/
abbrev rationalScalarPullback (φ : MeasurePreservingAEEquiv ρ) : S ≃o S :=
  intrinsicScalarOrderIsoOfBooleanIso φ.eventPullback

/-- Pullback on scalars with all real cuts. -/
abbrev scalarPullback (φ : MeasurePreservingAEEquiv ρ) : T ≃o T :=
  intrinsicRealScalarOrderIsoOfBooleanIso φ.eventPullback

@[simp] theorem scalarPullback_cut (φ : MeasurePreservingAEEquiv ρ) (f : T) (r : ℝ) :
    (φ.scalarPullback f).cut r = φ.eventPullback (f.cut r) := rfl

@[simp] theorem scalarPullback_coordinateModelScalar (φ : MeasurePreservingAEEquiv ρ)
    (h : Z → ℝ) (hh : Measurable h) :
    φ.scalarPullback (coordinateModelScalar ρ h hh) =
      coordinateModelScalar ρ (h ∘ φ.forward) (hh.comp φ.measurePreserving_forward.measurable) := by
  apply IntrinsicRealScalar.ext_rat
  intro q
  rw [scalarPullback_cut, coordinateModelScalar_cut, coordinateModelScalar_cut, eventPullback_ofSet]
  rfl

@[simp] theorem rationalScalarPullback_coordinateModelScalar (φ : MeasurePreservingAEEquiv ρ)
    (h : Z → ℝ) (hh : Measurable h) :
    φ.rationalScalarPullback (coordinateModelScalar ρ h hh).toRational =
      (coordinateModelScalar ρ (h ∘ φ.forward)
        (hh.comp φ.measurePreserving_forward.measurable)).toRational :=
  congrArg IntrinsicRealScalar.toRational (φ.scalarPullback_coordinateModelScalar h hh)

/-- Pullback by a conull-domain bijection acts by the manuscript's zero extension. -/
theorem scalarPullback_ofConull_coordinateModelScalar {s t : Set Z}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hs' : ∀ᵐ x ∂ρ, x ∈ s)
    (ht' : ∀ᵐ x ∂ρ, x ∈ t) (e : s ≃ᵐ t)
    (he : MeasurePreserving e (ρ.comap Subtype.val) (ρ.comap Subtype.val))
    (h : Z → ℝ) (hh : Measurable h) :
    (ofConull hs ht hs' ht' e he).scalarPullback (coordinateModelScalar ρ h hh) =
      coordinateModelScalar ρ (conullScalarRepresentative e h)
        (measurable_conullScalarRepresentative hs e hh) := by
  rw [scalarPullback_coordinateModelScalar, coordinateModelScalar_eq_iff_ae]
  filter_upwards [hs'] with x hx
  change h ((ofConull hs ht hs' ht' e he).forward (⟨x, hx⟩ : s).val) =
    conullScalarRepresentative e h (⟨x, hx⟩ : s).val
  rw [ofConull_forward_apply, conullScalarRepresentative_apply]

/-- The exponent is fixed as a scalar exactly when its representative is fixed
almost everywhere. Pointwise fixedness on the conull domain suffices. -/
theorem rationalScalarPullback_fixed_iff_ae (φ : MeasurePreservingAEEquiv ρ)
    (k : Z → ℝ) (hk : Measurable k) :
    φ.rationalScalarPullback (coordinateModelScalar ρ k hk).toRational =
      (coordinateModelScalar ρ k hk).toRational ↔ k ∘ φ.forward =ᵐ[ρ] k := by
  rw [rationalScalarPullback_coordinateModelScalar, coordinateModelScalar_toRational_eq_iff_ae]

theorem rationalScalarPullback_ofConull_fixed {s t : Set Z}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hs' : ∀ᵐ x ∂ρ, x ∈ s)
    (ht' : ∀ᵐ x ∂ρ, x ∈ t) (e : s ≃ᵐ t)
    (he : MeasurePreserving e (ρ.comap Subtype.val) (ρ.comap Subtype.val))
    (k : Z → ℝ) (hk : Measurable k) (hfix : ∀ x : s, k (e x).val = k x) :
    (ofConull hs ht hs' ht' e he).rationalScalarPullback (coordinateModelScalar ρ k hk).toRational =
      (coordinateModelScalar ρ k hk).toRational := by
  rw [rationalScalarPullback_fixed_iff_ae]
  filter_upwards [hs'] with x hx
  change k ((ofConull hs ht hs' ht' e he).forward (⟨x, hx⟩ : s).val) = k x
  rw [ofConull_forward_apply]
  exact hfix ⟨x, hx⟩

end MeasurePreservingAEEquiv

section BooleanPullback

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  (hcSup : ∀ a, IsLUB (range a) (cSup a)) (m : BooleanSigmaMeasureData C cSup)
  (e : C ≃o C)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "P" => intrinsicScalarOrderIsoOfBooleanIso e
local notation "ν" => booleanStoneMeasure cSup hcSup m
local notation "d" => booleanStoneEventOrderIso cSup hcSup m
local notation "hd0" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "hd1" => booleanStoneEventOrderIso_top cSup hcSup m

/-- A Boolean automorphism commutes with every finite-input Borel scalar operation. -/
theorem booleanPullback_borel {n : ℕ} (f : Fin n → S) (H : (Fin n → ℝ) → ℝ)
    (hH : Measurable H) :
    P (booleanStoneBorelApply cSup hcSup m f H hH) =
      booleanStoneBorelApply cSup hcSup m (fun i => P (f i)) H hH :=
  intrinsicScalarMap_borel ν ν d d hd0 hd1 hd0 hd1 cSup cSup hcSup hcSup
    (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e) f H hH

variable (hmass : ∀ a, m.mass (e a) = m.mass a)

include hmass in
/-- The distribution integral of the positive part, including infinity, is invariant. -/
theorem booleanPullback_positiveIntegral (f : IntrinsicRealScalar C ⊥ ⊤) :
    intrinsicPositiveIntegral m.mass (intrinsicRealScalarOrderIsoOfBooleanIso e f) =
      intrinsicPositiveIntegral m.mass f :=
  lintegral_congr fun r => hmass (f.cut r)

include hmass in
theorem booleanPullback_scalarPositiveIntegral (f : S) :
    booleanStoneScalarPositiveIntegral cSup hcSup m (P f) =
      booleanStoneScalarPositiveIntegral cSup hcSup m f := by
  have hreal : intrinsicRealScalar ν d hd0 hd1 (P f) =
      intrinsicRealScalarOrderIsoOfBooleanIso e (intrinsicRealScalar ν d hd0 hd1 f) := by
    apply IntrinsicRealScalar.toRational_injective
    rw [intrinsicRealScalarOrderIsoOfBooleanIso_toRational,
      intrinsicRealScalar_toRational, intrinsicRealScalar_toRational]
  change intrinsicPositiveIntegral m.mass (intrinsicRealScalar ν d hd0 hd1 (P f)) = _
  rw [hreal]
  exact booleanPullback_positiveIntegral m e hmass _

private theorem booleanPullback_neg (f : S) :
    P (intrinsicScalarNeg ν d hd0 hd1 f) = intrinsicScalarNeg ν d hd0 hd1 (P f) := by
  simpa only [booleanStoneBorelApply, intrinsicScalarNeg, intrinsicScalarUnary,
    Matrix.cons_val_zero] using
    booleanPullback_borel hcSup m e ![f] (fun x => -x 0) ((measurable_pi_apply 0).neg)

private theorem booleanPullback_abs (f : S) :
    P (intrinsicScalarAbs ν d hd0 hd1 f) = intrinsicScalarAbs ν d hd0 hd1 (P f) := by
  simpa only [booleanStoneBorelApply, intrinsicScalarAbs, intrinsicScalarUnary,
    Matrix.cons_val_zero] using
    booleanPullback_borel hcSup m e ![f] (fun x => |x 0|) ((measurable_pi_apply 0).abs)

private theorem booleanPullback_add (f g : S) :
    P (intrinsicScalarAdd ν d hd0 hd1 f g) = intrinsicScalarAdd ν d hd0 hd1 (P f) (P g) := by
  rw [intrinsicScalarAdd, intrinsicScalarBinary, ← booleanStoneBorelApply]
  rw [booleanPullback_borel hcSup m e]
  unfold booleanStoneBorelApply intrinsicScalarBinary
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem booleanPullback_smul (c : ℝ) (f : S) :
    P (intrinsicScalarSmul ν d hd0 hd1 c f) = intrinsicScalarSmul ν d hd0 hd1 c (P f) := by
  simpa only [booleanStoneBorelApply, intrinsicScalarSmul, intrinsicScalarUnary,
    Matrix.cons_val_zero] using
    booleanPullback_borel hcSup m e ![f] (fun x => c * x 0)
      (measurable_const.mul (measurable_pi_apply 0))

include hmass in
theorem booleanPullback_integrable_iff (f : S) :
    booleanStoneScalarIntegrable cSup hcSup m (P f) ↔
      booleanStoneScalarIntegrable cSup hcSup m f := by
  change booleanStoneScalarPositiveIntegral cSup hcSup m (intrinsicScalarAbs ν d hd0 hd1 (P f)) < ∞ ↔
    booleanStoneScalarPositiveIntegral cSup hcSup m (intrinsicScalarAbs ν d hd0 hd1 f) < ∞
  rw [← booleanPullback_abs hcSup m e, booleanPullback_scalarPositiveIntegral hcSup m e hmass]

include hmass in
theorem booleanPullback_integral (f : S) :
    booleanStoneScalarIntegral cSup hcSup m (P f) = booleanStoneScalarIntegral cSup hcSup m f := by
  unfold booleanStoneScalarIntegral intrinsicScalarIntegral
  rw [← booleanPullback_neg hcSup m e]
  exact congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal)
    (booleanPullback_scalarPositiveIntegral hcSup m e hmass f)
    (booleanPullback_scalarPositiveIntegral hcSup m e hmass _)

include hmass in
/-- Transporting both inputs preserves the literal cut-distribution modular. -/
theorem booleanPullback_modular (f p : S) :
    booleanStoneNakanoModular cSup hcSup m (P f) (P p) =
      booleanStoneNakanoModular cSup hcSup m f p := by
  have hpower : P (booleanStoneVariablePower cSup hcSup m f p) =
      booleanStoneVariablePower cSup hcSup m (P f) (P p) := by
    unfold booleanStoneVariablePower
    rw [booleanPullback_borel hcSup m e]
    congr 1
    funext i
    fin_cases i <;> rfl
  change booleanStoneScalarPositiveIntegral cSup hcSup m
      (booleanStoneVariablePower cSup hcSup m (P f) (P p)) =
    booleanStoneScalarPositiveIntegral cSup hcSup m (booleanStoneVariablePower cSup hcSup m f p)
  rw [← hpower, booleanPullback_scalarPositiveIntegral hcSup m e hmass]

end BooleanPullback

namespace BooleanNakanoData

variable {K : CompactNakanoRange} (B : BooleanNakanoData K) (e : B.Events ≃o B.Events)
  (hmass : ∀ a, B.measure.mass (e a) = B.measure.mass a)

local notation "P" => intrinsicScalarOrderIsoOfBooleanIso e

include hmass

theorem modular_pullback (hp : P B.exponent = B.exponent) (f : B.Scalar) :
    B.modular (P f) B.exponent = B.modular f B.exponent := by
  have h := booleanPullback_modular B.isLUB_countableSup B.measure e hmass f B.exponent
  rwa [hp] at h

/-- On the original finite-modular domain, pullback is an order automorphism. -/
def pullbackOrderIso (hp : P B.exponent = B.exponent) : B.Space ≃o B.Space where
  toFun f := ⟨P f.val, by
    change B.modular (P f.val) B.exponent < ∞
    rw [B.modular_pullback e hmass hp]
    exact f.property⟩
  invFun f := ⟨(P).symm f.val, by
    change B.modular ((P).symm f.val) B.exponent < ∞
    rw [← B.modular_pullback e hmass hp, OrderIso.apply_symm_apply]
    exact f.property⟩
  left_inv f := Subtype.ext ((P).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((P).apply_symm_apply f.val)
  map_rel_iff' := by
    intro f g
    exact (P).le_iff_le

@[simp] theorem pullbackOrderIso_val (hp : P B.exponent = B.exponent) (f : B.Space) :
    (B.pullbackOrderIso e hmass hp f).val = P f.val := rfl

/-- The same order automorphism is a surjective linear isometry for the Luxemburg norm. -/
def pullbackLinearIsometryEquiv (hp : P B.exponent = B.exponent) : B.Space ≃ₗᵢ[ℝ] B.Space where
  toEquiv := (B.pullbackOrderIso e hmass hp).toEquiv
  map_add' f g := by
    apply Subtype.ext
    rw [intrinsicNakano_add_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
      B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep,
      intrinsicNakano_add_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
        B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep]
    exact booleanPullback_add B.isLUB_countableSup B.measure e f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    simp only [RingHom.id_apply]
    rw [intrinsicNakano_smul_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
      B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep,
      intrinsicNakano_smul_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
        B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep]
    exact booleanPullback_smul B.isLUB_countableSup B.measure e c f.val
  norm_map' f := by
    rw [B.norm_eq, B.norm_eq]
    apply congrArg sInf
    ext c
    change (0 < c ∧ B.modular
      (intrinsicScalarSmul B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top c⁻¹ (P f.val))
      B.exponent ≤ 1) ↔ (0 < c ∧ B.modular
      (intrinsicScalarSmul B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top c⁻¹ f.val)
      B.exponent ≤ 1)
    rw [← booleanPullback_smul B.isLUB_countableSup B.measure e, B.modular_pullback e hmass hp]

@[simp] theorem pullbackLinearIsometryEquiv_apply (hp : P B.exponent = B.exponent) (f : B.Space) :
    B.pullbackLinearIsometryEquiv e hmass hp f = B.pullbackOrderIso e hmass hp f := rfl

end BooleanNakanoData

section CoordinateNakano

variable {ρ : Measure Z} [SigmaFinite ρ]

local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local notation "S" => IntrinsicRationalScalar (MeasureAlgebra ρ) ⊥ ⊤
local notation "hsup" => coordinateModelCountableSup_isLUB ρ
local notation "m" => coordinateModelMeasureData ρ

/-- The original Boolean value of a Borel condition on a coordinate representative. -/
theorem coordinateModelScalar_borelValue (k : Z → ℝ) (hk : Measurable k)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (booleanStoneUnaryBorelEvaluation (coordinateModelCountableSup ρ) hsup m
      (coordinateModelScalar ρ k hk).toRational).value A hA =
      MeasureAlgebra.ofSet ρ (k ⁻¹' A) (hk hA) := by
  refine SigmaBooleanEvaluation.value_eq_of_ratUpperCuts _
    ((canonicalCoordinate ρ).comap k hk) ?_ hA
  intro q
  exact (intrinsicBorelEvaluation_coordinateCut _ _ _ _ (coordinateModelCountableSup ρ) hsup
    (fun _ : Fin 1 => (coordinateModelScalar ρ k hk).toRational) 0 q).trans
      (coordinateModelScalar_cut ρ k hk q)

/-- Chapter 1's Nakano data on the original measure algebra of the coordinate. -/
def coordinateModelNakanoData (K : CompactNakanoRange) (k : Z → ℝ) (hk : Measurable k)
    (hK : ∀ᵐ x ∂ρ, k x ∈ K.values) : BooleanNakanoData K where
  Events := MeasureAlgebra ρ
  boolean := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
  countableSup := coordinateModelCountableSup ρ
  isLUB_countableSup := hsup
  measure := m
  exponent := (coordinateModelScalar ρ k hk).toRational
  exponent_mem := by
    rw [coordinateModelScalar_borelValue]
    have huniv : MeasureAlgebra.ofSet ρ univ MeasurableSet.univ = ⊤ :=
      (canonicalCoordinate ρ).map_univ
    rw [← huniv, MeasureAlgebra.ofSet_eq_iff]
    filter_upwards [hK] with x hx
    exact propext (iff_of_true hx (mem_univ x))

namespace MeasurePreservingAEEquiv

/-- When the exponent is fixed, pullback preserves the modular on every original scalar. -/
theorem modular_rationalScalarPullback (φ : MeasurePreservingAEEquiv ρ) {p : S}
    (hp : φ.rationalScalarPullback p = p) (f : S) :
    booleanStoneNakanoModular (coordinateModelCountableSup ρ) hsup m (φ.rationalScalarPullback f) p =
      booleanStoneNakanoModular (coordinateModelCountableSup ρ) hsup m f p := by
  have h := booleanPullback_modular hsup m φ.eventPullback φ.eventPullback_mass f p
  change booleanStoneNakanoModular (coordinateModelCountableSup ρ) hsup m
    (φ.rationalScalarPullback f) (φ.rationalScalarPullback p) = _ at h
  rwa [hp] at h

/-- For a fixed exponent representative, the original Nakano lattice carries the
pullback as a linear isometric automorphism. Its order isomorphism is `pullbackOrderIso`. -/
def nakanoPullback (φ : MeasurePreservingAEEquiv ρ) (K : CompactNakanoRange)
    (k : Z → ℝ) (hk : Measurable k) (hK : ∀ᵐ x ∂ρ, k x ∈ K.values)
    (hp : k ∘ φ.forward =ᵐ[ρ] k) :
    (coordinateModelNakanoData K k hk hK).Space ≃ₗᵢ[ℝ]
      (coordinateModelNakanoData K k hk hK).Space :=
  (coordinateModelNakanoData K k hk hK).pullbackLinearIsometryEquiv φ.eventPullback
    φ.eventPullback_mass ((φ.rationalScalarPullback_fixed_iff_ae k hk).mpr hp)

@[simp] theorem nakanoPullback_val (φ : MeasurePreservingAEEquiv ρ) (K : CompactNakanoRange)
    (k : Z → ℝ) (hk : Measurable k) (hK : ∀ᵐ x ∂ρ, k x ∈ K.values)
    (hp : k ∘ φ.forward =ᵐ[ρ] k) (f : (coordinateModelNakanoData K k hk hK).Space) :
    (φ.nakanoPullback K k hk hK hp f).val = φ.rationalScalarPullback f.val := rfl

end MeasurePreservingAEEquiv
end CoordinateNakano

end
end NakanoLattices
