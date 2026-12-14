import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice
import NakanoLattices.MeasureAlgebras.BooleanWeightedEvents

/-! Signed event projections on the original Boolean measure algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ u, IsLUB (range u) (cSup u)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "X" => BooleanNakanoSpace m p
local notation "F" => fun β f hf => IntrinsicRealScalar.toRational (coordinateScalar β hcSup f hf)

private theorem indicator_coordinate_cut {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C cSup) (A : Set Z) (hA : MeasurableSet A)
    (f : Z → ℝ) (hf : Measurable f) (t : ℚ) :
    (F β (A.indicator f) (hf.indicator hA)).cut t =
      (β.value A hA ⊓ (F β f hf).cut t) ⊔ (if t < 0 then (β.value A hA)ᶜ else ⊥) := by
  have hcast : ((t : ℝ) < 0) ↔ t < 0 := Rat.cast_lt_zero
  change β.value (A.indicator f ⁻¹' Ioi (t : ℝ)) _ = _
  by_cases ht : t < 0
  · have hset : A.indicator f ⁻¹' Ioi (t : ℝ) = (A ∩ f ⁻¹' Ioi (t : ℝ)) ∪ Aᶜ := by
      ext z
      by_cases hz : z ∈ A <;> simp [hz, hcast.mpr ht]
    calc
      _ = β.value _ ((hA.inter (hf measurableSet_Ioi)).union hA.compl) := by congr 1
      _ = _ := by rw [β.map_union hcSup _ _ (hA.inter (hf measurableSet_Ioi)) hA.compl,
        β.map_inter hcSup, β.map_compl, if_pos ht]; rfl
  · have hset : A.indicator f ⁻¹' Ioi (t : ℝ) = A ∩ f ⁻¹' Ioi (t : ℝ) := by
      ext z
      by_cases hz : z ∈ A <;> simp [hz, mt hcast.mp ht]
    calc
      _ = β.value _ (hA.inter (hf measurableSet_Ioi)) := by congr 1
      _ = _ := by rw [β.map_inter hcSup, if_neg ht, sup_bot_eq]; rfl

private theorem coord_eq {ι : Type*} [Countable ι] (u : ι → S) (i : ι) :
    F (intrinsicJointBorel cSup hcSup u) (Function.eval i) (measurable_pi_apply i) = u i :=
  IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u i)

private abbrev positiveEvent {ι : Type*} (i : ι) : Set (ι → ℝ) := Function.eval i ⁻¹' Ioi (0 : ℝ)

private theorem value_positiveEvent {ι : Type*} [Countable ι] (u : ι → S) (i : ι) (e : C)
    (hi : u i = booleanScalarIndicator cSup hcSup e) :
    (intrinsicJointBorel cSup hcSup u).value (positiveEvent i) (measurable_pi_apply i measurableSet_Ioi) = e := by
  have h := congrArg (fun (f : S) => f.cut 0) (coord_eq (hcSup := hcSup) u i)
  simpa [positiveEvent, coordinateScalar, IntrinsicRealScalar.toRational, hi] using h

/-- Restrict a signed scalar to an event and extend it by zero. -/
def booleanScalarOnEvent (e : C) (f : S) : S :=
  F (intrinsicJointBorel cSup hcSup ![f, booleanScalarIndicator cSup hcSup e])
    ((positiveEvent (1 : Fin 2)).indicator (Function.eval 0))
    ((measurable_pi_apply 0).indicator (measurable_pi_apply 1 measurableSet_Ioi))

@[simp] theorem booleanScalarOnEvent_cut (e : C) (f : S) (t : ℚ) :
    (booleanScalarOnEvent (cSup := cSup) (hcSup := hcSup) e f).cut t =
      (e ⊓ f.cut t) ⊔ (if t < 0 then eᶜ else ⊥) := by
  unfold booleanScalarOnEvent
  rw [indicator_coordinate_cut _ _ (measurable_pi_apply 1 measurableSet_Ioi) _
    (measurable_pi_apply 0), coord_eq, value_positiveEvent _ 1 e rfl]
  rfl

theorem booleanScalarOnEvent_coordinate {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C cSup) (A : Set Z) (hA : MeasurableSet A)
    (f : Z → ℝ) (hf : Measurable f) :
    booleanScalarOnEvent (hcSup := hcSup) (β.value A hA) (F β f hf) =
      F β (A.indicator f) (hf.indicator hA) := by
  apply IntrinsicRationalScalar.ext
  intro t
  rw [booleanScalarOnEvent_cut, indicator_coordinate_cut]

namespace BooleanNakanoSpace

local notation "mask" => booleanScalarOnEvent (cSup := cSup) (hcSup := hcSup)

private theorem abs_mask_le (e : C) (f : S) :
    booleanScalarAbs cSup hcSup (mask e f) ≤ booleanScalarAbs cSup hcSup f := by
  let u : Fin 2 → S := ![f, booleanScalarIndicator cSup hcSup e]
  let β := intrinsicJointBorel cSup hcSup u
  let A := positiveEvent (1 : Fin 2)
  have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  have hx : Measurable x := measurable_pi_apply 0
  change booleanScalarAbs cSup hcSup (F β (A.indicator x) (hx.indicator hA)) ≤
    booleanScalarAbs cSup hcSup f
  rw [← show F β x hx = f from coord_eq u 0, booleanScalarAbs_coordinate, booleanScalarAbs_coordinate]
  apply coordinateScalar_le_of_le
  intro z
  by_cases hz : z ∈ A <;> simp [hz]

/-- Multiply a vector by the indicator of an original event. -/
def eventProjection (e : C) (x : X) : X :=
  ⟨mask e x.scalar, (booleanNakanoModular_mono_abs cSup hcSup m _ _ p.scalar
    (abs_mask_le e x.scalar)).trans_lt x.finite_modular⟩

@[simp] theorem scalar_eventProjection (e : C) (x : X) :
    (eventProjection e x).scalar = mask e x.scalar := rfl

theorem norm_eventProjection_le (e : C) (x : X) : ‖eventProjection e x‖ ≤ ‖x‖ := by
  apply norm_le_norm_of_abs_le_abs
  apply scalar_le_iff.mp
  rw [scalar_abs, scalar_abs, scalar_eventProjection]
  exact abs_mask_le e x.scalar

theorem support_eventProjection (e : C) (x : X) :
    booleanScalarSupport cSup hcSup (eventProjection e x).scalar =
      e ⊓ booleanScalarSupport cSup hcSup x.scalar := by
  let u : Fin 2 → S := ![x.scalar, booleanScalarIndicator cSup hcSup e]
  let β := intrinsicJointBorel cSup hcSup u
  let A := positiveEvent (1 : Fin 2)
  have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
  let f : (Fin 2 → ℝ) → ℝ := Function.eval 0
  have hf : Measurable f := measurable_pi_apply 0
  change booleanScalarSupport cSup hcSup (F β (A.indicator f) (hf.indicator hA)) = _
  rw [← show F β f hf = x.scalar from coord_eq u 0,
    booleanScalarSupport_coordinate, booleanScalarSupport_coordinate,
    ← value_positiveEvent u 1 e rfl, ← β.map_inter hcSup]
  congr 1
  ext z
  change (A.indicator f z ≠ 0) ↔ z ∈ A ∧ f z ≠ 0
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, and_iff_right hz]
  · rw [indicator_of_notMem hz]
    simp [hz]

/-- The projection fixes exactly the vectors supported below its event. -/
theorem eventProjection_eq_self_iff (e : C) (x : X) :
    eventProjection e x = x ↔ booleanScalarSupport cSup hcSup x.scalar ≤ e := by
  constructor
  · intro h
    rw [← h, support_eventProjection]
    exact inf_le_left
  · intro hx
    apply ext
    apply IntrinsicRationalScalar.ext
    intro t
    rw [scalar_eventProjection, booleanScalarOnEvent_cut]
    let β := booleanScalarEvaluation cSup hcSup x.scalar
    have hcut : β.value (Ioi (t : ℝ)) measurableSet_Ioi = x.scalar.cut t :=
      booleanScalarEvaluation_cut cSup hcSup x.scalar t
    by_cases ht : t < 0
    · have htc : (t : ℝ) < 0 := Rat.cast_lt_zero.mpr ht
      have hzero : eᶜ ≤ β.value ({0} : Set ℝ) (measurableSet_singleton 0) := by
        have h := compl_le_compl hx
        change eᶜ ≤ (β.value ({0} : Set ℝ)ᶜ (measurableSet_singleton 0).compl)ᶜ at h
        rwa [β.map_compl, compl_compl] at h
      have hcompl : eᶜ ≤ x.scalar.cut t := hzero.trans (hcut ▸
        coordinateValue_mono cSup hcSup β (measurableSet_singleton 0) measurableSet_Ioi
          (singleton_subset_iff.mpr htc))
      rw [if_pos ht, sup_inf_right, sup_compl_eq_top, top_inf_eq, sup_eq_left.mpr hcompl]
    · have htc : 0 ≤ (t : ℝ) := Rat.cast_nonneg.mpr (le_of_not_gt ht)
      have hs : x.scalar.cut t ≤ booleanScalarSupport cSup hcSup x.scalar := by
        rw [← hcut]
        exact coordinateValue_mono cSup hcSup β measurableSet_Ioi (measurableSet_singleton 0).compl
          (fun z hz => show z ≠ 0 from (htc.trans_lt hz).ne')
      rw [if_neg ht, sup_bot_eq, inf_eq_right.mpr (hs.trans hx)]

@[simp] theorem eventProjection_zero (e : C) : eventProjection e (0 : X) = 0 := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro t
  simp only [scalar_eventProjection, scalar_zero, booleanScalarOnEvent_cut, booleanScalarConst_cut,
    Rat.cast_lt_zero]
  by_cases ht : t < 0 <;> simp [ht]

@[simp] theorem eventProjection_sup (e : C) (x y : X) :
    eventProjection e (x ⊔ y) = eventProjection e x ⊔ eventProjection e y := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro t
  simp only [scalar_eventProjection, booleanScalarOnEvent_cut, scalar_sup_cut, inf_sup_left]
  ac_rfl

@[simp] theorem eventProjection_inf (e : C) (x y : X) :
    eventProjection e (x ⊓ y) = eventProjection e x ⊓ eventProjection e y := by
  apply ext
  apply IntrinsicRationalScalar.ext
  intro t
  simp only [scalar_eventProjection, booleanScalarOnEvent_cut, scalar_inf, booleanScalarInf_cut,
    ← inf_inf_distrib_left, ← sup_inf_right]

private theorem eventProjection_unary (e : C) (x y : X)
    (f : ℝ → ℝ) (hf : Measurable f) (hzero : f 0 = 0)
    (hscalar : ∀ {Z : Type} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)
      (g : Z → ℝ) (hg : Measurable g), x.scalar = F β g hg →
        y.scalar = F β (f ∘ g) (hf.comp hg)) :
    let u : Fin 2 → S := ![x.scalar, booleanScalarIndicator cSup hcSup e]
    let β := intrinsicJointBorel cSup hcSup u
    let A := positiveEvent (1 : Fin 2)
    let g : (Fin 2 → ℝ) → ℝ := Function.eval 0
    have hg : Measurable g := measurable_pi_apply 0
    have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
    (eventProjection e y).scalar = F β (f ∘ A.indicator g) (hf.comp (hg.indicator hA)) := by
  dsimp only
  let u : Fin 2 → S := ![x.scalar, booleanScalarIndicator cSup hcSup e]
  let β := intrinsicJointBorel cSup hcSup u
  let A := positiveEvent (1 : Fin 2)
  let g : (Fin 2 → ℝ) → ℝ := Function.eval 0
  have hg : Measurable g := measurable_pi_apply 0
  have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
  have hy := hscalar β g hg (coord_eq u 0).symm
  have hfun : A.indicator (f ∘ g) = f ∘ A.indicator g := by
    funext z
    by_cases hz : z ∈ A <;> simp [hz, hzero]
  calc
    _ = mask (β.value A hA) (F β (f ∘ g) (hf.comp hg)) :=
      congrArg₂ (fun event scalar => mask event scalar) (value_positiveEvent u 1 e rfl).symm hy
    _ = F β (A.indicator (f ∘ g)) ((hf.comp hg).indicator hA) :=
      booleanScalarOnEvent_coordinate β A hA _ _
    _ = _ := by congr 1

@[simp] theorem eventProjection_abs (e : C) (x : X) :
    eventProjection e |x| = |eventProjection e x| := by
  apply ext
  rw [eventProjection_unary e x |x| abs measurable_abs abs_zero
    (fun β g hg hx => by rw [scalar_abs, hx, booleanScalarAbs_coordinate]; rfl)]
  rw [scalar_abs]
  change _ = booleanScalarAbs cSup hcSup (F _ _ _)
  rw [booleanScalarAbs_coordinate]
  rfl

@[simp] theorem eventProjection_smul (e : C) (a : ℝ) (x : X) :
    eventProjection e (a • x) = a • eventProjection e x := by
  apply ext
  rw [eventProjection_unary e x (a • x) (fun t => a * t) (measurable_id.const_mul a)
    (mul_zero a) (fun β g hg hx => by rw [scalar_smul, hx, booleanScalarSmul_coordinate]; rfl)]
  rw [scalar_smul]
  change _ = booleanScalarSmul cSup hcSup a (F _ _ _)
  rw [booleanScalarSmul_coordinate]
  rfl

@[simp] theorem eventProjection_add (e : C) (x y : X) :
    eventProjection e (x + y) = eventProjection e x + eventProjection e y := by
  let u : Fin 3 → S := ![x.scalar, y.scalar, booleanScalarIndicator cSup hcSup e]
  let β := intrinsicJointBorel cSup hcSup u
  let A := positiveEvent (2 : Fin 3)
  have hA : MeasurableSet A := measurable_pi_apply 2 measurableSet_Ioi
  let f : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let g : (Fin 3 → ℝ) → ℝ := Function.eval 1
  have hf : Measurable f := measurable_pi_apply 0
  have hg : Measurable g := measurable_pi_apply 1
  apply ext
  simp only [scalar_eventProjection, scalar_add]
  rw [← show F β f hf = x.scalar from coord_eq u 0, ← show F β g hg = y.scalar from coord_eq u 1,
    ← value_positiveEvent u 2 e rfl, booleanScalarAdd_coordinate,
    booleanScalarOnEvent_coordinate, booleanScalarOnEvent_coordinate, booleanScalarOnEvent_coordinate,
    booleanScalarAdd_coordinate]
  have he : A.indicator (fun z => f z + g z) = (fun z => A.indicator f z + A.indicator g z) := by
    funext z
    by_cases hz : z ∈ A <;> simp [hz]
  congr 1

@[simp] theorem eventProjection_sub (e : C) (x y : X) :
    eventProjection e (x - y) = eventProjection e x - eventProjection e y := by
  have hneg : eventProjection e (-y) = -eventProjection e y := by
    rw [← neg_one_smul ℝ y, eventProjection_smul, neg_one_smul]
  rw [sub_eq_add_neg, eventProjection_add, hneg, sub_eq_add_neg]

@[simp] theorem eventProjection_idempotent (e : C) (x : X) :
    eventProjection e (eventProjection e x) = eventProjection e x := by
  exact (eventProjection_eq_self_iff e _).mpr ((support_eventProjection e x).trans_le inf_le_left)

theorem scalar_abs_eventProjection (e : C) (x : X) :
    |eventProjection e x|.scalar = booleanScalarPositivePartOn e |x|.scalar := by
  let u : Fin 2 → S := ![x.scalar, booleanScalarIndicator cSup hcSup e]
  let β := intrinsicJointBorel cSup hcSup u
  let A := positiveEvent (1 : Fin 2)
  have hA : MeasurableSet A := measurable_pi_apply 1 measurableSet_Ioi
  let f : (Fin 2 → ℝ) → ℝ := Function.eval 0
  have hf : Measurable f := measurable_pi_apply 0
  rw [← eventProjection_abs, scalar_eventProjection, scalar_abs,
    ← show F β f hf = x.scalar from coord_eq u 0, booleanScalarAbs_coordinate,
    ← value_positiveEvent u 1 e rfl, booleanScalarOnEvent_coordinate,
    booleanScalarPositivePartOn_coordinate _ _ _ hA _ hf.abs (fun z => abs_nonneg (f z))]

end BooleanNakanoSpace
end
end NakanoLattices
