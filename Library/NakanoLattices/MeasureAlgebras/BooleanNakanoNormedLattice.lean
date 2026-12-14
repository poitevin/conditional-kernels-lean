import NakanoLattices.MeasureAlgebras.BooleanNakanoGauge
import NakanoLattices.MeasureAlgebras.BooleanNakanoPowerLimits
import NakanoLattices.MeasureAlgebras.BooleanScalarSignCuts
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-! The normed vector lattice of finite-modular scalars over the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- A cut exponent with a Boolean-full bounding interval. -/
structure BooleanNakanoExponent where
  scalar : S
  lower : ℝ
  upper : ℝ
  one_le_lower : 1 ≤ lower
  lower_le_upper : lower ≤ upper
  full : (booleanScalarEvaluation cSup hcSup scalar).value (Icc lower upper) measurableSet_Icc = ⊤

/-- The finite-modular cut scalars, with their original Boolean events. -/
def BooleanNakanoSpace {cSup : (ℕ → C) → C} {hcSup : ∀ a, IsLUB (range a) (cSup a)}
    (m : BooleanSigmaMeasureData C cSup) (p : BooleanNakanoExponent cSup hcSup) :=
  {f : S // booleanNakanoModular cSup hcSup m f p.scalar < ∞}

namespace BooleanNakanoSpace

section Coordinates

variable {ι : Type*} [Countable ι] (u : ι → IntrinsicRationalScalar C ⊥ ⊤)

private theorem coordinate_projection (i : ι) :
    (coordinateScalar (intrinsicJointBorel cSup hcSup u) hcSup (Function.eval i)
      (measurable_pi_apply i)).toRational = u i :=
  IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u i)

local notation "β" => intrinsicJointBorel cSup hcSup u

private theorem coordinate_le_of_le {f g : (ι → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hle : (coordinateScalar β hcSup f hf).toRational ≤ (coordinateScalar β hcSup g hg).toRational)
    {h k : (ι → ℝ) → ℝ} (hh : Measurable h) (hk : Measurable k)
    (himp : ∀ x, f x ≤ g x → h x ≤ k x) :
    (coordinateScalar β hcSup h hh).toRational ≤ (coordinateScalar β hcSup k hk).toRational := by
  have hbad := (coordinateScalar_le_iff cSup hcSup β f g hf hg).mp hle
  apply (coordinateScalar_le_iff cSup hcSup β h k hh hk).mpr
  apply le_bot_iff.mp
  exact (coordinateValue_mono cSup hcSup β (measurableSet_lt hk hh) (measurableSet_lt hg hf)
    (fun x hx => lt_of_not_ge fun hxy => hx.not_ge (himp x hxy))).trans_eq hbad

end Coordinates

variable {cSup hcSup} {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => booleanNakanoModular cSup hcSup m
local notation "const" => booleanScalarConst cSup hcSup
local notation "scale" => booleanScalarSmul cSup hcSup
local notation "plus" => booleanScalarAdd cSup hcSup
local notation "minus" => booleanScalarNeg cSup hcSup

/-- The underlying cut scalar. -/
def scalar (x : X) : S := (show {f : S // Θ f p.scalar < ∞} from x).1

/-- The modular of a vector is the integral over its original Boolean cuts. -/
abbrev cutModular (x : X) : ℝ≥0∞ := booleanNakanoModular cSup hcSup m x.scalar p.scalar

theorem finite_modular (x : X) : Θ x.scalar p.scalar < ∞ :=
  (show {f : S // Θ f p.scalar < ∞} from x).2

@[ext] theorem ext {x y : X} (h : x.scalar = y.scalar) : x = y := Subtype.ext h

instance : PartialOrder X := inferInstanceAs (PartialOrder {f : S // Θ f p.scalar < ∞})

theorem scalar_le_iff {x y : X} : x.scalar ≤ y.scalar ↔ x ≤ y := Iff.rfl

instance : Zero X := ⟨show X from ⟨const 0, (booleanNakanoModular_zero cSup hcSup m p.scalar).trans_lt ENNReal.zero_lt_top⟩⟩

instance : Add X := ⟨fun x y => show X from ⟨plus x.scalar y.scalar,
  booleanNakanoModular_add_lt_top cSup hcSup m p.scalar p.one_le_lower p.lower_le_upper p.full
    x.scalar y.scalar x.finite_modular y.finite_modular⟩⟩

instance : SMul ℝ X := ⟨fun t x => show X from ⟨scale t x.scalar,
  booleanNakanoModular_realSmul_lt_top cSup hcSup m p.scalar p.one_le_lower p.full x.scalar x.finite_modular t⟩⟩

instance : Neg X := ⟨fun x => (-1 : ℝ) • x⟩

@[simp] theorem scalar_zero : (0 : X).scalar = const 0 := rfl
@[simp] theorem scalar_add (x y : X) : (x + y).scalar = plus x.scalar y.scalar := rfl
@[simp] theorem scalar_smul (t : ℝ) (x : X) : (t • x).scalar = scale t x.scalar := rfl

@[simp] theorem scalar_neg (x : X) : (-x).scalar = minus x.scalar := by
  change scale (-1) x.scalar = minus x.scalar
  let u : Fin 1 → S := fun _ => x.scalar
  change scale (-1) (u 0) = minus (u 0)
  rw [← coordinate_projection cSup hcSup u 0, booleanScalarSmul_coordinate, booleanScalarNeg_coordinate]
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [IntrinsicRealScalar.toRational, coordinateScalar, neg_one_mul]

instance : AddCommGroup X where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    apply ext
    simp only [scalar_add]
    let u : Fin 3 → S := ![x.scalar, y.scalar, z.scalar]
    change plus (plus (u 0) (u 1)) (u 2) = plus (u 0) (plus (u 1) (u 2))
    rw [← coordinate_projection cSup hcSup u 0, ← coordinate_projection cSup hcSup u 1,
      ← coordinate_projection cSup hcSup u 2]
    simp only [booleanScalarAdd_coordinate, add_assoc]
  zero_add x := by
    apply ext
    simp only [scalar_add, scalar_zero]
    let u : Fin 1 → S := fun _ => x.scalar
    change plus (const 0) (u 0) = u 0
    rw [← coordinate_projection cSup hcSup u 0,
      booleanScalarConst_coordinate cSup hcSup (intrinsicJointBorel cSup hcSup u)]
    simp only [booleanScalarAdd_coordinate, zero_add]
  add_zero x := by
    apply ext
    simp only [scalar_add, scalar_zero]
    let u : Fin 1 → S := fun _ => x.scalar
    change plus (u 0) (const 0) = u 0
    rw [← coordinate_projection cSup hcSup u 0,
      booleanScalarConst_coordinate cSup hcSup (intrinsicJointBorel cSup hcSup u)]
    simp only [booleanScalarAdd_coordinate, add_zero]
  neg_add_cancel x := by
    apply ext
    simp only [scalar_add, scalar_zero, scalar_neg]
    let u : Fin 1 → S := fun _ => x.scalar
    change plus (minus (u 0)) (u 0) = const 0
    rw [← coordinate_projection cSup hcSup u 0,
      booleanScalarConst_coordinate cSup hcSup (intrinsicJointBorel cSup hcSup u)]
    simp only [booleanScalarNeg_coordinate, booleanScalarAdd_coordinate, neg_add_cancel]
  add_comm x y := by
    apply ext
    simp only [scalar_add]
    let u : Fin 2 → S := ![x.scalar, y.scalar]
    change plus (u 0) (u 1) = plus (u 1) (u 0)
    rw [← coordinate_projection cSup hcSup u 0, ← coordinate_projection cSup hcSup u 1]
    simp only [booleanScalarAdd_coordinate, add_comm]

@[simp] theorem scalar_sub (x y : X) : (x - y).scalar = booleanScalarSub cSup hcSup x.scalar y.scalar := by
  simp only [sub_eq_add_neg, scalar_add, scalar_neg]
  let u : Fin 2 → S := ![x.scalar, y.scalar]
  change plus (u 0) (minus (u 1)) = booleanScalarSub cSup hcSup (u 0) (u 1)
  rw [← coordinate_projection cSup hcSup u 0, ← coordinate_projection cSup hcSup u 1]
  simp only [booleanScalarSub_coordinate, booleanScalarNeg_coordinate, booleanScalarAdd_coordinate, sub_eq_add_neg]

instance : Module ℝ X where
  mul_smul a b x := ext (booleanScalarSmul_mul cSup hcSup a b x.scalar).symm
  one_smul x := ext (booleanScalarSmul_one cSup hcSup x.scalar)
  smul_zero a := ext (by simp [booleanScalarSmul_const])
  smul_add a x y := ext (booleanScalarSmul_add cSup hcSup a x.scalar y.scalar)
  zero_smul x := ext (booleanScalarSmul_zero cSup hcSup x.scalar)
  add_smul a b x := by
    apply ext
    simp only [scalar_add, scalar_smul]
    let u : Fin 1 → S := fun _ => x.scalar
    change scale (a + b) (u 0) = plus (scale a (u 0)) (scale b (u 0))
    rw [← coordinate_projection cSup hcSup u 0]
    simp only [booleanScalarSmul_coordinate, booleanScalarAdd_coordinate, add_mul]

instance : IsOrderedAddMonoid X where
  add_le_add_left x y h z := by
    let u : Fin 3 → S := ![x.scalar, y.scalar, z.scalar]
    have hxy : u 0 ≤ u 1 := h
    change plus (u 0) (u 2) ≤ plus (u 1) (u 2)
    rw [← coordinate_projection cSup hcSup u 0, ← coordinate_projection cSup hcSup u 1] at hxy
    rw [← coordinate_projection cSup hcSup u 0, ← coordinate_projection cSup hcSup u 1,
      ← coordinate_projection cSup hcSup u 2, booleanScalarAdd_coordinate, booleanScalarAdd_coordinate]
    exact coordinate_le_of_le cSup hcSup u _ _ hxy _ _ (fun _ hle => add_le_add_left hle _)

instance : IsOrderedModule ℝ X where
  smul_le_smul_of_nonneg_left _ ht _ _ hfg := booleanScalarSmul_mono cSup hcSup ht hfg
  smul_le_smul_of_nonneg_right x hx a b hab := by
    let u : Fin 1 → S := fun _ => x.scalar
    have hx' : const 0 ≤ u 0 := hx
    change scale a (u 0) ≤ scale b (u 0)
    rw [← coordinate_projection cSup hcSup u 0,
      booleanScalarConst_coordinate cSup hcSup (intrinsicJointBorel cSup hcSup u)] at hx'
    rw [← coordinate_projection cSup hcSup u 0, booleanScalarSmul_coordinate, booleanScalarSmul_coordinate]
    exact coordinate_le_of_le cSup hcSup u _ _ hx' _ _ (fun _ hle => mul_le_mul_of_nonneg_right hab hle)

private def gaugeNorm (m : BooleanSigmaMeasureData C cSup) (p : BooleanNakanoExponent cSup hcSup) :
    AddGroupNorm (BooleanNakanoSpace m p) where
  toFun x := booleanNakanoLuxemburgGauge cSup hcSup m x.scalar p.scalar
  map_zero' := booleanNakanoLuxemburgGauge_zero cSup hcSup m p.scalar
  add_le' x y := booleanNakanoLuxemburgGauge_add_le cSup hcSup m p.scalar p.one_le_lower
    p.lower_le_upper p.full x.scalar y.scalar x.finite_modular y.finite_modular
  neg' x := by
    change booleanNakanoLuxemburgGauge cSup hcSup m (scale (-1) x.scalar) p.scalar = _
    rw [booleanNakanoLuxemburgGauge_smul cSup hcSup m p.scalar p.one_le_lower p.lower_le_upper p.full
      x.scalar x.finite_modular, abs_neg, abs_one, one_mul]
  eq_zero_of_map_eq_zero' x h := ext ((booleanNakanoLuxemburgGauge_eq_zero_iff cSup hcSup m p.scalar
    p.one_le_lower p.lower_le_upper p.full x.scalar x.finite_modular).mp h)

instance : NormedAddCommGroup X := (gaugeNorm m p).toNormedAddCommGroup

/-- The installed norm is the literal infimum of admissible positive scales. -/
theorem norm_eq_gauge (x : X) : ‖x‖ = booleanNakanoLuxemburgGauge cSup hcSup m x.scalar p.scalar := rfl

instance : NormedSpace ℝ X where
  norm_smul_le a x := by
    rw [norm_eq_gauge, scalar_smul, norm_eq_gauge, Real.norm_eq_abs,
      booleanNakanoLuxemburgGauge_smul cSup hcSup m p.scalar p.one_le_lower p.lower_le_upper p.full
        x.scalar x.finite_modular]

private def absVector (x : X) : X :=
  ⟨booleanScalarAbs cSup hcSup x.scalar,
    (booleanNakanoModular_abs cSup hcSup m x.scalar p.scalar).trans_lt x.finite_modular⟩

private def supVector (x y : X) : X := (2⁻¹ : ℝ) • (x + y + absVector (y - x))

private def infVector (x y : X) : X := (2⁻¹ : ℝ) • (x + y - absVector (y - x))

private theorem absVector_scalar (x : X) :
    (absVector x).scalar = booleanScalarAbs cSup hcSup x.scalar := rfl

private theorem supVector_cut (x y : X) (q : ℚ) :
    (supVector x y).scalar.cut q = x.scalar.cut q ⊔ y.scalar.cut q := by
  let u : Fin 2 → S := ![x.scalar, y.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  let a : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let b : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have ha : Measurable a := measurable_pi_apply 0
  have hb : Measurable b := measurable_pi_apply 1
  have hx : (coordinateScalar β hcSup a ha).toRational = x.scalar := coordinate_projection cSup hcSup u 0
  have hy : (coordinateScalar β hcSup b hb).toRational = y.scalar := coordinate_projection cSup hcSup u 1
  simp only [supVector, scalar_smul, scalar_add, absVector_scalar, scalar_sub, ← hx, ← hy,
    booleanScalarAdd_coordinate, booleanScalarSub_coordinate, booleanScalarAbs_coordinate, booleanScalarSmul_coordinate]
  let A := a ⁻¹' Ioi (q : ℝ)
  let B := b ⁻¹' Ioi (q : ℝ)
  have hA : MeasurableSet A := ha measurableSet_Ioi
  have hB : MeasurableSet B := hb measurableSet_Ioi
  have hset : (fun z => (2⁻¹ : ℝ) * (a z + b z + |b z - a z|)) ⁻¹' Ioi (q : ℝ) = A ∪ B := by
    ext z
    change ((q : ℝ) < (2⁻¹ : ℝ) * (a z + b z + |b z - a z|)) ↔ (q : ℝ) < a z ∨ (q : ℝ) < b z
    rw [← smul_eq_mul, ← sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact lt_sup_iff
  calc
    _ = β.value (A ∪ B) (hA.union hB) := by
      change β.value ((fun z => (2⁻¹ : ℝ) * (a z + b z + |b z - a z|)) ⁻¹' Ioi (q : ℝ))
        (hset.symm ▸ hA.union hB) = _
      congr 1
    _ = _ := β.map_union hcSup A B hA hB

private theorem infVector_cut (x y : X) (q : ℚ) :
    (infVector x y).scalar.cut q = x.scalar.cut q ⊓ y.scalar.cut q := by
  let u : Fin 2 → S := ![x.scalar, y.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  let a : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let b : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have ha : Measurable a := measurable_pi_apply 0
  have hb : Measurable b := measurable_pi_apply 1
  have hx : (coordinateScalar β hcSup a ha).toRational = x.scalar := coordinate_projection cSup hcSup u 0
  have hy : (coordinateScalar β hcSup b hb).toRational = y.scalar := coordinate_projection cSup hcSup u 1
  simp only [infVector, scalar_smul, scalar_add, absVector_scalar, scalar_sub, ← hx, ← hy,
    booleanScalarAdd_coordinate, booleanScalarSub_coordinate, booleanScalarAbs_coordinate, booleanScalarSmul_coordinate]
  let A := a ⁻¹' Ioi (q : ℝ)
  let B := b ⁻¹' Ioi (q : ℝ)
  have hA : MeasurableSet A := ha measurableSet_Ioi
  have hB : MeasurableSet B := hb measurableSet_Ioi
  have hset : (fun z => (2⁻¹ : ℝ) * (a z + b z - |b z - a z|)) ⁻¹' Ioi (q : ℝ) = A ∩ B := by
    ext z
    change ((q : ℝ) < (2⁻¹ : ℝ) * (a z + b z - |b z - a z|)) ↔ (q : ℝ) < a z ∧ (q : ℝ) < b z
    rw [← smul_eq_mul, ← inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact lt_inf_iff
  calc
    _ = β.value (A ∩ B) (hA.inter hB) := by
      change β.value ((fun z => (2⁻¹ : ℝ) * (a z + b z - |b z - a z|)) ⁻¹' Ioi (q : ℝ))
        (hset.symm ▸ hA.inter hB) = _
      congr 1
    _ = _ := β.map_inter hcSup A B hA hB

/-- The finite-modular lattice uses the inherited cut order. -/
instance : Lattice X where
  sup := supVector
  inf := infVector
  le_sup_left x y q := by
    change x.scalar.cut q ≤ (supVector x y).scalar.cut q
    rw [supVector_cut]
    exact le_sup_left
  le_sup_right x y q := by
    change y.scalar.cut q ≤ (supVector x y).scalar.cut q
    rw [supVector_cut]
    exact le_sup_right
  sup_le x y z hx hy q := by
    change (supVector x y).scalar.cut q ≤ z.scalar.cut q
    rw [supVector_cut]
    exact sup_le (hx q) (hy q)
  inf_le_left x y q := by
    change (infVector x y).scalar.cut q ≤ x.scalar.cut q
    rw [infVector_cut]
    exact inf_le_left
  inf_le_right x y q := by
    change (infVector x y).scalar.cut q ≤ y.scalar.cut q
    rw [infVector_cut]
    exact inf_le_right
  le_inf x y z hy hz q := by
    change x.scalar.cut q ≤ (infVector y z).scalar.cut q
    rw [infVector_cut]
    exact le_inf (hy q) (hz q)

@[simp] theorem scalar_sup_cut (x y : X) (q : ℚ) :
    (x ⊔ y).scalar.cut q = x.scalar.cut q ⊔ y.scalar.cut q := supVector_cut x y q

@[simp] theorem scalar_inf (x y : X) : (x ⊓ y).scalar = booleanScalarInf cSup hcSup x.scalar y.scalar :=
  IntrinsicRationalScalar.ext fun q => (infVector_cut x y q).trans (booleanScalarInf_cut cSup hcSup _ _ q).symm

@[simp] theorem scalar_abs (x : X) : |x|.scalar = booleanScalarAbs cSup hcSup x.scalar := by
  apply IntrinsicRationalScalar.ext
  intro q
  change (x ⊔ -x).scalar.cut q = _
  rw [scalar_sup_cut, scalar_neg, booleanScalarAbs_cut_eq_sup]

instance : HasSolidNorm X where
  solid {x y} h := by
    have hxy := (scalar_le_iff (x := |x|) (y := |y|)).mpr h
    rw [scalar_abs, scalar_abs] at hxy
    exact booleanNakanoLuxemburgGauge_mono_abs cSup hcSup m p.scalar p.one_le_lower p.lower_le_upper
      p.full x.scalar y.scalar y.finite_modular hxy

theorem norm_le_iff_modular_inv_smul_le_one (x : X) {a : ℝ} (ha : 0 < a) :
    ‖x‖ ≤ a ↔ Θ (a⁻¹ • x).scalar p.scalar ≤ 1 :=
  booleanNakanoLuxemburgGauge_le_iff cSup hcSup m p.scalar p.one_le_lower p.lower_le_upper
    p.full x.scalar x.finite_modular ha

theorem norm_le_one_iff_modular_le_one (x : X) : ‖x‖ ≤ 1 ↔ Θ x.scalar p.scalar ≤ 1 :=
  booleanNakanoLuxemburgGauge_unitBall cSup hcSup m p.scalar p.one_le_lower p.lower_le_upper
    p.full x.scalar x.finite_modular

end BooleanNakanoSpace

end
end NakanoLattices
