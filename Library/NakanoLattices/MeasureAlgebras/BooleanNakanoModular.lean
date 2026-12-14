import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral
import NakanoFoundations.VariablePower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The Nakano modular and its convexity on the original Boolean cuts. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- The variable-power modular computed by integration over the original Boolean cuts. -/
def booleanNakanoModular (f p : S) : ℝ≥0∞ :=
  booleanPositiveIntegral cSup hcSup m (intrinsicJointBorelApply cSup hcSup ![f, p]
    intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate.measurable)

section ModularConvexity

variable {Z : Type*} [MeasurableSpace Z]

/-- In joint Borel coordinates the original modular integrates the power gate
against the distribution of the coordinates. -/
theorem booleanNakanoModular_coordinate (β : SigmaBooleanEvaluation Z C cSup)
    (f p : Z → ℝ) (hf : Measurable f) (hp : Measurable p) :
    booleanNakanoModular cSup hcSup m (coordinateScalar β hcSup f hf).toRational
      (coordinateScalar β hcSup p hp).toRational =
        ∫⁻ z, ENNReal.ofReal (|f z| ^ max 1 (p z)) ∂coordinateDistribution β hcSup m := by
  let u : Fin 2 → Z → ℝ := ![f, p]
  have hu (i : Fin 2) : Measurable (u i) := by fin_cases i <;> assumption
  have htuple : (fun i => (coordinateScalar β hcSup (u i) (hu i)).toRational) =
      ![(coordinateScalar β hcSup f hf).toRational, (coordinateScalar β hcSup p hp).toRational] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanNakanoModular, ← htuple, intrinsicJointBorelApply_of_coordinate,
    booleanPositiveIntegral_coordinate]
  rfl

private theorem measurable_cutPower (f p : Z → ℝ) (hf : Measurable f) (hp : Measurable p) :
    Measurable (fun z => ENNReal.ofReal (|f z| ^ max 1 (p z))) := by
  have h : Measurable (fun z => (![f z, p z] : Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr fun i => by fin_cases i <;> assumption
  exact continuous_intrinsicVariablePowerGate.measurable.ennreal_ofReal.comp h

/-- The original extended-valued modular is convex. The inequality applies
also to scalars of infinite modular. -/
theorem booleanNakanoModular_convex (f g p : S) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    booleanNakanoModular cSup hcSup m
        (booleanScalarAdd cSup hcSup (booleanScalarSmul cSup hcSup a f)
          (booleanScalarSmul cSup hcSup b g)) p ≤
      ENNReal.ofReal a * booleanNakanoModular cSup hcSup m f p +
        ENNReal.ofReal b * booleanNakanoModular cSup hcSup m g p := by
  let u : Fin 3 → S := ![f, g, p]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let q : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hq : Measurable q := measurable_pi_apply 2
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 2)
  have hpx := measurable_cutPower x q hx hq
  have hpy := measurable_cutPower y q hy hq
  rw [← hfx, ← hgy, ← hpq,
    booleanScalarSmul_coordinate cSup hcSup β a x hx,
    booleanScalarSmul_coordinate cSup hcSup β b y hy,
    booleanScalarAdd_coordinate cSup hcSup β,
    booleanNakanoModular_coordinate cSup hcSup m β, booleanNakanoModular_coordinate cSup hcSup m β,
    booleanNakanoModular_coordinate cSup hcSup m β,
    ← lintegral_const_mul _ hpx, ← lintegral_const_mul _ hpy,
    ← lintegral_add_left (measurable_const.mul hpx)]
  apply lintegral_mono
  intro z
  let r := max 1 (q z)
  have hr : 1 ≤ r := le_max_left _ _
  have htriangle : |a * x z + b * y z| ≤ a * |x z| + b * |y z| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x z) (b * y z)
  have hpower : |a * x z + b * y z| ^ r ≤ a * |x z| ^ r + b * |y z| ^ r :=
    (Real.rpow_le_rpow (abs_nonneg _) htriangle (zero_le_one.trans hr)).trans
      ((convexOn_rpow hr).2 (by simp) (by simp) ha hb hab)
  apply (ENNReal.ofReal_le_ofReal hpower).trans_eq
  rw [ENNReal.ofReal_add (mul_nonneg ha (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg hb (Real.rpow_nonneg (abs_nonneg _) _)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

end ModularConvexity

/-- The zero scalar has zero modular on the original cuts. -/
@[simp] theorem booleanNakanoModular_zero (p : S) :
    booleanNakanoModular cSup hcSup m (booleanScalarConst cSup hcSup 0) p = 0 := by
  let β := booleanScalarEvaluation cSup hcSup p
  have hp : (coordinateScalar β hcSup id measurable_id).toRational = p :=
    IntrinsicRationalScalar.ext fun q => booleanScalarEvaluation_cut cSup hcSup p q
  rw [← hp, booleanScalarConst_coordinate cSup hcSup β,
    booleanNakanoModular_coordinate cSup hcSup m β]
  have hpow (q : ℝ) : (0 : ℝ) ^ max 1 q = 0 :=
    Real.zero_rpow (zero_lt_one.trans_le (le_max_left 1 q)).ne'
  simp [hpow]

/-- Changing the sign of a real scale leaves the scaled modular unchanged. -/
theorem booleanNakanoModular_smul_abs (t : ℝ) (f p : S) :
    booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup t f) p =
      booleanNakanoModular cSup hcSup m (booleanScalarSmul cSup hcSup |t| f) p := by
  let u : Fin 2 → S := ![f, p]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let q : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hq : Measurable q := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  rw [← hfx, ← hpq, booleanScalarSmul_coordinate, booleanScalarSmul_coordinate,
    booleanNakanoModular_coordinate, booleanNakanoModular_coordinate]
  simp only [abs_mul, abs_abs]

/-- Comparison of absolute values on the original algebra implies comparison of modulars. -/
theorem booleanNakanoModular_mono_abs (f g p : S)
    (hle : booleanScalarAbs cSup hcSup f ≤ booleanScalarAbs cSup hcSup g) :
    booleanNakanoModular cSup hcSup m f p ≤ booleanNakanoModular cSup hcSup m g p := by
  let u : Fin 3 → S := ![f, g, p]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let y : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let q : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hx : Measurable x := measurable_pi_apply 0
  have hy : Measurable y := measurable_pi_apply 1
  have hq : Measurable q := measurable_pi_apply 2
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hgy : (coordinateScalar β hcSup y hy).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 2)
  rw [← hfx, ← hgy, booleanScalarAbs_coordinate, booleanScalarAbs_coordinate] at hle
  have hbad := (coordinateScalar_le_iff cSup hcSup β (fun z => |x z|) (fun z => |y z|) hx.abs hy.abs).mp hle
  have ha : ∀ᵐ z ∂coordinateDistribution β hcSup m, |x z| ≤ |y z| := by
    rw [ae_iff]
    simp only [not_le]
    rw [coordinateDistribution_apply _ hcSup m (measurableSet_lt hy.abs hx.abs), hbad]
    exact (m.mass_eq_zero_iff ⊥).mpr rfl
  rw [← hfx, ← hgy, ← hpq, booleanNakanoModular_coordinate, booleanNakanoModular_coordinate]
  exact lintegral_mono_ae (ha.mono fun z hz => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) hz (by positivity)))

end
end NakanoLattices
