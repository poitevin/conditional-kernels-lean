import NakanoLattices.MeasureAlgebras.BooleanNakanoModular
import Mathlib.Analysis.MeanInequalitiesPow

/-! Positive parts and superadditivity of the modular on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

private theorem coordinateScalar_nonneg_ae {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C cSup) (f : Z → ℝ) (hf : Measurable f)
    (h : booleanScalarConst cSup hcSup 0 ≤ (coordinateScalar β hcSup f hf).toRational) :
    ∀ᵐ z ∂coordinateDistribution β hcSup m, 0 ≤ f z := by
  rw [booleanScalarConst_coordinate cSup hcSup β] at h
  have hzero := (coordinateScalar_le_iff cSup hcSup β (fun _ => 0) f measurable_const hf).mp h
  rw [ae_iff]
  have he : {z | ¬ (0 : ℝ) ≤ f z} = {z | f z < 0} := by ext z; exact not_le
  rw [he, coordinateDistribution_apply β hcSup m (measurableSet_lt hf measurable_const), hzero]
  exact (m.mass_eq_zero_iff ⊥).mpr rfl

/-- On nonnegative scalars, the modular of a sum dominates the sum of
the modulars. This uses the pointwise power inequality at exponents at least one. -/
theorem booleanNakanoModular_add_ge (f g p : S)
    (hf : booleanScalarConst cSup hcSup 0 ≤ f) (hg : booleanScalarConst cSup hcSup 0 ≤ g) :
    booleanNakanoModular cSup hcSup m f p + booleanNakanoModular cSup hcSup m g p ≤
      booleanNakanoModular cSup hcSup m (booleanScalarAdd cSup hcSup f g) p := by
  let a : Fin 3 → S := ![f, g, p]
  let β := intrinsicJointBorel cSup hcSup a
  let X : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let Y : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let P : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hX : Measurable X := measurable_pi_apply 0
  have hY : Measurable Y := measurable_pi_apply 1
  have hP : Measurable P := measurable_pi_apply 2
  have hx : (coordinateScalar β hcSup X hX).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup a 0)
  have hy : (coordinateScalar β hcSup Y hY).toRational = g :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup a 1)
  have hp : (coordinateScalar β hcSup P hP).toRational = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup a 2)
  have hxpos := coordinateScalar_nonneg_ae cSup hcSup m β X hX (by rwa [hx])
  have hypos := coordinateScalar_nonneg_ae cSup hcSup m β Y hY (by rwa [hy])
  have hXP : Measurable (fun z => (![X z, P z] : Fin 2 → ℝ)) :=
    measurable_pi_iff.mpr fun i => by fin_cases i <;> assumption
  have hpow : Measurable (fun z => ENNReal.ofReal (|X z| ^ max 1 (P z))) :=
    (continuous_intrinsicVariablePowerGate.measurable.comp hXP).ennreal_ofReal
  rw [← hx, ← hy, ← hp, booleanScalarAdd_coordinate,
    booleanNakanoModular_coordinate cSup hcSup m β, booleanNakanoModular_coordinate cSup hcSup m β,
    booleanNakanoModular_coordinate cSup hcSup m β, ← lintegral_add_left hpow]
  apply lintegral_mono_ae
  filter_upwards [hxpos, hypos] with z hzx hzy
  let r := max 1 (P z)
  have hr : 1 ≤ r := le_max_left _ _
  change ENNReal.ofReal (|X z| ^ r) + ENNReal.ofReal (|Y z| ^ r) ≤ ENNReal.ofReal (|X z + Y z| ^ r)
  rw [abs_of_nonneg hzx, abs_of_nonneg hzy, abs_of_nonneg (add_nonneg hzx hzy),
    ← ENNReal.ofReal_add (Real.rpow_nonneg hzx _) (Real.rpow_nonneg hzy _)]
  exact ENNReal.ofReal_le_ofReal (Real.add_rpow_le_rpow_add hzx hzy hr)

/-- The positive and negative parts reconstruct the scalar by subtraction, and
each part has modular bounded by the original modular. -/
theorem exists_booleanNakano_nonnegativeParts (f p : S) :
    ∃ g h : S, booleanScalarConst cSup hcSup 0 ≤ g ∧ booleanScalarConst cSup hcSup 0 ≤ h ∧
      booleanScalarSub cSup hcSup g h = f ∧
      booleanNakanoModular cSup hcSup m g p ≤ booleanNakanoModular cSup hcSup m f p ∧
      booleanNakanoModular cSup hcSup m h p ≤ booleanNakanoModular cSup hcSup m f p := by
  let a : Fin 2 → S := ![f, p]
  let β := intrinsicJointBorel cSup hcSup a
  let X : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let P : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hX : Measurable X := measurable_pi_apply 0
  have hP : Measurable P := measurable_pi_apply 1
  let G (z : Fin 2 → ℝ) := max 0 (X z)
  let H (z : Fin 2 → ℝ) := max 0 (-X z)
  have hG : Measurable G := measurable_const.max hX
  have hH : Measurable H := measurable_const.max hX.neg
  let Q (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) := (coordinateScalar β hcSup F hF).toRational
  have hx : Q X hX = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup a 0)
  have hp : Q P hP = p :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup a 1)
  have hnonneg (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (h₀ : ∀ z, 0 ≤ F z) :
      booleanScalarConst cSup hcSup 0 ≤ Q F hF := by
    rw [booleanScalarConst_coordinate cSup hcSup β]
    exact coordinateScalar_le_of_le cSup hcSup β _ _ measurable_const hF h₀
  have hbound (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (h₀ : ∀ z, 0 ≤ F z)
      (h₁ : ∀ z, F z ≤ |X z|) :
      booleanNakanoModular cSup hcSup m (Q F hF) p ≤ booleanNakanoModular cSup hcSup m f p := by
    rw [← hp, ← hx, booleanNakanoModular_coordinate cSup hcSup m β,
      booleanNakanoModular_coordinate cSup hcSup m β]
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (|F z| ^ max 1 (P z)) ≤ ENNReal.ofReal (|X z| ^ max 1 (P z))
    rw [abs_of_nonneg (h₀ z)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (h₀ z) (h₁ z)
      (zero_le_one.trans (le_max_left 1 (P z))))
  refine ⟨Q G hG, Q H hH, hnonneg G hG (fun _ => le_max_left _ _),
    hnonneg H hH (fun _ => le_max_left _ _), ?_,
    hbound G hG (fun _ => le_max_left _ _) (fun z => max_le (abs_nonneg _) (le_abs_self (X z))),
    hbound H hH (fun _ => le_max_left _ _) (fun z => max_le (abs_nonneg _) (neg_le_abs (X z)))⟩
  rw [← hx, booleanScalarSub_coordinate]
  apply IntrinsicRationalScalar.ext
  intro q
  change β.value ((fun z => G z - H z) ⁻¹' Ioi (q : ℝ)) ((hG.sub hH) measurableSet_Ioi) =
    β.value (X ⁻¹' Ioi (q : ℝ)) (hX measurableSet_Ioi)
  congr 1
  ext z
  have he : G z - H z = X z := by
    by_cases hz : 0 ≤ X z
    · simp [G, H, max_eq_right hz, max_eq_left (neg_nonpos.mpr hz)]
    · have hle := le_of_not_ge hz
      simp [G, H, max_eq_left hle, max_eq_right (neg_nonneg.mpr hle)]
  simp only [mem_preimage, mem_Ioi, he]

end
end NakanoLattices
