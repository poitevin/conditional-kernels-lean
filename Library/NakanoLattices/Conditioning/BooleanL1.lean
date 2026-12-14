import NakanoLattices.MeasureAlgebras.BooleanNakanoCompleteness

/-! The original Boolean L¹ Banach space as the exponent-one Luxemburg lattice. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB

private theorem booleanL1Exponent_full :
    (booleanScalarEvaluation joinSeq joinLUB (constS 1 : Scalar)).value
      (Icc 1 1) measurableSet_Icc = ⊤ := by
  let β := intrinsicJointBorel joinSeq joinLUB (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Scalar)
  rw [booleanScalarConst_coordinate joinSeq joinLUB β,
    booleanScalarEvaluation, intrinsicJointBorel_of_coordinate joinSeq joinLUB β
      (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ => measurable_const)]
  let A : Set (Fin 0 → ℝ) := (fun _ => (1 : ℝ)) ⁻¹' Icc 1 1
  have hA : MeasurableSet A :=
    (measurable_const : Measurable (fun _ : Fin 0 → ℝ => (1 : ℝ))) measurableSet_Icc
  have he : A = univ := eq_univ_of_forall fun _ => ⟨le_rfl, le_rfl⟩
  change β.value A hA = ⊤
  exact (show β.value A hA = β.value univ MeasurableSet.univ from by congr 1).trans β.map_univ

/-- The constant exponent one on the original Boolean algebra. -/
def booleanL1Exponent : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) joinLUB where
  scalar := constS 1
  lower := 1
  upper := 1
  one_le_lower := le_rfl
  lower_le_upper := le_rfl
  full := booleanL1Exponent_full

/-- Integrable scalars with the original Boolean events and their L¹ norm. -/
abbrev BooleanL1 (μ : BooleanSigmaMeasureData C joinSeq) :=
  BooleanNakanoSpace μ booleanL1Exponent

/-- At exponent one the modular is the integral of the absolute scalar. -/
theorem booleanL1_modular_eq (m : BooleanSigmaMeasureData C joinSeq) (f : Scalar) :
    booleanNakanoModular joinSeq joinLUB m f (booleanL1Exponent (C := C)).scalar =
      booleanPositiveIntegral joinSeq joinLUB m (booleanScalarAbs joinSeq joinLUB f) := by
  let β := booleanScalarEvaluation joinSeq joinLUB f
  have hf : (coordinateScalar β joinLUB id measurable_id).toRational = f :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f)
  rw [show (booleanL1Exponent (C := C)).scalar = constS 1 from rfl, ← hf, booleanScalarConst_coordinate joinSeq joinLUB β,
    booleanNakanoModular_coordinate, booleanScalarAbs_coordinate, booleanPositiveIntegral_coordinate]
  simp only [max_self, Real.rpow_one, id_eq]

/-- The Luxemburg norm at exponent one is the real absolute integral. -/
theorem booleanL1_norm_eq (m : BooleanSigmaMeasureData C joinSeq) (f : BooleanL1 m) :
    ‖f‖ = (booleanPositiveIntegral joinSeq joinLUB m (booleanScalarAbs joinSeq joinLUB f.scalar)).toReal := by
  let p : BooleanNakanoExponent joinSeq joinLUB := booleanL1Exponent
  have h := booleanNakanoLuxemburgGauge_modular_bounds joinSeq joinLUB m
    p.scalar p.one_le_lower p.lower_le_upper p.full f.scalar f.finite_modular
  change ENNReal.ofReal (min (‖f‖ ^ (1 : ℝ)) (‖f‖ ^ (1 : ℝ))) ≤
      booleanNakanoModular joinSeq joinLUB m f.scalar p.scalar ∧
    booleanNakanoModular joinSeq joinLUB m f.scalar p.scalar ≤
      ENNReal.ofReal (max (‖f‖ ^ (1 : ℝ)) (‖f‖ ^ (1 : ℝ))) at h
  simp only [Real.rpow_one, min_self, max_self] at h
  have he := congrArg ENNReal.toReal (le_antisymm h.2 h.1)
  rw [ENNReal.toReal_ofReal (norm_nonneg f), booleanL1_modular_eq] at he
  exact he.symm

end
end NakanoLattices
