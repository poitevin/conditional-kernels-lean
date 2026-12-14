import NakanoLattices.MeasureAlgebras.BooleanScalarCompatibility
import NakanoLattices.MeasureAlgebras.Intrinsic
import NakanoLattices.MeasureAlgebras.BooleanNakanoModular
import ConditionalKernelsNondividing.IntrinsicScalarAlgebraStructure
import ConditionalKernelsNondividing.ModularScalingBackground

/-! Scaling, convexity, and the solid finite-modular domain on the original cut scalars. -/

namespace NakanoLattices.BooleanNakanoData

open ConditionalKernelsNondividing MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {K : CompactNakanoRange} (B : BooleanNakanoData K)

local notation "Θ[" f "]" => B.modular f B.exponent
local notation "R" => B.scalarIso
local notation "P" => B.representedExponent
local notation "μ" => B.stoneMeasure
local notation "scalarRing" => intrinsicScalarCommRing μ B.eventIso B.eventIso_bot B.eventIso_top
local notation "scalarAlgebra" =>
  intrinsicScalarRealAlgebra μ B.eventIso B.eventIso_bot B.eventIso_top
local notation "scalarLattice" => intrinsicScalarLattice μ B.eventIso B.eventIso_bot B.eventIso_top

private abbrev scalarAlgEquiv :
    letI := scalarRing
    letI := scalarAlgebra
    B.Scalar ≃ₐ[ℝ] (BooleanStonePoint B.Events →ₘ[μ] ℝ) :=
  (R).toEquiv.algEquiv ℝ

local notation "A" => scalarAlgEquiv B

/-- The direct cut modular agrees with the modular of the existing vector interface. -/
theorem booleanNakanoModular_eq (f p : B.Scalar) :
    booleanNakanoModular B.countableSup B.isLUB_countableSup B.measure f p = B.modular f p := by
  rw [booleanNakanoModular, booleanPositiveIntegral_eq_stone,
    intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure]
  rfl

theorem val_zero_eq_boolean :
    (0 : B.Space).1 = booleanScalarConst B.countableSup B.isLUB_countableSup 0 := by
  have h := intrinsicNakano_zero_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep
  rw [h, booleanScalarConst,
    intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure]
  rfl

/-- Vector addition computes the direct Boolean sum of the two scalars. -/
theorem val_add_eq_boolean (f g : B.Space) :
    (f + g).1 = booleanScalarAdd B.countableSup B.isLUB_countableSup f.1 g.1 := by
  have h := intrinsicNakano_add_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep f g
  rw [h, booleanScalarAdd, intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure]
  rfl

theorem val_smul_eq_boolean (t : ℝ) (f : B.Space) :
    (t • f).1 = booleanScalarSmul B.countableSup B.isLUB_countableSup t f.1 := by
  have h := intrinsicNakano_smul_eq B.stoneMeasure B.eventIso B.eventIso_bot B.eventIso_top
    B.measure.mass B.mass_eq B.exponent B.representedExponent B.exponent_rep t f
  have htuple : (fun _ : Fin 1 => f.1) = ![f.1] := by
    funext i
    fin_cases i
    rfl
  rw [h, booleanScalarSmul, htuple,
    intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure]
  rfl

/-- The specified exponent range has full value in the direct Borel evaluation. -/
theorem exponent_value_top :
    (booleanScalarEvaluation B.countableSup B.isLUB_countableSup B.exponent).value
      K.values K.compact.isClosed.measurableSet = ⊤ := by
  rw [B.booleanScalarEvaluation_eq_stone]
  exact B.exponent_mem

/-- The exact min/max bounds at the minimum and maximum of the compact exponent range.
The inequalities hold in the extended nonnegative reals for every original cut scalar. -/
theorem modular_scaling (f : B.Scalar) {t : ℝ} (ht : 0 < t) :
    letI := scalarRing
    letI := scalarAlgebra
    ENNReal.ofReal (min (t ^ K.lower) (t ^ K.upper)) * Θ[f] ≤ Θ[t • f] ∧
      Θ[t • f] ≤ ENNReal.ofReal (max (t ^ K.lower) (t ^ K.upper)) * Θ[f] := by
  letI := scalarRing
  letI := scalarAlgebra
  let I : WeightedDefect.ExponentInterval := ⟨K.lower, K.upper, (P).one_le_lower, (P).lower_le_upper⟩
  have hp : ∀ᵐ x ∂μ, P x ∈ Icc I.lower I.upper :=
    ae_of_all μ fun x => ⟨(P).lower_le x, (P).le_upper x⟩
  simp only [B.modular_rep, show R (t • f) = t • R f from map_smul (A) t f,
    ENNReal.ofReal_min, ENNReal.ofReal_max, ← ENNReal.ofReal_rpow_of_pos ht]
  by_cases h : 1 ≤ t
  · have hpow : ENNReal.ofReal t ^ K.lower ≤ ENNReal.ofReal t ^ K.upper :=
      ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.mpr h) I.lower_le_upper
    simpa only [min_eq_left hpow, max_eq_right hpow] using modular_interval_scaling_ge I hp (R f) h
  · have hle : t ≤ 1 := le_of_not_ge h
    have hpow : ENNReal.ofReal t ^ K.upper ≤ ENNReal.ofReal t ^ K.lower :=
      ENNReal.rpow_le_rpow_of_exponent_ge
      (ENNReal.ofReal_le_one.mpr hle) I.lower_le_upper
    simpa only [min_eq_right hpow, max_eq_left hpow] using
      modular_interval_scaling_le I hp (R f) ht hle

/-- Convexity of the extended-valued modular, including infinite values at either endpoint. -/
theorem modular_convex (f g : B.Scalar) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    letI := scalarRing
    letI := scalarAlgebra
    Θ[a • f + b • g] ≤ ENNReal.ofReal a * Θ[f] + ENNReal.ofReal b * Θ[g] := by
  letI := scalarRing
  letI := scalarAlgebra
  rw [intrinsicScalar_ring_add μ B.eventIso B.eventIso_bot B.eventIso_top,
    intrinsicScalar_algebra_smul μ B.eventIso B.eventIso_bot B.eventIso_top,
    intrinsicScalar_algebra_smul μ B.eventIso B.eventIso_bot B.eventIso_top,
    ← B.booleanNakanoModular_eq, ← B.booleanNakanoModular_eq, ← B.booleanNakanoModular_eq]
  have h := booleanNakanoModular_convex B.countableSup B.isLUB_countableSup B.measure
    f g B.exponent ha hb hab
  unfold booleanScalarAdd booleanScalarSmul at h
  rw [intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure,
    intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure,
    intrinsicJointBorelApply_eq_stone B.countableSup B.isLUB_countableSup B.measure] at h
  exact h

/-- The distribution modular vanishes exactly at the original zero scalar. -/
theorem modular_eq_zero_iff (f : B.Scalar) :
    letI := scalarRing
    Θ[f] = 0 ↔ f = 0 := by
  letI := scalarRing
  have h0 : R (0 : B.Scalar) = 0 := (R).toEquiv.ringEquiv.map_zero
  rw [B.modular_rep, (P).modular_eq_zero_iff, ← h0, (R).injective.eq_iff]

theorem modular_neg (f : B.Scalar) :
    letI := scalarRing
    Θ[-f] = Θ[f] := by
  letI := scalarRing
  rw [B.modular_rep, B.modular_rep,
    show R (-f) = -R f from (R).toEquiv.ringEquiv.map_neg f, (P).modular_neg]

private theorem scalarIso_abs (f : B.Scalar) :
    letI := scalarRing
    letI := scalarLattice
    R |f| = |R f| := by
  letI := scalarRing
  letI := scalarLattice
  change R (f ⊔ -f) = R f ⊔ -(R f)
  rw [(R).map_sup]
  exact congrArg (fun u => R f ⊔ u) ((R).toEquiv.ringEquiv.map_neg f)

/-- The modular is monotone under comparison of absolute values in the original lattice. -/
theorem modular_mono_abs {f g : B.Scalar} :
    letI := scalarRing
    letI := scalarLattice
    |g| ≤ |f| → Θ[g] ≤ Θ[f] := by
  letI := scalarRing
  letI := scalarLattice
  intro h
  have hrep := (R).monotone h
  rw [B.scalarIso_abs, B.scalarIso_abs] at hrep
  rw [B.modular_rep, B.modular_rep]
  exact (P).modular_mono_abs μ hrep

/-- The real vector subspace of original cut scalars with finite distribution modular. -/
def finiteModularSubmodule :
    letI := scalarRing
    letI := scalarAlgebra
    Submodule ℝ B.Scalar := by
  letI := scalarRing
  letI := scalarAlgebra
  exact ((P).finiteModularSubmodule μ).comap (A).toLinearMap

@[simp] theorem mem_finiteModularSubmodule (f : B.Scalar) :
    letI := scalarRing
    letI := scalarAlgebra
    f ∈ B.finiteModularSubmodule ↔ Θ[f] < ∞ := by
  letI := scalarRing
  letI := scalarAlgebra
  change (P).modular μ (R f) < ∞ ↔ Θ[f] < ∞
  rw [B.modular_rep]

/-- Solidity of the finite-modular subspace in the original cut order. -/
theorem finiteModularSubmodule_solid {f g : B.Scalar} :
    letI := scalarRing
    letI := scalarAlgebra
    letI := scalarLattice
    f ∈ B.finiteModularSubmodule → |g| ≤ |f| → g ∈ B.finiteModularSubmodule := by
  letI := scalarRing
  letI := scalarAlgebra
  letI := scalarLattice
  intro hf hgf
  rw [B.mem_finiteModularSubmodule] at hf ⊢
  exact (B.modular_mono_abs hgf).trans_lt hf

/-- A positive rescaling preserves and reflects finiteness of the original modular. -/
theorem modular_smul_lt_top_iff (f : B.Scalar) {t : ℝ} (ht : 0 < t) :
    letI := scalarRing
    letI := scalarAlgebra
    Θ[t • f] < ∞ ↔ Θ[f] < ∞ := by
  letI := scalarRing
  letI := scalarAlgebra
  rw [← B.mem_finiteModularSubmodule, ← B.mem_finiteModularSubmodule]
  constructor
  · intro h
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using
      B.finiteModularSubmodule.smul_mem t⁻¹ h
  · exact B.finiteModularSubmodule.smul_mem t

end
end NakanoLattices.BooleanNakanoData
