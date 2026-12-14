import NakanoLattices.MeasureAlgebras.BooleanScalarIntegral
import NakanoLattices.MeasureAlgebras.ScalarCuts
import ConditionalKernelsNondividing.IntrinsicSignedIntegral

/-! Agreement between the direct cut calculus and the earlier represented API. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ a, IsLUB (range a) (cSup a))
  (m : BooleanSigmaMeasureData C cSup)

local notation "ν" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "e₀" => booleanStoneEventOrderIso_bot cSup hcSup m
local notation "e₁" => booleanStoneEventOrderIso_top cSup hcSup m
local notation "R" => intrinsicScalarRepresentation ν e e₀ e₁
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "I" => booleanStoneScalarPositiveIntegral cSup hcSup m
local notation "J" => booleanStoneScalarIntegral cSup hcSup m

/-- The direct and represented Borel applications have the same original rational cuts. -/
theorem intrinsicJointBorelApply_eq_stone {n : ℕ} (f : Fin n → S)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicJointBorelApply cSup hcSup f H hH =
      intrinsicBorelApply ν e e₀ e₁ f H hH := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicJointBorelApply_cut, intrinsicBorelApply_cut ν e e₀ e₁ cSup hcSup]
  apply (e).injective
  rw [intrinsicJointBorel_rep cSup hcSup ν e e₀ e₁]
  exact ((e).apply_symm_apply _).symm

private theorem direct_neg_eq (f : S) :
    booleanScalarNeg cSup hcSup f = intrinsicScalarNeg ν e e₀ e₁ f := by
  have hf : (fun _ : Fin 1 => f) = ![f] := by
    funext i
    fin_cases i
    rfl
  rw [booleanScalarNeg, hf, intrinsicJointBorelApply_eq_stone cSup hcSup m]
  rfl

theorem booleanScalarAbs_eq_stone (f : S) :
    booleanScalarAbs cSup hcSup f = intrinsicScalarAbs ν e e₀ e₁ f := by
  have hf : (fun _ : Fin 1 => f) = ![f] := by
    funext i
    fin_cases i
    rfl
  rw [booleanScalarAbs, hf, intrinsicJointBorelApply_eq_stone cSup hcSup m]
  rfl

/-- Both positive integrations use the same real cuts and event masses. -/
theorem booleanPositiveIntegral_eq_stone (f : S) :
    booleanPositiveIntegral cSup hcSup m f = I f := by
  apply congrArg (intrinsicPositiveIntegral m.mass)
  apply IntrinsicRealScalar.ext_rat
  intro q
  rw [booleanScalarReal_rat]
  exact (intrinsicRealCut_rat ν e e₀ e₁ f q).symm

/-- The signed integral agrees with the earlier distribution-integral interface. -/
theorem booleanSignedIntegral_eq_stone (f : S) :
    booleanSignedIntegral cSup hcSup m f = J f := by
  unfold booleanSignedIntegral booleanStoneScalarIntegral intrinsicScalarIntegral
  rw [direct_neg_eq cSup hcSup m, booleanPositiveIntegral_eq_stone cSup hcSup m,
    booleanPositiveIntegral_eq_stone cSup hcSup m]

end
end NakanoLattices
