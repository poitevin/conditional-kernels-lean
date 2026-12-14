import NakanoLattices.MeasureAlgebras.BooleanScalarOrder

/-! Products and quotients of cut scalars by joint Boolean evaluation. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ u, IsLUB (range u) (cSup u))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

/-- Pointwise multiplication by joint Borel evaluation of cut scalars. -/
def booleanScalarMul (f g : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, g] (fun z => z 0 * z 1)
    ((measurable_pi_apply 0).mul (measurable_pi_apply 1))

/-- Pointwise division by joint Borel evaluation, with value zero at a zero denominator. -/
def booleanScalarDiv (f g : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, g] (fun z => z 0 / z 1)
    ((measurable_pi_apply 0).div (measurable_pi_apply 1))

section Coordinates

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "F" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)

theorem booleanScalarMul_coordinate (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g) :
    booleanScalarMul cSup hcSup (F f hf) (F g hg) = F (fun z => f z * g z) (hf.mul hg) := by
  let u : Fin 2 → Z → ℝ := ![f, g]
  have hu (i : Fin 2) : Measurable (u i) := by fin_cases i <;> assumption
  have htuple : (fun i => F (u i) (hu i)) = ![F f hf, F g hg] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanScalarMul, ← htuple, intrinsicJointBorelApply_of_coordinate]
  rfl

theorem booleanScalarDiv_coordinate (f g : Z → ℝ) (hf : Measurable f) (hg : Measurable g) :
    booleanScalarDiv cSup hcSup (F f hf) (F g hg) = F (fun z => f z / g z) (hf.div hg) := by
  let u : Fin 2 → Z → ℝ := ![f, g]
  have hu (i : Fin 2) : Measurable (u i) := by fin_cases i <;> assumption
  have htuple : (fun i => F (u i) (hu i)) = ![F f hf, F g hg] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanScalarDiv, ← htuple, intrinsicJointBorelApply_of_coordinate]
  rfl

end Coordinates

end
end NakanoLattices
