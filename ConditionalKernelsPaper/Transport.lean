import NakanoLattices.MeasureAlgebras.BooleanScalarTransport
import NakanoLattices.MeasureAlgebras.BooleanScalarProducts

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
  (cSup : (ℕ → C) → C) (dSup : (ℕ → D) → D)
  (hcSup : ∀ u, IsLUB (range u) (cSup u)) (hdSup : ∀ u, IsLUB (range u) (dSup u))
  (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "J" => intrinsicScalarMap j hj

/-- Lemma A.2. The scalar transport preserves the constants, linear and
lattice operations and products. Negation and infimum give supremum. -/
theorem paper_algebra_map (f g : S) (r : ℝ) :
    J (booleanScalarConst cSup hcSup r) = booleanScalarConst dSup hdSup r ∧
    J (booleanScalarSmul cSup hcSup r f) = booleanScalarSmul dSup hdSup r (J f) ∧
    J (booleanScalarAdd cSup hcSup f g) = booleanScalarAdd dSup hdSup (J f) (J g) ∧
    J (booleanScalarInf cSup hcSup f g) = booleanScalarInf dSup hdSup (J f) (J g) ∧
    J (booleanScalarMul cSup hcSup f g) = booleanScalarMul dSup hdSup (J f) (J g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply IntrinsicRationalScalar.ext
    intro q
    rw [intrinsicScalarMap_cut, booleanScalarConst_cut, booleanScalarConst_cut]
    split <;> simp
  · exact intrinsicScalarMap_jointBorelApply cSup dSup hcSup hdSup j hj
      (fun _ : Fin 1 => f) (fun z => r * z 0) (measurable_const.mul (measurable_pi_apply _))
  · exact intrinsicScalarMap_jointBorelApply_pair cSup dSup hcSup hdSup j hj f g _ _
  · exact intrinsicScalarMap_jointBorelApply_pair cSup dSup hcSup hdSup j hj f g _ _
  · exact intrinsicScalarMap_jointBorelApply_pair cSup dSup hcSup hdSup j hj f g _ _

/-- A single measurable extension works on the original and transported
tuple. This also applies to coordinates with values in a closed interval. -/
theorem paper_subspace_transport {ι : Type*} [Countable ι] (f : ι → S)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) (u : E → ℝ) (hu : Measurable u) :
    ∃ H : (ι → ℝ) → ℝ, ∃ hH : Measurable H, (∀ z : E, H z = u z) ∧
      J (intrinsicJointBorelApply cSup hcSup f H hH) =
        intrinsicJointBorelApply dSup hdSup (fun i => J (f i)) H hH := by
  let H := Function.extend (Subtype.val : E → ι → ℝ) u (fun _ => 0)
  have hH : Measurable H :=
    (MeasurableEmbedding.subtype_coe hE).measurable_extend hu measurable_const
  exact ⟨H, hH, fun z => Subtype.val_injective.extend_apply u _ z,
    intrinsicScalarMap_jointBorelApply cSup dSup hcSup hdSup j hj f H hH⟩

end
end NakanoLattices
