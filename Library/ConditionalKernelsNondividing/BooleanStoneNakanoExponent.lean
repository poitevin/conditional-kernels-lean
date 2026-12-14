import ConditionalKernelsNondividing.BooleanStoneBorelDescent
import ConditionalKernelsNondividing.IntrinsicNakanoModular
import Nakano.ContinuousLogic.WeightedDefect

/-! An ACTUAL bounded exponent is constructed from an intrinsic bounded
scalar in the INTERNALLY constructed general Boolean measure representation.
No event representation or native exponent representative is supplied. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set Nakano.Analysis Nakano.ContinuousLogic

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
    (cSup : (ℕ → C) → C) (hcSup : ∀ c, IsLUB (range c) (cSup c))
    (m : BooleanSigmaMeasureData C cSup)

local notation "μ" => booleanStoneMeasure cSup hcSup m
local notation "e" => booleanStoneEventOrderIso cSup hcSup m
local notation "R" => booleanStoneScalarOrderIso cSup hcSup m

/-- An intrinsic Boolean-full Borel property holds for the CONSTRUCTED
scalar representative, on arbitrary measures including infinite mass. -/
theorem booleanStone_scalar_ae_mem_of_value_top
    (f : IntrinsicRationalScalar C ⊥ ⊤) {S : Set ℝ} (hS : MeasurableSet S)
    (hfull : (booleanStoneUnaryBorelEvaluation cSup hcSup m f).value S hS = ⊤) :
    ∀ᵐ χ ∂μ, R f χ ∈ S := by
  have hclass := congrArg e hfull
  change e ((e).symm (MeasureAlgebra.ofSet μ ((R f : BooleanStonePoint C → ℝ) ⁻¹' S)
    ((R f).measurable hS))) = e ⊤ at hclass
  rw [(e).apply_symm_apply, booleanStoneEventOrderIso_top cSup hcSup m] at hclass
  have heq := (MeasureAlgebra.ofSet_eq_iff μ ((R f).measurable hS) MeasurableSet.univ).mp hclass
  filter_upwards [heq] with χ hχ
  exact Eq.mpr hχ (mem_univ χ)

/-- Clip the CONSTRUCTED scalar to its specified closed exponent interval
to obtain the pointwise bounds required by the actual native Exponent type.
The original intrinsic scalar is retained modulo the constructed measure. -/
def booleanStoneExponent (K : WeightedDefect.ExponentInterval)
    (p : IntrinsicRationalScalar C ⊥ ⊤) : Exponent (BooleanStonePoint C) where
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le_lower
  lower_le_upper := K.lower_le_upper
  toFun χ := max K.lower (min K.upper (R p χ))
  measurable_toFun := measurable_const.max (measurable_const.min (R p).measurable)
  lower_le _ := le_max_left _ _
  le_upper _ := max_le K.lower_le_upper (min_le_left _ _)

/-- The clipped native exponent is an ACTUAL representative of the SAME
original bounded intrinsic exponent. Boundedness is literal intrinsic
Boolean-value-one membership in K, not a supplied AE/native certificate. -/
theorem booleanStoneExponent_represents
    (K : WeightedDefect.ExponentInterval) (p : IntrinsicRationalScalar C ⊥ ⊤)
    (hK : (booleanStoneUnaryBorelEvaluation cSup hcSup m p).value
      (Icc K.lower K.upper) measurableSet_Icc = ⊤) :
    (R p : BooleanStonePoint C → ℝ) =ᵐ[μ] booleanStoneExponent cSup hcSup m K p := by
  filter_upwards [booleanStone_scalar_ae_mem_of_value_top cSup hcSup m p measurableSet_Icc hK]
    with χ hχ
  change R p χ = max K.lower (min K.upper (R p χ))
  rw [min_eq_right hχ.2, max_eq_right hχ.1]

end

end ConditionalKernelsNondividing
