import ConditionalKernelsNondividing.DiffusePositiveSource
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The constructed affine probability measure is EXACTLY normalized
Lebesgue measure on the ORIGINAL closed exponent interval. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable (K : WeightedDefect.ExponentInterval) (hK : K.lower < K.upper)

theorem diffuseIntervalMeasure_Iic (a : ↥(Icc K.lower K.upper)) :
    diffuseIntervalMeasure K hK (Iic a) =
      ENNReal.ofReal (((a : ℝ) - K.lower) / (K.upper - K.lower)) := by
  have hpre : (diffuseIntervalHomeomorph K hK) ⁻¹' Iic a =
      Iic ((diffuseIntervalHomeomorph K hK).symm a) := by
    ext x
    change ((K.upper - K.lower) * (x : ℝ) + K.lower ≤ (a : ℝ)) ↔
      (x : ℝ) ≤ ((a : ℝ) - K.lower) / (K.upper - K.lower)
    rw [le_div_iff₀ (sub_pos.mpr hK)]
    constructor <;> intro h <;> nlinarith
  rw [diffuseIntervalMeasure, Measure.map_apply
    (diffuseIntervalHomeomorph K hK).continuous.measurable measurableSet_Iic,
    hpre, unitInterval.volume_Iic]
  rfl

theorem diffuseIntervalMeasure_eq_normalizedLebesgue :
    diffuseIntervalMeasure K hK =
      (ENNReal.ofReal (K.upper - K.lower))⁻¹ •
        (volume : Measure ℝ).comap (Subtype.val : ↥(Icc K.lower K.upper) → ℝ) := by
  apply Measure.ext_of_Iic
  intro a
  rw [diffuseIntervalMeasure_Iic, Measure.smul_apply,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs => measurableSet_Icc.subtype_image hs) volume measurableSet_Iic,
    image_subtype_val_Icc_Iic, Real.volume_Icc,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hK), div_eq_mul_inv]
  exact mul_comm _ _

end
end ConditionalKernelsNondividing
