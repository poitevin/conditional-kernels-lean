import NakanoLattices.Stability.SupportRatios
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Coordinate integrals for weights on the original relative Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C Z : Type*} [BooleanAlgebra C] [MeasurableSpace Z]
  (cSup : (ℕ → C) → C) (hcSup : ∀ u, IsLUB (range u) (cSup u))
  (m : BooleanSigmaMeasureData C cSup) (β : SigmaBooleanEvaluation Z C cSup)

local notation "μ" => coordinateDistribution β hcSup m
local notation "Q" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)

/-- Restrict the density to a Borel event and integrate its original cuts. -/
theorem booleanWeightedEventMass_coordinate (w : Z → ℝ) (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    {D : Set Z} (hD : MeasurableSet D) :
    booleanWeightedEventMass cSup hcSup m (Q w hw) (β.value D hD) = ∫⁻ z in D, ENNReal.ofReal (w z) ∂μ := by
  rw [booleanWeightedEventMass, booleanScalarPositivePartOn_coordinate cSup hcSup β hD w hw hw₀,
    booleanPositiveIntegral_coordinate, ← lintegral_indicator hD]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ D <;> simp [hz]

/-- The distribution of the common weight on the relative support is obtained
by weighting the original coordinate distribution by the density. -/
theorem coordinateDistribution_weightedSupport (w : Z → ℝ) (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    {e : C} (he : e = (Q w hw).cut 0) :
    letI := principalIdealBooleanAlgebra e
    coordinateDistribution (booleanEvaluationRestrict cSup hcSup e β)
        (principalIdealCountableSup_isLUB cSup hcSup e)
        (booleanWeightedMeasureDataOn cSup hcSup m (Q w hw) he.le) =
      (μ).withDensity (fun z => ENNReal.ofReal (w z)) := by
  letI := principalIdealBooleanAlgebra e
  ext D hD
  rw [coordinateDistribution_apply _ _ _ hD, withDensity_apply _ hD]
  change booleanWeightedEventMass cSup hcSup m (Q w hw) (e ⊓ β.value D hD) = _
  have hpos : MeasurableSet (w ⁻¹' Ioi 0) := hw measurableSet_Ioi
  have he' : e = β.value (w ⁻¹' Ioi 0) hpos := by
    simpa only [IntrinsicRealScalar.toRational, coordinateScalar_cut, Rat.cast_zero] using he
  rw [he', ← β.map_inter hcSup _ _ hpos hD, booleanWeightedEventMass_coordinate cSup hcSup m β w hw hw₀
    (hpos.inter hD), ← lintegral_indicator (hpos.inter hD), ← lintegral_indicator hD]
  apply lintegral_congr
  intro z
  by_cases hzD : z ∈ D
  · by_cases hz : 0 < w z
    · simp [hz, hzD]
    · have hwz : w z = 0 := le_antisymm (not_lt.mp hz) (hw₀ z)
      simp [hzD, hwz]
  · simp [hzD]

namespace BooleanNakanoSpace

variable {p : BooleanNakanoExponent cSup hcSup}

/-- The weight of an anchor has the same coordinate density on its support. -/
theorem coordinateDistribution_weightOn_coordinate (f : BooleanNakanoSpace m p)
    {e : C} (he : e = booleanScalarSupport cSup hcSup f.scalar)
    (w : Z → ℝ) (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    (hwf : Q w hw = booleanNakanoPower cSup hcSup f.scalar p.scalar) :
    letI := principalIdealBooleanAlgebra e
    coordinateDistribution (booleanEvaluationRestrict cSup hcSup e β)
        (principalIdealCountableSup_isLUB cSup hcSup e) (weightOn f he.le) =
      (μ).withDensity (fun z => ENNReal.ofReal (w z)) := by
  letI := principalIdealBooleanAlgebra e
  have hcut : e = (Q w hw).cut 0 := by rw [hwf, booleanNakanoPower_cut_zero, he]
  have hweight : weightOn f he.le = booleanWeightedMeasureDataOn cSup hcSup m (Q w hw) hcut.le := by
    unfold weightOn
    congr 1
    exact hwf.symm
  rw [hweight]
  exact coordinateDistribution_weightedSupport cSup hcSup m β w hw hw₀ hcut

end BooleanNakanoSpace
end
end NakanoLattices
