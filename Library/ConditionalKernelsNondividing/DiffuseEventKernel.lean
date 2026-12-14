import ConditionalKernelsNondividing.DiffusePositiveProduct
import ConditionalKernelsNondividing.IntervalBernoulliKernel

/-! Native event indicators and their actual weighted conditional laws
over the SAME literal positive generator in the diffuse product model. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable (K : WeightedDefect.ExponentInterval) (hK : K.lower < K.upper)
  (parameters : LanguageParameters)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

def diffuseProductAnchor := (diffuseProductOneName K hK parameters hbound).1

theorem diffuseProductAnchor_nonneg : 0 ≤ diffuseProductAnchor K hK parameters hbound := by
  change (0 : ↥(Icc K.lower K.upper) × unitInterval →ₘ[diffuseProductMeasure K hK] ℝ) ≤ _
  apply AEEqFun.coeFn_le.mp
  filter_upwards [diffuseProductOneName_ae K hK parameters hbound,
    AEEqFun.coeFn_zero (α := ↥(Icc K.lower K.upper) × unitInterval)
      (μ := diffuseProductMeasure K hK) (β := ℝ)] with x hx hz
  change (diffuseProductAnchor K hK parameters hbound).1 x = 1 at hx
  rw [hx, hz]
  exact zero_le_one

theorem anchorMeasure_diffuseProductAnchor :
    anchorMeasure (diffuseProductMeasure K hK) (diffuseProductExponent K)
        (diffuseProductAnchor K hK parameters hbound).1 = diffuseProductMeasure K hK := by
  have hd : variablePower (diffuseProductExponent K)
      (diffuseProductAnchor K hK parameters hbound).1 =ᵐ[diffuseProductMeasure K hK] 1 := by
    filter_upwards [diffuseProductOneName_ae K hK parameters hbound] with x hx
    change (diffuseProductAnchor K hK parameters hbound).1 x = 1 at hx
    simp only [variablePower, hx, abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, Pi.one_apply]
  rw [anchorMeasure, withDensity_congr_ae hd, withDensity_one]

@[implicit_reducible] def diffuseOneConditioning :
    MeasurableSpace (↥(Icc K.lower K.upper) × unitInterval) :=
  anchorConditioning (diffuseProductAnchor K hK parameters hbound).1 (diffuseProductExponent K)
    (fun _ : Unit => (diffuseProductAnchor K hK parameters hbound).1)

theorem diffuseOneConditioning_completed :
    conditioningWithNullSets (diffuseOneConditioning K hK parameters hbound) (diffuseProductMeasure K hK) =
      conditioningWithNullSets
        ((inferInstance : MeasurableSpace ↥(Icc K.lower K.upper)).comap
          (Prod.fst : ↥(Icc K.lower K.upper) × unitInterval → ↥(Icc K.lower K.upper)))
        (diffuseProductMeasure K hK) := by
  have h := conditioningWithNullSets_anchorConditioning_self_eq_exponent
    (diffuseProductAnchor K hK parameters hbound) (diffuseProductAnchor_nonneg K hK parameters hbound)
    (fun _ : Unit => (diffuseProductAnchor K hK parameters hbound).1) (fun _ => rfl)
  have he : (borel ℝ).comap (diffuseProductExponent K : ↥(Icc K.lower K.upper) × unitInterval → ℝ) =
      (inferInstance : MeasurableSpace ↥(Icc K.lower K.upper)).comap
        (Prod.fst : ↥(Icc K.lower K.upper) × unitInterval → ↥(Icc K.lower K.upper)) := by
    change (borel ℝ).comap (Subtype.val ∘ Prod.fst) =
      ((borel ℝ).comap (Subtype.val : ↥(Icc K.lower K.upper) → ℝ)).comap Prod.fst
    rw [MeasurableSpace.comap_comp]
  simpa only [anchorMeasure_diffuseProductAnchor, he] using h

variable {E : Set ↥(Icc K.lower K.upper)} (hE : MeasurableSet E)

def diffuseEventVector : (diffuseProductExponent K).Space (diffuseProductMeasure K hK) :=
  probabilityBoundedVector _ _ (eventIntervalBit E) (measurable_eventIntervalBit hE) (by
    classical
    intro x
    by_cases he : x.1 ∈ E <;> by_cases hz : x.2 ≤ unitIntervalHalf <;>
      simp [eventIntervalBit, intervalHalfBit, he, hz])

theorem diffuseEventVector_ae :
    ((diffuseEventVector K hK hE).1 : ↥(Icc K.lower K.upper) × unitInterval → ℝ)
      =ᵐ[diffuseProductMeasure K hK] eventIntervalBit E :=
  probabilityBoundedVector_ae _ _ _ _ _

def diffuseEventName :
    ClosedBall ((diffuseProductExponent K).Space (diffuseProductMeasure K hK)) (1 : BallRadius) :=
  ⟨diffuseEventVector K hK hE, by
    simpa using norm_probabilityBoundedVector_le_one (diffuseProductExponent K)
      (diffuseProductMeasure K hK) _ _ _⟩

theorem diffuseEventRatio_ae :
    (fun x => (diffuseEventVector K hK hE).1 x /
        (diffuseProductAnchor K hK parameters hbound).1 x)
      =ᵐ[diffuseProductMeasure K hK] eventIntervalBit E := by
  filter_upwards [diffuseEventVector_ae K hK hE,
    diffuseProductOneName_ae K hK parameters hbound] with x hx ha
  change (diffuseEventVector K hK hE).1 x / (diffuseProductOneName K hK parameters hbound).1.1 x = _
  rw [hx, ha, div_one]

theorem diffuseEvent_conditionalKernel :
    letI : IsFiniteMeasure (anchorMeasure (diffuseProductMeasure K hK) (diffuseProductExponent K)
      (diffuseProductAnchor K hK parameters hbound).1) :=
        isFiniteMeasure_anchorMeasure (diffuseProductAnchor K hK parameters hbound).property
    conditionalKernel (diffuseOneConditioning K hK parameters hbound)
        (anchorMeasure (diffuseProductMeasure K hK) (diffuseProductExponent K)
          (diffuseProductAnchor K hK parameters hbound).1)
        (fun x => (diffuseEventVector K hK hE).1 x /
          (diffuseProductAnchor K hK parameters hbound).1 x)
      =ᵐ[anchorMeasure (diffuseProductMeasure K hK) (diffuseProductExponent K)
        (diffuseProductAnchor K hK parameters hbound).1]
          fun x => eventBernoulliLaw E x.1 := by
  letI : IsFiniteMeasure (anchorMeasure (diffuseProductMeasure K hK) (diffuseProductExponent K)
    (diffuseProductAnchor K hK parameters hbound).1) :=
      isFiniteMeasure_anchorMeasure (diffuseProductAnchor K hK parameters hbound).property
  simp only [anchorMeasure_diffuseProductAnchor]
  rw [conditionalKernel_congr_ae (diffuseEventRatio_ae K hK parameters hbound hE)]
  have hcomplete := diffuseOneConditioning_completed K hK parameters hbound
  have hNative := anchorConditioning_le_ambient
    (diffuseProductAnchor K hK parameters hbound).1.measurable
    (diffuseProductExponent K).measurable_toFun
    (fun _ : Unit => (diffuseProductAnchor K hK parameters hbound).1.measurable)
  have hchange := conditionalKernel_ae_eq_of_same_aeEvents hNative measurable_fst.comap_le
    ((le_conditioningWithNullSets _ _).trans_eq hcomplete)
    ((le_conditioningWithNullSets _ _).trans_eq hcomplete.symm)
    (measurable_eventIntervalBit hE).aemeasurable
  exact hchange.trans (conditionalKernel_eventIntervalBit (diffuseIntervalMeasure K hK) hE)

end
end ConditionalKernelsNondividing
