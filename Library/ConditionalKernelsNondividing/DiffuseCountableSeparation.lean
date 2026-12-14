import ConditionalKernelsNondividing.DiffuseCountableProduct
import Mathlib.Probability.Independence.InfinitePi

/-! Exact modular separation of the actual countably many independent
original interval-coordinate event vectors. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

def intervalBitDisagreement : Set (unitInterval × unitInterval) :=
  (Iic unitIntervalHalf ×ˢ Ioi unitIntervalHalf) ∪
    (Ioi unitIntervalHalf ×ˢ Iic unitIntervalHalf)

theorem measurableSet_intervalBitDisagreement : MeasurableSet intervalBitDisagreement :=
  (measurableSet_Iic.prod measurableSet_Ioi).union (measurableSet_Ioi.prod measurableSet_Iic)

theorem intervalBitDisagreement_mass :
    ((volume : Measure unitInterval).prod volume) intervalBitDisagreement = 1 / 2 := by
  have hd : Disjoint (Iic unitIntervalHalf ×ˢ Ioi unitIntervalHalf)
      (Ioi unitIntervalHalf ×ˢ Iic unitIntervalHalf) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact not_lt_of_ge (show x.1 ≤ unitIntervalHalf from hx.1)
      (show unitIntervalHalf < x.1 from hy.1)
  rw [intervalBitDisagreement, measure_union hd
    (measurableSet_Ioi.prod measurableSet_Iic), Measure.prod_prod, Measure.prod_prod]
  norm_num [unitInterval.volume_Iic, unitInterval.volume_Ioi, unitIntervalHalf,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

theorem measurePreserving_independentIntervalPair {i j : ℕ} (hij : i ≠ j) :
    MeasurePreserving (fun z : ℕ → unitInterval => (z i, z j)) independentIntervalMeasure
      ((volume : Measure unitInterval).prod volume) := by
  have hi : iIndepFun (fun i (z : ℕ → unitInterval) => z i) independentIntervalMeasure :=
    iIndepFun_infinitePi (fun _ : ℕ => (measurable_id : Measurable (id : unitInterval → unitInterval)))
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  have h := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp (hi.indepFun hij)
  simpa only [Measure.infinitePi_map_eval] using h

theorem independentInterval_disagreement_mass {i j : ℕ} (hij : i ≠ j) :
    independentIntervalMeasure
      ((fun z : ℕ → unitInterval => (z i, z j)) ⁻¹' intervalBitDisagreement) = 1 / 2 := by
  have h := measurePreserving_independentIntervalPair hij
  rw [← Measure.map_apply h.measurable measurableSet_intervalBitDisagreement,
    h.map_eq, intervalBitDisagreement_mass]

variable (K : WeightedDefect.ExponentInterval) (hK : K.lower < K.upper)
  {E : Set ↥(Icc K.lower K.upper)} (hE : MeasurableSet E)

def diffuseCountableDisagreement (i j : ℕ) :
    Set (↥(Icc K.lower K.upper) × (ℕ → unitInterval)) :=
  E ×ˢ ((fun z : ℕ → unitInterval => (z i, z j)) ⁻¹' intervalBitDisagreement)

include hE in
theorem measurableSet_diffuseCountableDisagreement (i j : ℕ) :
    MeasurableSet (diffuseCountableDisagreement K (E := E) i j) :=
  hE.prod (((measurable_pi_apply i).prodMk (measurable_pi_apply j)) measurableSet_intervalBitDisagreement)

theorem diffuseCountableDisagreement_mass {i j : ℕ} (hij : i ≠ j) :
    diffuseCountableMeasure K hK (diffuseCountableDisagreement K (E := E) i j) =
      diffuseIntervalMeasure K hK E / 2 := by
  rw [diffuseCountableDisagreement, Measure.prod_prod, independentInterval_disagreement_mass hij]
  simp only [div_eq_mul_inv, one_mul]

variable (parameters : Nakano.ContinuousLogic.LanguageParameters)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

theorem modular_diffuseCountableEvent_difference {i j : ℕ} (hij : i ≠ j) :
    (diffuseCountableExponent K).modular (diffuseCountableMeasure K hK)
        (((diffuseCountableEventName K hK parameters hbound hE i).1 -
          (diffuseCountableEventName K hK parameters hbound hE j).1).1) =
      diffuseIntervalMeasure K hK E / 2 := by
  have hS := measurableSet_diffuseCountableDisagreement K hE i j
  have hpower : variablePower (diffuseCountableExponent K)
      (((diffuseCountableEventName K hK parameters hbound hE i).1 -
        (diffuseCountableEventName K hK parameters hbound hE j).1).1)
      =ᵐ[diffuseCountableMeasure K hK]
        (diffuseCountableDisagreement K (E := E) i j).indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [diffuseCountableEventName_ae K hK parameters hbound hE i,
      diffuseCountableEventName_ae K hK parameters hbound hE j,
      AEEqFun.coeFn_sub (diffuseCountableEventName K hK parameters hbound hE i).1.1
        (diffuseCountableEventName K hK parameters hbound hE j).1.1] with x hi hj hd
    have hp : 0 < (diffuseCountableExponent K) x :=
      lt_of_lt_of_le zero_lt_one ((diffuseCountableExponent K).one_le x)
    rw [variablePower, show ((diffuseCountableEventName K hK parameters hbound hE i).1 -
      (diffuseCountableEventName K hK parameters hbound hE j).1).1 =
        (diffuseCountableEventName K hK parameters hbound hE i).1.1 -
          (diffuseCountableEventName K hK parameters hbound hE j).1.1 from rfl,
      hd, Pi.sub_apply, hi, hj]
    classical
    by_cases he : x.1 ∈ E
    · by_cases hzi : x.2 i ≤ unitIntervalHalf <;>
        by_cases hzj : x.2 j ≤ unitIntervalHalf <;>
        simp_all [eventIntervalBit, intervalHalfBit, diffuseCountableDisagreement,
          intervalBitDisagreement, ENNReal.zero_rpow_of_pos hp]
    · simp [eventIntervalBit, he, diffuseCountableDisagreement, ENNReal.zero_rpow_of_pos hp]
  change (∫⁻ x, variablePower (diffuseCountableExponent K)
    (((diffuseCountableEventName K hK parameters hbound hE i).1 -
      (diffuseCountableEventName K hK parameters hbound hE j).1).1) x
      ∂diffuseCountableMeasure K hK) = _
  rw [lintegral_congr_ae hpower]
  exact ((lintegral_indicator_const hS (1 : ℝ≥0∞)).trans (one_mul _)).trans
    (diffuseCountableDisagreement_mass K hK hij)

end
end ConditionalKernelsNondividing
