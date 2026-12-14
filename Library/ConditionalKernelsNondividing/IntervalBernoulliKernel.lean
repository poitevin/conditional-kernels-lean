import ConditionalKernelsNondividing.ConditionalKernelPiecewise
import ConditionalKernelsNondividing.IndependentFactorKernel
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The literal closed-half-interval indicator and its event-dependent
Bernoulli conditional law on an independent interval product. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

def unitIntervalHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

def intervalHalfBit : unitInterval → ℝ := (Iic unitIntervalHalf).indicator (fun _ => 1)

theorem measurable_intervalHalfBit : Measurable intervalHalfBit :=
  measurable_const.indicator measurableSet_Iic

theorem intervalHalfBit_law :
    (volume : Measure unitInterval).map intervalHalfBit =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
  have h₁ : intervalHalfBit =ᵐ[(volume : Measure unitInterval).restrict (Iic unitIntervalHalf)]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact indicator_of_mem hx _
  have h₀ : intervalHalfBit =ᵐ[(volume : Measure unitInterval).restrict (Iic unitIntervalHalf)ᶜ]
      fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with x hx
    exact indicator_of_notMem hx _
  calc
    _ = (((volume : Measure unitInterval).restrict (Iic unitIntervalHalf)) +
        (volume : Measure unitInterval).restrict (Iic unitIntervalHalf)ᶜ).map intervalHalfBit := by
      rw [Measure.restrict_add_restrict_compl measurableSet_Iic]
    _ = _ := by
      rw [Measure.map_add _ _ measurable_intervalHalfBit, Measure.map_congr h₁,
        Measure.map_congr h₀, Measure.map_const, Measure.map_const]
      norm_num [Measure.restrict_apply_univ, unitIntervalHalf, add_comm,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]

def eventIntervalBit {Ω : Type*} (E : Set Ω) : Ω × unitInterval → ℝ :=
  (Prod.fst ⁻¹' E).indicator (intervalHalfBit ∘ Prod.snd)

def eventBernoulliLaw {Ω : Type*} (E : Set Ω) (x : Ω) : Measure ℝ := by
  classical
  exact if x ∈ E then
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  else Measure.dirac 0

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  {E : Set Ω}

theorem measurable_eventIntervalBit (hE : MeasurableSet E) : Measurable (eventIntervalBit E) :=
  (measurable_intervalHalfBit.comp measurable_snd).indicator (measurable_fst hE)

theorem conditionalKernel_eventIntervalBit (hE : MeasurableSet E) :
    conditionalKernel (mΩ.comap (Prod.fst : Ω × unitInterval → Ω))
        (μ.prod (volume : Measure unitInterval)) (eventIntervalBit E)
      =ᵐ[μ.prod (volume : Measure unitInterval)] fun x => eventBernoulliLaw E x.1 := by
  classical
  let H := mΩ.comap (Prod.fst : Ω × unitInterval → Ω)
  have hH : H ≤ mΩ.prod (inferInstance : MeasurableSpace unitInterval) := measurable_fst.comap_le
  have hfst : @Measurable (Ω × unitInterval) Ω H mΩ Prod.fst := Measurable.of_comap_le le_rfl
  have hpiece := conditionalKernel_piecewise (μ := μ.prod (volume : Measure unitInterval)) hH
    (hfst hE) (measurable_intervalHalfBit.comp measurable_snd)
    (show @Measurable (Ω × unitInterval) ℝ
      (mΩ.prod (inferInstance : MeasurableSpace unitInterval)) _ (fun _ => (0 : ℝ)) from measurable_const)
  have hbit := conditionalKernel_prod_factor_eq_const H (μ := μ) (volume : Measure unitInterval)
    le_rfl measurable_intervalHalfBit
  have hzero := conditionalKernel_ae_eq_dirac_of_ae_eq_const
    (μ := μ.prod (volume : Measure unitInterval)) (m := H) hH
    (ae_eq_rfl : (fun _ : Ω × unitInterval => (0 : ℝ)) =ᵐ[μ.prod volume] fun _ => 0)
  filter_upwards [hpiece, hbit, hzero] with x hp hb hz
  change conditionalKernel H (μ.prod volume) (eventIntervalBit E) x = _
  change conditionalKernel H (μ.prod volume) (eventIntervalBit E) x = _ at hp
  rw [Kernel.piecewise_apply] at hp
  by_cases hx : x.1 ∈ E
  · simpa [eventBernoulliLaw, hx, hb, intervalHalfBit_law] using hp
  · simpa [eventBernoulliLaw, hx, hz] using hp

end
end ConditionalKernelsNondividing
