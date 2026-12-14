import ConditionalKernelsNondividing.ConditioningAE
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! Real representatives for functions measurable modulo ambient null events. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped Topology

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}

private theorem exists_measurable_eq_ae_simpleFunc
    (u : @SimpleFunc Ω (conditioningWithNullSets m μ) ℝ) :
    ∃ v : Ω → ℝ, Measurable[m] v ∧ v =ᵐ[μ] u := by
  classical
  letI : MeasurableSpace Ω := conditioningWithNullSets m μ
  have hrep (r : u.range) : ∃ t, MeasurableSet[m] t ∧
      ((u : Ω → ℝ) ⁻¹' {r.val}) =ᵐ[μ] t := u.measurableSet_fiber r.val
  choose s hs hsu using hrep
  let v (ω : Ω) : ℝ := ∑ r : u.range, (s r).indicator (fun _ => r.val) ω
  have hv : Measurable[m] v := by
    letI : MeasurableSpace Ω := m
    exact Finset.measurable_sum _ fun r _ => measurable_const.indicator (hs r)
  refine ⟨v, hv, ?_⟩
  filter_upwards [ae_all_iff.mpr hsu] with ω hω
  let r₀ : u.range := ⟨u ω, u.mem_range_self ω⟩
  change (∑ r : u.range, (s r).indicator (fun _ => r.val) ω) = u ω
  rw [Finset.sum_eq_single r₀]
  · have hmem : ω ∈ s r₀ := Eq.mp (hω r₀) (mem_singleton _)
    exact indicator_of_mem hmem _
  · intro r _ hr
    apply indicator_of_notMem
    intro hmem
    apply hr
    apply Subtype.ext
    exact (mem_singleton_iff.mp (Eq.mpr (hω r) hmem)).symm
  · simp

/-- A real function measurable modulo ambient null sets has a measurable
representative in the original conditioning σ-algebra. -/
theorem exists_measurable_eq_ae_of_conditioningWithNullSets {f : Ω → ℝ}
    (hf : Measurable[conditioningWithNullSets m μ] f) :
    ∃ g : Ω → ℝ, Measurable[m] g ∧ g =ᵐ[μ] f := by
  letI : MeasurableSpace Ω := conditioningWithNullSets m μ
  let u := SimpleFunc.approxOn f hf univ 0 (mem_univ _)
  choose v hvm hveq using fun n => exists_measurable_eq_ae_simpleFunc (u n)
  refine ⟨fun ω => limsup (fun n => v n ω) atTop, ?_, ?_⟩
  · letI : MeasurableSpace Ω := m
    exact Measurable.limsup hvm
  · filter_upwards [ae_all_iff.mpr hveq] with ω hω
    have ht : Tendsto (fun n => u n ω) atTop (𝓝 (f ω)) :=
      SimpleFunc.tendsto_approxOn hf (mem_univ (0 : ℝ)) (by simp)
    exact (ht.congr fun n => (hω n).symm).limsup_eq

end ConditionalKernelsNondividing
