import ConditionalKernelsNondividing.KernelTests
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual conditional laws of independent product-factor observables,
over ANY subalgebra of the first-factor sigma algebra. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω B Z : Type*} (H : MeasurableSpace (Ω × B))
    [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsFiniteMeasure μ] (β : Measure B) [IsProbabilityMeasure β]

/-- Conditioning an independent second-factor observable on ANY original
first-factor subalgebra gives its actual constant law. The source and the
conditioning algebra may be nonseparable, and the target observable may
be a full finite JOINT tuple. This is a proved kernel identity, not an
independence/conditional-law certificate supplied by the caller. -/
theorem conditionalKernel_prod_factor_eq_const
    (hH : H ≤ mΩ.comap (Prod.fst : Ω × B → Ω))
    {g : B → Z} (hg : Measurable g) :
    conditionalKernel H (μ.prod β) (g ∘ Prod.snd) =ᵐ[μ.prod β]
      fun _ => β.map g := by
  letI : IsProbabilityMeasure (β.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  let K : @Kernel (Ω × B) Z H _ := Kernel.const _ (β.map g)
  have hAmbient : H ≤ mΩ.prod mB := hH.trans measurable_fst.comap_le
  have hrect {c : Set (Ω × B)} (hc : MeasurableSet[H] c)
      {s : Set Z} (hs : MeasurableSet s) :
      ∫⁻ x in c, K x s ∂μ.prod β = μ.prod β (c ∩ (g ∘ Prod.snd) ⁻¹' s) := by
    obtain ⟨a, ha, rfl⟩ := hH c hc
    have htarget : Prod.fst ⁻¹' a ∩ (g ∘ Prod.snd) ⁻¹' s = a ×ˢ (g ⁻¹' s) := rfl
    change (∫⁻ _ in Prod.fst ⁻¹' a, (β.map g) s ∂μ.prod β) = _
    rw [htarget, lintegral_const, Measure.restrict_apply_univ, ← prod_univ,
      Measure.prod_prod, measure_univ, mul_one, Measure.map_apply hg hs, Measure.prod_prod, mul_comm]
  exact (ae_eq_conditionalKernel_of_rectangle hAmbient
    (hg.comp measurable_snd).aemeasurable hrect).symm

end ConditionalKernelsNondividing
