import ConditionalKernelsNondividing.KernelTests

/-! Conditional laws commute with a measurable choice made in the
conditioning algebra. No countable-generation hypothesis is needed. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω Z : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
  {H : MeasurableSpace Ω} {E : Set Ω} [DecidablePred (· ∈ E)]

theorem conditionalKernel_piecewise (hH : H ≤ mΩ) (hE : MeasurableSet[H] E)
    {f g : Ω → Z} (hf : Measurable[mΩ] f) (hg : Measurable[mΩ] g) :
    conditionalKernel H μ (E.piecewise f g) =ᵐ[μ]
      Kernel.piecewise hE (conditionalKernel H μ f) (conditionalKernel H μ g) := by
  let K := Kernel.piecewise hE (conditionalKernel H μ f) (conditionalKernel H μ g)
  have hrect {c : Set Ω} (hc : MeasurableSet[H] c) {s : Set Z} (hs : MeasurableSet s) :
      ∫⁻ x in c, K x s ∂μ = μ (c ∩ (E.piecewise f g) ⁻¹' s) := by
    have hK : (fun x => K x s) =
        E.piecewise (fun x => conditionalKernel H μ f x s)
          (fun x => conditionalKernel H μ g x s) := by
      funext x
      exact Kernel.piecewise_apply' x s
    rw [hK, lintegral_piecewise (hH E hE), Measure.restrict_restrict (hH E hE),
      Measure.restrict_restrict (hH E hE).compl,
      setLIntegral_conditionalKernel hH hf.aemeasurable (hE.inter hc) hs,
      setLIntegral_conditionalKernel hH hg.aemeasurable (hE.compl.inter hc) hs]
    have hu : c ∩ (E.piecewise f g) ⁻¹' s =
        ((E ∩ c) ∩ f ⁻¹' s) ∪ ((Eᶜ ∩ c) ∩ g ⁻¹' s) := by
      ext x
      by_cases hx : x ∈ E <;> simp [Set.piecewise, hx]
    have hd : Disjoint ((E ∩ c) ∩ f ⁻¹' s) ((Eᶜ ∩ c) ∩ g ⁻¹' s) :=
      disjoint_left.mpr fun x hx hy => hy.1.1 hx.1.1
    rw [hu, measure_union hd (((hH E hE).compl.inter (hH c hc)).inter (hg hs))]
  exact (ae_eq_conditionalKernel_of_rectangle hH
    (hf.piecewise (hH E hE) hg).aemeasurable hrect).symm

end ConditionalKernelsNondividing
