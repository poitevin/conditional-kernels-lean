import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional kernels over a sub-σ-algebra of a finite measure space. -/

namespace ConditionalKernelsNondividing

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω Z : Type*} {mΩ : MeasurableSpace Ω} [mZ : MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]

/-- The conditional law of `f` given the σ-algebra `m`. The identity map to
`(Ω, m)` is the conditioning variable. -/
noncomputable def conditionalKernel (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
    [IsFiniteMeasure μ] (f : Ω → Z) : @Kernel Ω Z m _ :=
  @condDistrib Ω Ω Z _ _ _ mΩ m f id μ _

instance (m : MeasurableSpace Ω) (f : Ω → Z) :
    IsMarkovKernel (conditionalKernel m μ f) := by
  unfold conditionalKernel
  infer_instance

variable {m : MeasurableSpace Ω} {f : Ω → Z}

/-- The rectangle tests in the definition of a joint conditional kernel. -/
theorem setLIntegral_conditionalKernel (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {c : Set Ω} (hc : MeasurableSet[m] c) {s : Set Z} (hs : MeasurableSet s) :
    ∫⁻ ω in c, conditionalKernel m μ f ω s ∂μ = μ (c ∩ f ⁻¹' s) := by
  have hid : @Measurable Ω Ω mΩ m id := fun _ ht => hm _ ht
  simpa only [conditionalKernel, id_eq, Set.preimage_id] using
    setLIntegral_preimage_condDistrib (mβ := m) (X := id) hid hf hs hc

/-- Integrating a nonnegative test of the base point and the tuple agrees
with the iterated integral against the conditional kernel. -/
theorem lintegral_conditionalKernel (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {F : Ω × Z → ℝ≥0∞} (hF : @Measurable (Ω × Z) ℝ≥0∞ (m.prod mZ) _ F) :
    ∫⁻ ω, ∫⁻ z, F (ω, z) ∂(conditionalKernel m μ f ω) ∂μ =
      ∫⁻ ω, F (ω, f ω) ∂μ := by
  have hid : @Measurable Ω Ω mΩ m id := fun _ ht => hm _ ht
  let ν : @Measure Ω m := @Measure.map Ω Ω mΩ m id μ
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ id
  let K := conditionalKernel m μ f
  letI : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (conditionalKernel m μ f))
  let jointMap : Ω → Ω × Z := fun ω => (ω, f ω)
  let joint : @Measure (Ω × Z) (m.prod mZ) :=
    @Measure.map Ω (Ω × Z) mΩ (m.prod mZ) jointMap μ
  let test : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, F (ω, z) ∂K ω
  have htest : @Measurable Ω ℝ≥0∞ m _ test := hF.lintegral_kernel_prod_right'
  calc
    _ = @lintegral Ω m ν test := (@lintegral_map Ω Ω mΩ m μ test id htest hid).symm
    _ = ∫⁻ x, F x ∂(ν.compProd K) := (Measure.lintegral_compProd hF).symm
    _ = ∫⁻ x, F x ∂joint := by
      rw [show ν.compProd K = joint from compProd_map_condDistrib (mβ := m) (X := id) hf]
    _ = _ := @lintegral_map' Ω (Ω × Z) mΩ (m.prod mZ) μ F jointMap
      hF.aemeasurable (hid.aemeasurable.prodMk hf)

end ConditionalKernelsNondividing
