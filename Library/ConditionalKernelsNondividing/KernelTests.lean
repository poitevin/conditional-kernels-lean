import ConditionalKernelsNondividing.ConditionalKernel
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! Uniqueness and base-dependent tests for conditional kernels. -/

namespace ConditionalKernelsNondividing

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω Z : Type*} {mΩ m : MeasurableSpace Ω} [mZ : MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
  {f : Ω → Z}

theorem conditionalKernel_congr_ae {g : Ω → Z} (h : f =ᵐ[μ] g) :
    conditionalKernel m μ f = conditionalKernel m μ g :=
  condDistrib_congr_left (mβ := m) (X := id) h

/-- An almost surely constant tuple has the corresponding Dirac kernel. -/
theorem conditionalKernel_ae_eq_dirac_of_ae_eq_const (hm : m ≤ mΩ)
    {z : Z} (h : f =ᵐ[μ] fun _ => z) :
    conditionalKernel m μ f =ᵐ[μ] fun _ => Measure.dirac z := by
  rw [conditionalKernel_congr_ae (m := m) h]
  have hconst := condDistrib_const (mβ := m) (μ := μ) id z
  rw [← trim_eq_map (μ := μ) hm] at hconst
  apply ae_eq_of_ae_eq_trim (hm := hm)
  filter_upwards [hconst] with ω hω
  exact hω.trans (Kernel.deterministic_apply _ _)

/-- The rectangle tests determine the whole probability kernel almost everywhere. -/
theorem ae_eq_conditionalKernel_of_rectangle (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {K : @Kernel Ω Z m mZ} [IsMarkovKernel K]
    (hK : ∀ {c : Set Ω}, MeasurableSet[m] c → ∀ {s : Set Z}, MeasurableSet s →
      ∫⁻ ω in c, K ω s ∂μ = μ (c ∩ f ⁻¹' s)) :
    K =ᵐ[μ] conditionalKernel m μ f := by
  letI : MeasurableSpace Ω := m
  let ν := μ.trim hm
  let joint : @Measure (Ω × Z) (m.prod mZ) :=
    @Measure.map Ω (Ω × Z) mΩ (m.prod mZ) (fun ω => (ω, f ω)) μ
  have hKjoint : ν.compProd K = joint := by
    letI : IsFiniteMeasure (ν.compProd K) :=
      ⟨by rw [Measure.compProd_apply_univ]; exact measure_lt_top ν _⟩
    apply Measure.ext_prod
    intro c s hc hs
    rw [Measure.compProd_apply_prod hc hs,
      setLIntegral_trim hm (K.measurable_coe hs) hc]
    rw [hK hc hs]
    have hid := (measurable_id'' hm).aemeasurable (μ := μ)
    rw [show joint (c ×ˢ s) = μ (c ∩ f ⁻¹' s) by
      simpa only [joint, Set.mk_preimage_prod, Set.preimage_id] using
        Measure.map_apply_of_aemeasurable (hid.prodMk hf) (hc.prod hs)]
  have hmarg : ν = @Measure.map Ω Ω mΩ m id μ := trim_eq_map hm
  have h := condDistrib_ae_eq_of_measure_eq_compProd (mβ := m) id hf
    (hKjoint.symm.trans (congrArg (fun ρ : @Measure Ω m => ρ.compProd K) hmarg))
  rw [← hmarg] at h
  exact ae_eq_of_ae_eq_trim h.symm

/-- To compare conditional kernels over nested algebras, it suffices to
compare the almost-everywhere values on each measurable set. -/
theorem conditionalKernel_ae_eq_of_ae_eq_apply {m' : MeasurableSpace Ω} {g : Ω → Z}
    (hmm' : m ≤ m') (hm' : m' ≤ mΩ) (hg : AEMeasurable g μ)
    (h : ∀ s, MeasurableSet s → (fun ω => conditionalKernel m μ f ω s) =ᵐ[μ]
      fun ω => conditionalKernel m' μ g ω s) :
    conditionalKernel m μ f =ᵐ[μ] conditionalKernel m' μ g := by
  let K := (conditionalKernel m μ f).comap id (measurable_id'' hmm')
  change (fun ω => K ω) =ᵐ[μ] conditionalKernel m' μ g
  apply ae_eq_conditionalKernel_of_rectangle hm' hg
  intro c hc s hs
  change (∫⁻ ω in c, conditionalKernel m μ f ω s ∂μ) = μ (c ∩ g ⁻¹' s)
  exact (lintegral_congr_ae (ae_restrict_of_ae (h s hs))).trans
    (setLIntegral_conditionalKernel hm' hg hc hs)

/-- A nonnegative base-dependent test disintegrates on every conditioning
event, even when the integral is infinite. -/
theorem setLIntegral_conditionalKernel_test (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {F : Ω × Z → ℝ≥0∞} (hF : @Measurable (Ω × Z) ℝ≥0∞ (m.prod mZ) _ F)
    {c : Set Ω} (hc : MeasurableSet[m] c) :
    ∫⁻ ω in c, ∫⁻ z, F (ω, z) ∂(conditionalKernel m μ f ω) ∂μ =
      ∫⁻ ω in c, F (ω, f ω) ∂μ := by
  classical
  letI : MeasurableSpace Ω := m
  let G := (Prod.fst ⁻¹' c).indicator F
  have hG : Measurable G := hF.indicator (measurable_fst hc)
  have hinner (ω : Ω) :
      (∫⁻ z, G (ω, z) ∂(conditionalKernel m μ f ω)) =
        c.indicator (fun x => ∫⁻ z, F (x, z) ∂(conditionalKernel m μ f x)) ω := by
    by_cases h : ω ∈ c <;> simp [G, h]
  have hdiag (ω : Ω) : G (ω, f ω) = c.indicator (fun x => F (x, f x)) ω := by
    by_cases h : ω ∈ c <;> simp [G, h]
  have heq := lintegral_conditionalKernel hm hf hG
  simp_rw [hinner, hdiag] at heq
  simpa only [lintegral_indicator (hm c hc)] using heq

/-- The kernel integral of a nonnegative base-dependent test is its
conditional Lebesgue expectation. -/
theorem conditionalKernel_test_ae_eq_condLExp (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {F : Ω × Z → ℝ≥0∞} (hF : @Measurable (Ω × Z) ℝ≥0∞ (m.prod mZ) _ F) :
    (fun ω => ∫⁻ z, F (ω, z) ∂(conditionalKernel m μ f ω)) =ᵐ[μ]
      condLExp m μ (fun ω => F (ω, f ω)) :=
  ae_eq_condLExp hm μ _ hF.lintegral_kernel_prod_right' fun _ hc =>
    setLIntegral_conditionalKernel_test hm hf hF hc

/-- The corresponding conditional-expectation identity for integrable real tests. -/
theorem conditionalKernel_test_ae_eq_condExp (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {F : Ω × Z → ℝ} (hF : @Measurable (Ω × Z) ℝ (m.prod mZ) _ F)
    (hi : Integrable (fun ω => F (ω, f ω)) μ) :
    (fun ω => ∫ z, F (ω, z) ∂(conditionalKernel m μ f ω)) =ᵐ[μ]
      condExp m μ (fun ω => F (ω, f ω)) := by
  simpa only [conditionalKernel, MeasurableSpace.comap_id, id_eq] using
    (condExp_prod_ae_eq_integral_condDistrib (mβ := m) (X := id)
      (measurable_id'' hm) hf hF.stronglyMeasurable hi).symm

end ConditionalKernelsNondividing
