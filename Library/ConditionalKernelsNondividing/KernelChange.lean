import ConditionalKernelsNondividing.KernelTests

/-! Changing the weight and applying a base-dependent map to a conditional law. -/

namespace ConditionalKernelsNondividing

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω Z W : Type*} {mΩ m : MeasurableSpace Ω}
  [mZ : MeasurableSpace Z] [mW : MeasurableSpace W]
  [StandardBorelSpace Z] [Nonempty Z] [StandardBorelSpace W] [Nonempty W]
  {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]

/-- A measurable weight from the conditioning algebra leaves the conditional
law unchanged almost everywhere for the new measure. At the same time a
base-dependent transformation pushes each conditional measure forward
by the transformation at that base point. -/
theorem conditionalKernel_withDensity_map_ae (hm : m ≤ mΩ)
    {f : Ω → Z} (hf : @Measurable Ω Z mΩ mZ f)
    {w : Ω → ℝ≥0∞} (hw : @Measurable Ω ℝ≥0∞ m _ w)
    [IsFiniteMeasure (μ.withDensity w)]
    {g : Ω × Z → W} (hg : @Measurable (Ω × Z) W (m.prod mZ) mW g) :
    conditionalKernel m (μ.withDensity w) (fun ω => g (ω, f ω)) =ᵐ[μ.withDensity w]
      fun ω => (conditionalKernel m μ f ω).map (fun z => g (ω, z)) := by
  classical
  letI : MeasurableSpace Ω := mΩ
  let ν := μ.withDensity w
  let K := conditionalKernel m μ f
  let K' : @Kernel Ω W m mW := by
    letI : MeasurableSpace Ω := m
    exact (((Kernel.id.parallelComp K).comap (fun ω => (ω, ω))
      (measurable_id.prodMk measurable_id)).map g)
  have hMarkov : IsMarkovKernel K' := by
    letI : MeasurableSpace Ω := m
    change IsMarkovKernel (((Kernel.id.parallelComp K).comap (fun ω => (ω, ω)) _).map g)
    exact Kernel.IsMarkovKernel.map _ hg
  have hK' (ω : Ω) : K' ω = (K ω).map (fun z => g (ω, z)) := by
    letI : MeasurableSpace Ω := m
    dsimp only [K']
    rw [Kernel.map_apply _ hg, Kernel.comap_apply, Kernel.parallelComp_apply,
      Kernel.id_apply, Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
    rfl
  let f' : Ω → W := fun ω => g (ω, f ω)
  have hf' : Measurable f' := hg.comp ((measurable_id'' hm).prodMk hf)
  have hw₀ : Measurable w := hw.mono hm le_rfl
  suffices h : K' =ᵐ[ν] conditionalKernel m ν f' by
    filter_upwards [h] with ω hω
    exact hω.symm.trans (hK' ω)
  letI : IsMarkovKernel K' := hMarkov
  apply ae_eq_conditionalKernel_of_rectangle hm hf'.aemeasurable
  intro c hc s hs
  have hc₀ := hm c hc
  let F := (g ⁻¹' s).indicator (w ∘ Prod.fst)
  have hF : @Measurable _ ℝ≥0∞ (m.prod mZ) _ F := by
    letI : MeasurableSpace Ω := m
    exact (hw.comp measurable_fst).indicator (hg hs)
  have hK's : Measurable (fun ω => K' ω s) :=
    (K'.measurable_coe hs).mono hm le_rfl
  have htest (ω : Ω) :
      w ω * K' ω s = ∫⁻ z, F (ω, z) ∂(K ω) := by
    letI : MeasurableSpace Ω := m
    have hgω : Measurable (fun z => g (ω, z)) := hg.comp measurable_prodMk_left
    let t := (fun z => g (ω, z)) ⁻¹' s
    have ht : MeasurableSet t := hgω hs
    rw [hK' ω, Measure.map_apply hgω hs, ← lintegral_indicator_one ht,
      ← lintegral_const_mul _ (measurable_one.indicator ht)]
    congr 1
    funext z
    by_cases hz : z ∈ t
    · have hz' : (ω, z) ∈ g ⁻¹' s := hz
      simp [F, hz, hz']
    · have hz' : (ω, z) ∉ g ⁻¹' s := hz
      simp [F, hz, hz']
  calc
    _ = ∫⁻ ω in c, w ω * K' ω s ∂μ :=
      setLIntegral_withDensity_eq_setLIntegral_mul μ hw₀ hK's hc₀
    _ = ∫⁻ ω in c, ∫⁻ z, F (ω, z) ∂(K ω) ∂μ := by simp_rw [htest]
    _ = ∫⁻ ω in c, F (ω, f ω) ∂μ :=
      setLIntegral_conditionalKernel_test hm hf.aemeasurable hF hc
    _ = ∫⁻ ω in c, (f' ⁻¹' s).indicator w ω ∂μ := rfl
    _ = ν (c ∩ f' ⁻¹' s) := by
      rw [lintegral_indicator (hf' hs), Measure.restrict_restrict (hf' hs),
        Set.inter_comm (f' ⁻¹' s), withDensity_apply _ (hc₀.inter (hf' hs))]

/-- Reweighting by a conditioning-measurable density alone preserves the
conditional law almost everywhere for the new measure. -/
theorem conditionalKernel_withDensity_ae_eq (hm : m ≤ mΩ)
    {f : Ω → Z} (hf : @Measurable Ω Z mΩ mZ f)
    {w : Ω → ℝ≥0∞} (hw : @Measurable Ω ℝ≥0∞ m _ w) [IsFiniteMeasure (μ.withDensity w)] :
    conditionalKernel m (μ.withDensity w) f =ᵐ[μ.withDensity w] conditionalKernel m μ f := by
  have h := conditionalKernel_withDensity_map_ae (μ := μ) (m := m) (W := Z)
    hm hf hw (g := Prod.snd) (@measurable_snd Ω Z m mZ)
  change conditionalKernel m (μ.withDensity w) f =ᵐ[μ.withDensity w]
    (fun ω => (conditionalKernel m μ f ω).map id) at h
  simpa only [Measure.map_id] using h

/-- Restricting the measure to a conditioning event restricts its conditional
kernel to that event. -/
theorem conditionalKernel_restrict_ae_eq (hm : m ≤ mΩ)
    {f : Ω → Z} (hf : @Measurable Ω Z mΩ mZ f)
    {c : Set Ω} (hc : MeasurableSet[m] c) :
    conditionalKernel m (μ.restrict c) f =ᵐ[μ.restrict c] conditionalKernel m μ f := by
  let w : Ω → ℝ≥0∞ := c.indicator 1
  have hw : @Measurable Ω ℝ≥0∞ m _ w := measurable_one.indicator hc
  have h (ρ : @Measure Ω mΩ) [IsFiniteMeasure ρ] (hρ : ρ = μ.withDensity w) :
      conditionalKernel m ρ f =ᵐ[ρ] conditionalKernel m μ f := by
    subst ρ
    exact conditionalKernel_withDensity_ae_eq hm hf hw
  exact h (μ.restrict c) (withDensity_indicator_one (hm c hc)).symm

end ConditionalKernelsNondividing
