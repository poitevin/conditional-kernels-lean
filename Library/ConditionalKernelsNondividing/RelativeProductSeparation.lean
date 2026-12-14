import ConditionalKernelsNondividing.KernelProduct
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Relative products distinguish scalars that vary over the conditioning algebra. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω Z : Type*} {m mΩ : MeasurableSpace Ω} [mZ : MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
  {f : Ω → Z}

/-- A conditioning-measurable test integrates in the product exactly as
it does on the original graph of the conditioned variable. -/
theorem lintegral_relativeProduct_conditionalKernel (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {F : Ω × Z → ℝ≥0∞} (hF : @Measurable (Ω × Z) ℝ≥0∞ (m.prod mZ) _ F) :
    ∫⁻ x, F x ∂relativeProduct hm μ (conditionalKernel m μ f) = ∫⁻ ω, F (ω, f ω) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  have hmprod : m.prod mZ ≤ mΩ.prod mZ :=
    sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  rw [relativeProduct, Measure.lintegral_compProd (hF.mono hmprod le_rfl)]
  exact lintegral_conditionalKernel hm hf hF

/-- The second projection of the relative product has the original law
of the conditioned variable. -/
theorem relativeProduct_conditionalKernel_snd (hm : m ≤ mΩ) (hf : AEMeasurable f μ) :
    letI : MeasurableSpace Ω := mΩ
    (relativeProduct hm μ (conditionalKernel m μ f)).snd = μ.map f := by
  letI : MeasurableSpace Ω := mΩ
  apply Measure.ext
  intro s hs
  rw [Measure.snd_apply hs, Measure.map_apply_of_aemeasurable hf hs]
  let c : Set (Ω × Z) := Prod.snd ⁻¹' s
  let F : Ω × Z → ℝ≥0∞ := c.indicator 1
  have hF : @Measurable (Ω × Z) ℝ≥0∞ (m.prod mZ) _ F := by
    letI : MeasurableSpace Ω := m
    exact measurable_const.indicator (measurable_snd hs)
  have htest := lintegral_relativeProduct_conditionalKernel hm hf hF
  have hc : MeasurableSet c := measurable_snd hs
  have hleft : (∫⁻ x, F x ∂relativeProduct hm μ (conditionalKernel m μ f)) =
      relativeProduct hm μ (conditionalKernel m μ f) c := lintegral_indicator_one hc
  refine (hleft.symm.trans htest).trans ?_
  have hdiag : (fun ω => F (ω, f ω)) = (f ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) := by
    funext ω
    by_cases h : f ω ∈ s <;> simp [F, c, h]
  rw [hdiag, lintegral_indicator_one₀ (hf.nullMeasurableSet_preimage hs)]

/-- In the relative product, a scalar of the two copies agrees almost
everywhere exactly when it admits a conditioning-measurable representative
on the original space. The scalar need not be integrable. -/
theorem relativeProduct_conditionalKernel_ae_eq_iff (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    {q : Z → ℝ} (hq : Measurable q) :
    (fun x : Ω × Z => q (f x.1)) =ᵐ[relativeProduct hm μ (conditionalKernel m μ f)]
        (fun x => q x.2) ↔
      ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] (fun ω => q (f ω)) := by
  classical
  letI : MeasurableSpace Ω := mΩ
  let K := conditionalKernel m μ f
  let P := relativeProduct hm μ K
  constructor
  · intro heq
    have hsections : ∀ᵐ ω ∂μ, ∀ᵐ z ∂K ω, q (f ω) = q z :=
      Measure.ae_ae_of_ae_compProd (κ := K.comap id (measurable_id'' hm)) heq
    refine ⟨fun ω => ∫ z, q z ∂K ω, ?_, ?_⟩
    · letI : MeasurableSpace Ω := m
      exact (hq.stronglyMeasurable.integral_kernel (κ := K)).measurable
    · filter_upwards [hsections] with ω hω
      calc
        (∫ z, q z ∂K ω) = ∫ _, q (f ω) ∂K ω := integral_congr_ae (EventuallyEq.symm hω)
        _ = q (f ω) := by simp
  · rintro ⟨r, hr, hrq⟩
    let D : Set (Ω × Z) := {x | r x.1 ≠ q x.2}
    let F : Ω × Z → ℝ≥0∞ := D.indicator 1
    have hD : @MeasurableSet (Ω × Z) (m.prod mZ) D := by
      letI : MeasurableSpace Ω := m
      exact (measurableSet_eq_fun (hr.comp measurable_fst) (hq.comp measurable_snd)).compl
    have hF : @Measurable (Ω × Z) ℝ≥0∞ (m.prod mZ) _ F := by
      letI : MeasurableSpace Ω := m
      exact measurable_const.indicator hD
    have hD₀ : MeasurableSet D := by
      exact (measurableSet_eq_fun ((hr.mono hm le_rfl).comp measurable_fst)
        (hq.comp measurable_snd)).compl
    have htest := lintegral_relativeProduct_conditionalKernel hm hf hF
    have hgraph : (fun ω => F (ω, f ω)) =ᵐ[μ] fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hrq] with ω hω
      exact indicator_of_notMem (show (ω, f ω) ∉ D from fun h => h hω) _
    have hDnull : P D = 0 := by
      calc
        P D = ∫⁻ x, F x ∂P := (lintegral_indicator_one hD₀).symm
        _ = ∫⁻ ω, F (ω, f ω) ∂μ := htest
        _ = 0 := (lintegral_congr_ae hgraph).trans lintegral_zero
    have hright : ∀ᵐ x ∂P, r x.1 = q x.2 := ae_iff.mpr hDnull
    have hfst : P.map Prod.fst = μ := relativeProduct_fst hm μ K
    have hrq' : ∀ᵐ ω ∂P.map Prod.fst, r ω = q (f ω) := hfst.symm ▸ hrq
    have hleft := ae_of_ae_map (measurable_fst.aemeasurable (μ := P)) hrq'
    filter_upwards [hleft, hright] with x hl hrx
    exact hl.symm.trans hrx

/-- Over a standard Borel base, both coordinate projections from the
relative product of the identity preserve the original measure. -/
theorem measurePreserving_relativeProduct_copies [@StandardBorelSpace Ω mΩ] [Nonempty Ω]
    (hm : m ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    let P := relativeProduct hm μ (conditionalKernel m μ id)
    MeasurePreserving (Prod.fst : Ω × Ω → Ω) P μ ∧
      MeasurePreserving (Prod.snd : Ω × Ω → Ω) P μ := by
  letI : MeasurableSpace Ω := mΩ
  refine ⟨⟨measurable_fst, relativeProduct_fst hm μ _⟩, ⟨measurable_snd, ?_⟩⟩
  exact (relativeProduct_conditionalKernel_snd hm
    (measurable_id.aemeasurable (μ := μ))).trans Measure.map_id

/-- With a standard Borel base, the relative product of the identity law
has two copies of the base and separates every scalar that is not measurable
over the conditioning algebra modulo null sets. -/
theorem relativeProduct_copies_ae_eq_iff [@StandardBorelSpace Ω mΩ] [Nonempty Ω]
    (hm : m ≤ mΩ) {q : Ω → ℝ} (hq : Measurable[mΩ] q) :
    (fun x : Ω × Ω => q x.1) =ᵐ[relativeProduct hm μ (conditionalKernel m μ id)]
        (fun x => q x.2) ↔
      ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[μ] q := by
  letI : MeasurableSpace Ω := mΩ
  simpa only [id_eq] using
    relativeProduct_conditionalKernel_ae_eq_iff hm (measurable_id.aemeasurable (μ := μ)) hq

end ConditionalKernelsNondividing
