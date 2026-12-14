import ConditionalKernelsNondividing.ConditioningAlgebra
import ConditionalKernelsNondividing.EssentialUnions
import ConditionalKernelsNondividing.KernelTests

/-! Conditioning algebras and conditional laws modulo ambient null events. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}

/-- The σ-algebra of events with representatives in the given conditioning
algebra modulo null events of the ambient measure. -/
@[implicit_reducible] def conditioningWithNullSets (m : MeasurableSpace Ω)
    (μ : @Measure Ω mΩ) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t : Set Ω, MeasurableSet[m] t ∧ s =ᵐ[μ] t
  measurableSet_empty := ⟨∅, MeasurableSet.empty, ae_eq_rfl⟩
  measurableSet_compl _ := by
    rintro ⟨t, ht, heq⟩
    exact ⟨tᶜ, ht.compl, ae_eq_set_compl_compl.mpr heq⟩
  measurableSet_iUnion s hs := by
    choose t ht heq using hs
    refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, ?_⟩
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    change (ω ∈ ⋃ i, s i) = (ω ∈ ⋃ i, t i)
    apply propext
    simp only [mem_iUnion]
    exact exists_congr fun i => Iff.of_eq (hω i)

theorem le_conditioningWithNullSets (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) :
    m ≤ conditioningWithNullSets m μ :=
  fun s hs => ⟨s, hs, ae_eq_rfl⟩

/-- An inclusion modulo ambient null sets extends to the completed algebras. -/
theorem conditioningWithNullSets_le_of_le (h : m₁ ≤ conditioningWithNullSets m₂ μ) :
    conditioningWithNullSets m₁ μ ≤ conditioningWithNullSets m₂ μ := by
  rintro s ⟨t, ht, hst⟩
  obtain ⟨u, hu, htu⟩ := h t ht
  exact ⟨u, hu, hst.trans htu⟩

/-- A smaller almost-everywhere filter retains all measurable representatives. -/
theorem conditioningWithNullSets_le_of_ae_le {ν : @Measure Ω mΩ}
    (m : MeasurableSpace Ω) (h : ae ν ≤ ae μ) :
    conditioningWithNullSets m μ ≤ conditioningWithNullSets m ν := by
  rintro s ⟨t, ht, heq⟩
  exact ⟨t, ht, h heq⟩

/-- Conditioning algebras that agree modulo null sets continue to agree
after restricting to a smaller almost-everywhere filter. -/
theorem conditioningWithNullSets_congr_of_ae_le {ν : @Measure Ω mΩ}
    (hν : ae ν ≤ ae μ) (h : conditioningWithNullSets m₁ μ = conditioningWithNullSets m₂ μ) :
    conditioningWithNullSets m₁ ν = conditioningWithNullSets m₂ ν :=
  le_antisymm
    (conditioningWithNullSets_le_of_le ((le_conditioningWithNullSets m₁ μ).trans
      (h.le.trans (conditioningWithNullSets_le_of_ae_le m₂ hν))))
    (conditioningWithNullSets_le_of_le ((le_conditioningWithNullSets m₂ μ).trans
      (h.symm.le.trans (conditioningWithNullSets_le_of_ae_le m₁ hν))))

/-- Equality of conditioning events modulo ambient null sets gives
equality of the essential order closures. -/
theorem essentialOrderClosure_eq_of_conditioningWithNullSets_eq
    (h : conditioningWithNullSets m₁ μ = conditioningWithNullSets m₂ μ) :
    essentialOrderClosure μ {s | MeasurableSet[m₁] s} =
      essentialOrderClosure μ {s | MeasurableSet[m₂] s} := by
  have hmono {m m' : MeasurableSpace Ω} (hle : m ≤ conditioningWithNullSets m' μ) :
      essentialOrderClosure μ {s | MeasurableSet[m] s} ⊆
        essentialOrderClosure μ {s | MeasurableSet[m'] s} := by
    intro s hs
    apply hs _ ?_ (isEssentialOrderClosed_essentialOrderClosure _)
    intro t ht
    obtain ⟨u, hu, htu⟩ := hle t ht
    exact mem_essentialOrderClosure_of_ae_eq (subset_essentialOrderClosure _ hu) htu
  exact Subset.antisymm
    (hmono ((le_conditioningWithNullSets m₁ μ).trans_eq h))
    (hmono ((le_conditioningWithNullSets m₂ μ).trans_eq h.symm))

/-- Over a finite ambient measure, the conditioning events modulo null
sets are closed under arbitrary essential unions and complements. -/
theorem isEssentialOrderClosed_conditioningWithNullSets [IsFiniteMeasure μ] (hm : m₁ ≤ mΩ) :
    IsEssentialOrderClosed μ {s | MeasurableSet[conditioningWithNullSets m₁ μ] s} := by
  constructor
  · intro s hs
    change MeasurableSet[conditioningWithNullSets m₁ μ] s at hs
    exact hs.compl
  · intro D hD u hu
    exact exists_measurableSet_essentialUnion hm hu fun s => hD s.2

/-- On a finite measurable restriction, taking ambient essential unions
does not change the events of a conditioning σ-algebra modulo null sets. -/
theorem essentialOrderClosure_restrict_iff_conditioningWithNullSets
    (hm : m₁ ≤ mΩ) {s : Set Ω} (hs : MeasurableSet[mΩ] s)
    [IsFiniteMeasure (μ.restrict s)] (u : Set Ω) :
    (∃ t ∈ essentialOrderClosure μ {t | MeasurableSet[m₁] t}, u =ᵐ[μ.restrict s] t) ↔
      MeasurableSet[conditioningWithNullSets m₁ (μ.restrict s)] u := by
  let C := {t | MeasurableSet[conditioningWithNullSets m₁ (μ.restrict s)] t}
  have hbase : {t | MeasurableSet[m₁] t} ⊆ C := le_conditioningWithNullSets m₁ (μ.restrict s)
  have hclosed := isEssentialOrderClosed_conditioningWithNullSets (μ := μ.restrict s) hm
  have hC : IsEssentialOrderClosed μ C :=
    ⟨hclosed.1, fun D hD t ht => hclosed.2 D hD t (ht.restrict hs)⟩
  constructor
  · rintro ⟨t, ht, hut⟩
    obtain ⟨v, hv, htv⟩ := ht C hbase hC
    exact ⟨v, hv, hut.trans htv⟩
  · rintro ⟨t, ht, hst⟩
    exact ⟨t, subset_essentialOrderClosure _ ht, hst⟩

/-- A function with a conditioning-measurable representative is measurable
after adjoining the ambient null events to the conditioning algebra. -/
theorem measurable_conditioningWithNullSets_of_ae_eq {Z : Type*} [MeasurableSpace Z]
    {f g : Ω → Z} (hg : Measurable[m₁] g) (hfg : f =ᵐ[μ] g) :
    Measurable[conditioningWithNullSets m₁ μ] f := by
  intro s hs
  refine ⟨g ⁻¹' s, hg hs, ?_⟩
  filter_upwards [hfg] with x hx
  change (f x ∈ s) = (g x ∈ s)
  rw [hx]

/-- Pullback commutes with the support, exponent and ratio generators. -/
theorem anchorConditioning_comap {Y ι : Type*} (π : Y → Ω)
    (a p : Ω → ℝ) (b : ι → Ω → ℝ) :
    (anchorConditioning a p b).comap π = anchorConditioning (a ∘ π) (p ∘ π) (fun i => b i ∘ π) := by
  unfold anchorConditioning
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_generateFrom, Set.image_singleton, MeasurableSpace.comap_comp]
  rfl

/-- Corresponding anchor generators that agree almost everywhere generate
the same events modulo ambient null sets, one inclusion at a time. -/
theorem anchorConditioning_le_conditioningWithNullSets {ι : Type*}
    {a a' p p' : Ω → ℝ} {b b' : ι → Ω → ℝ}
    (hs : {ω | 0 < a ω} =ᵐ[μ] {ω | 0 < a' ω})
    (hp : ({ω | 0 < a ω}.indicator p) =ᵐ[μ] ({ω | 0 < a' ω}.indicator p'))
    (hb : ∀ i, (fun ω => b i ω / a ω) =ᵐ[μ] fun ω => b' i ω / a' ω) :
    anchorConditioning a p b ≤ conditioningWithNullSets (anchorConditioning a' p' b') μ := by
  apply anchorConditioning_le_iff.mpr
  exact ⟨⟨_, measurableSet_anchorSupport a' p' b', hs⟩,
    measurable_conditioningWithNullSets_of_ae_eq (measurable_anchorExponent a' p' b') hp,
    fun i => measurable_conditioningWithNullSets_of_ae_eq (measurable_anchorRatio a' p' b' i) (hb i)⟩

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  [IsFiniteMeasure μ] {f : Ω → Z}

private theorem conditionalKernel_ae_eq_of_le_conditioningWithNullSets
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (h₂₁ : m₂ ≤ conditioningWithNullSets m₁ μ)
    (hf : AEMeasurable f μ) :
    conditionalKernel m₁ μ f =ᵐ[μ] conditionalKernel m₂ μ f := by
  let K := (conditionalKernel m₁ μ f).comap id (measurable_id'' h₁₂)
  change (fun ω => K ω) =ᵐ[μ] conditionalKernel m₂ μ f
  have hK {c : Set Ω} (hc : MeasurableSet[m₂] c) {s : Set Z} (hs : MeasurableSet s) :
      ∫⁻ ω in c, K ω s ∂μ = μ (c ∩ f ⁻¹' s) := by
    obtain ⟨b, hb, heq⟩ := h₂₁ c hc
    rw [Measure.restrict_congr_set heq]
    change (∫⁻ ω in b, conditionalKernel m₁ μ f ω s ∂μ) = _
    rw [setLIntegral_conditionalKernel (h₁₂.trans h₂) hf hb hs]
    exact (measure_congr (ae_eq_set_inter heq ae_eq_rfl)).symm
  exact ae_eq_conditionalKernel_of_rectangle h₂ hf hK

/-- Conditioning on σ-algebras with the same events modulo ambient null
sets gives almost everywhere equal conditional kernels. -/
theorem conditionalKernel_ae_eq_of_same_aeEvents
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (h₁₂ : m₁ ≤ conditioningWithNullSets m₂ μ)
    (h₂₁ : m₂ ≤ conditioningWithNullSets m₁ μ) (hf : AEMeasurable f μ) :
    conditionalKernel m₁ μ f =ᵐ[μ] conditionalKernel m₂ μ f := by
  have hsup : m₁ ⊔ m₂ ≤ mΩ := sup_le h₁ h₂
  exact (conditionalKernel_ae_eq_of_le_conditioningWithNullSets le_sup_left hsup
    (sup_le (le_conditioningWithNullSets m₁ μ) h₂₁) hf).trans
      (conditionalKernel_ae_eq_of_le_conditioningWithNullSets le_sup_right hsup
        (sup_le h₁₂ (le_conditioningWithNullSets m₂ μ)) hf).symm

/-- Rectangle tests determine a conditional-kernel coefficient even if the
test function is measurable for the conditioning algebra only modulo
ambient null events. -/
theorem ae_eq_conditionalKernel_apply_of_forall_setLIntegral_eq
    (hm : m₁ ≤ mΩ) (hf : AEMeasurable f μ) {s : Set Z} (hs : MeasurableSet s)
    {g : Ω → ℝ≥0∞} (hg : Measurable[mΩ] g) (hg' : Measurable[conditioningWithNullSets m₁ μ] g)
    (htest : ∀ c, MeasurableSet[m₁] c →
      ∫⁻ ω in c, g ω ∂μ = μ (c ∩ f ⁻¹' s)) :
    g =ᵐ[μ] (fun ω => conditionalKernel m₁ μ f ω s) := by
  let m' := m₁ ⊔ (borel ℝ≥0∞).comap g
  have hm' : m' ≤ mΩ := sup_le hm hg.comap_le
  have hnull : m' ≤ conditioningWithNullSets m₁ μ :=
    sup_le (le_conditioningWithNullSets m₁ μ) hg'.comap_le
  have hmeas : Measurable[m'] g := Measurable.of_comap_le le_sup_right
  have hK : Measurable[m'] (fun ω => conditionalKernel m' μ f ω s) :=
    (conditionalKernel m' μ f).measurable_coe hs
  have htest' (c : Set Ω) (hc : MeasurableSet[m'] c) :
      ∫⁻ ω in c, g ω ∂μ = μ (c ∩ f ⁻¹' s) := by
    obtain ⟨b, hb, heq⟩ := hnull c hc
    rw [Measure.restrict_congr_set heq, htest b hb]
    exact (measure_congr (ae_eq_set_inter heq ae_eq_rfl)).symm
  have hcoeff : g =ᵐ[μ] (fun ω => conditionalKernel m' μ f ω s) := by
    apply ae_eq_of_ae_eq_trim (hm := hm')
    letI : MeasurableSpace Ω := m'
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmeas hK
    intro c hc _
    rw [setLIntegral_trim hm' hmeas hc, setLIntegral_trim hm' hK hc, htest' c hc]
    exact (setLIntegral_conditionalKernel hm' hf hc hs).symm
  have hchange := conditionalKernel_ae_eq_of_same_aeEvents hm hm'
    (le_sup_left.trans (le_conditioningWithNullSets m' μ)) hnull hf
  exact hcoeff.trans (hchange.symm.mono fun ω he => congrArg (fun ρ : Measure Z => ρ s) he)

end ConditionalKernelsNondividing
