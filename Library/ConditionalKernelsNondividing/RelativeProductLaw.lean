import ConditionalKernelsNondividing.KernelProduct
import ConditionalKernelsNondividing.KernelTests

/-! The prescribed law in a relative product persists over the larger first factor. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω Y Z : Type*} {m d : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [mY : MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The first projection pulls a sub-σ-algebra of the base into the
ambient product σ-algebra. -/
theorem comap_fst_le_prod (hd : d ≤ mΩ) :
    d.comap (Prod.fst : Ω × Y → Ω) ≤ mΩ.prod mY :=
  (MeasurableSpace.comap_mono hd).trans measurable_fst.comap_le

/-- A measure-preserving map transports the conditional law when both
the observable and the conditioning σ-algebra are pulled back. -/
theorem conditionalKernel_comp_measurePreserving {ν : Measure Y} [IsFiniteMeasure ν] {π : Y → Ω}
    (hπ : MeasurePreserving π ν μ) (hd : d ≤ mΩ) {F : Ω → Z} (hF : Measurable F) :
    conditionalKernel (d.comap π) ν (F ∘ π) =ᵐ[ν] (fun y => conditionalKernel d μ F (π y)) := by
  let K := conditionalKernel d μ F
  have hπd : @Measurable Y Ω (d.comap π) d π := comap_measurable π
  have hsub : d.comap π ≤ mY := (MeasurableSpace.comap_mono hd).trans hπ.measurable.comap_le
  have hrect {c : Set Y} (hc : MeasurableSet[d.comap π] c)
      {s : Set Z} (hs : MeasurableSet s) :
      ∫⁻ y in c, (K.comap π hπd) y s ∂ν = ν (c ∩ (F ∘ π) ⁻¹' s) := by
    obtain ⟨b, hb, rfl⟩ := hc
    have hb' := hd b hb
    have htest : Measurable[mΩ] (fun ω => K ω s) := (K.measurable_coe hs).mono hd le_rfl
    calc
      _ = ∫⁻ ω in b, K ω s ∂μ := by
        simp_rw [Kernel.comap_apply']
        rw [← setLIntegral_map hb' htest hπ.measurable, hπ.map_eq]
      _ = μ (b ∩ F ⁻¹' s) := setLIntegral_conditionalKernel hd hF.aemeasurable hb hs
      _ = _ := (hπ.measure_preimage (hb'.inter (hF hs)).nullMeasurableSet).symm
  exact (ae_eq_conditionalKernel_of_rectangle hsub (hF.comp hπ.measurable).aemeasurable hrect).symm

/-- Given the pullback of any intermediate base σ-algebra, a measurable
function of the adjoined coordinate has conditional law given by the
pushforward of the original kernel at the first coordinate. -/
theorem conditionalKernel_relativeProduct_comp_snd (hmd : m ≤ d) (hd : d ≤ mΩ)
    (K : @Kernel Ω Y m mY) [IsMarkovKernel K] {F : Y → Z} (hF : Measurable F) :
    let P := relativeProduct (hmd.trans hd) μ K
    conditionalKernel (d.comap (Prod.fst : Ω × Y → Ω)) P (F ∘ Prod.snd) =ᵐ[P]
      fun x => (K.map F) x.1 := by
  dsimp only
  let P := relativeProduct (hmd.trans hd) μ K
  have hπm : @Measurable (Ω × Y) Ω (d.comap Prod.fst) m Prod.fst :=
    (measurable_iff_comap_le).mpr (MeasurableSpace.comap_mono hmd)
  letI : IsMarkovKernel (K.map F) := Kernel.IsMarkovKernel.map K hF
  have hπ : Measurable (Prod.fst : Ω × Y → Ω) := measurable_fst
  have hmap : P.map Prod.fst = μ := relativeProduct_fst (hmd.trans hd) μ K
  have hrect {c : Set (Ω × Y)} (hc : MeasurableSet[d.comap Prod.fst] c)
      {s : Set Z} (hs : MeasurableSet s) :
      ∫⁻ x in c, ((K.map F).comap Prod.fst hπm) x s ∂P = P (c ∩ (F ∘ Prod.snd) ⁻¹' s) := by
    obtain ⟨b, hb, rfl⟩ := hc
    have hb' := hd b hb
    have htest : Measurable[mΩ] (fun ω => K ω (F ⁻¹' s)) :=
      (K.measurable_coe (hF hs)).mono (hmd.trans hd) le_rfl
    calc
      _ = ∫⁻ ω in b, K ω (F ⁻¹' s) ∂μ := by
        simp_rw [Kernel.comap_apply', Kernel.map_apply' K hF _ hs]
        rw [← setLIntegral_map hb' htest hπ, hmap]
      _ = P (b ×ˢ (F ⁻¹' s)) := by
        change _ = relativeProduct (hmd.trans hd) μ K (b ×ˢ (F ⁻¹' s))
        rw [relativeProduct, Measure.compProd_apply_prod hb' (hF hs)]
        rfl
      _ = _ := rfl
  exact (ae_eq_conditionalKernel_of_rectangle (comap_fst_le_prod hd)
    (hF.comp measurable_snd).aemeasurable hrect).symm

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Pushing the conditional law of the identity through a measurable
function gives the conditional law of the function. -/
theorem conditionalKernel_id_map_ae_eq (hm : m ≤ mΩ) {F : Ω → Z} (hF : Measurable F) :
    (fun ω => (conditionalKernel m μ id).map F ω) =ᵐ[μ] conditionalKernel m μ F := by
  letI : IsMarkovKernel ((conditionalKernel m μ id).map F) :=
    Kernel.IsMarkovKernel.map _ hF
  apply ae_eq_conditionalKernel_of_rectangle hm hF.aemeasurable
  intro c hc s hs
  simp_rw [Kernel.map_apply' _ hF _ hs]
  exact setLIntegral_conditionalKernel hm measurable_id.aemeasurable hc (hF hs)

/-- On the relative product of two copies of the ambient space over
`m`, the tuple from the second coordinate retains its original joint
`m`-kernel when conditioned on the first-coordinate pullback of `d`. -/
theorem conditionalKernel_relativeProduct_copies_comp_snd
    (hmd : m ≤ d) (hd : d ≤ mΩ) {F : Ω → Z} (hF : Measurable F) :
    let P := relativeProduct (hmd.trans hd) μ (conditionalKernel m μ id)
    conditionalKernel (d.comap (Prod.fst : Ω × Ω → Ω)) P (F ∘ Prod.snd) =ᵐ[P]
      fun x => conditionalKernel m μ F x.1 := by
  dsimp only
  let P := relativeProduct (hmd.trans hd) μ (conditionalKernel m μ id)
  have h := conditionalKernel_relativeProduct_comp_snd (μ := μ) hmd hd (conditionalKernel m μ id) hF
  have hmarg : P.map Prod.fst = μ := relativeProduct_fst (hmd.trans hd) μ _
  have hmap : (fun ω => (conditionalKernel m μ id).map F ω) =ᵐ[P.map Prod.fst]
      conditionalKernel m μ F := by
    rw [hmarg]
    exact conditionalKernel_id_map_ae_eq (hmd.trans hd) hF
  exact h.trans (ae_of_ae_map measurable_fst.aemeasurable hmap)

end ConditionalKernelsNondividing
