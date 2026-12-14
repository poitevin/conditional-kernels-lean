import ConditionalKernelsNondividing.ConditionalKernel

/-! The relative product on a larger conditioning σ-algebra. -/

namespace ConditionalKernelsNondividing

open MeasureTheory ProbabilityTheory Set

variable {Ω Z : Type*} {m m' : MeasurableSpace Ω} [mZ : MeasurableSpace Z]

/-- Realize a kernel from a smaller σ-algebra by adjoining its target
coordinate to the larger finite measure space. -/
noncomputable def relativeProduct (hm : m ≤ m')
    (ν : @Measure Ω m') (K : @Kernel Ω Z m mZ) : @Measure (Ω × Z) (m'.prod mZ) :=
  ν.compProd (K.comap id (measurable_id'' hm))

instance (hm : m ≤ m') (ν : @Measure Ω m') [IsFiniteMeasure ν]
    (K : @Kernel Ω Z m mZ) [IsMarkovKernel K] :
    IsFiniteMeasure (relativeProduct hm ν K) := by
  unfold relativeProduct
  infer_instance

/-- The original measure on the larger base is the first marginal. -/
theorem relativeProduct_fst (hm : m ≤ m') (ν : @Measure Ω m') [IsFiniteMeasure ν]
    (K : @Kernel Ω Z m mZ) [IsMarkovKernel K] :
    (relativeProduct hm ν K).fst = ν :=
  Measure.fst_compProd _ _

/-- The relative product agrees with the original joint law on every
rectangle from the smaller conditioning algebra. -/
theorem relativeProduct_apply_prod (hm : m ≤ m') (ν : @Measure Ω m') [IsFiniteMeasure ν]
    (K : @Kernel Ω Z m mZ) [IsMarkovKernel K]
    {c : Set Ω} (hc : MeasurableSet[m] c) {s : Set Z} (hs : MeasurableSet s) :
    relativeProduct hm ν K (c ×ˢ s) = ∫⁻ ω in c, K ω s ∂(ν.trim hm) := by
  letI : MeasurableSpace Ω := m'
  rw [relativeProduct, Measure.compProd_apply_prod (hm c hc) hs,
    setLIntegral_trim hm (K.measurable_coe hs) hc]
  rfl

/-- The second coordinate in the relative product has the prescribed
conditional law over the larger base. -/
theorem condDistrib_relativeProduct [StandardBorelSpace Z] [Nonempty Z]
    (hm : m ≤ m') (ν : @Measure Ω m') [IsFiniteMeasure ν]
    (K : @Kernel Ω Z m mZ) [IsMarkovKernel K] :
    letI : MeasurableSpace Ω := m'
    condDistrib Prod.snd Prod.fst (relativeProduct hm ν K) =ᵐ[ν] (fun ω => K ω) := by
  letI : MeasurableSpace Ω := m'
  let joint := relativeProduct hm ν K
  let K' := K.comap id (measurable_id'' hm)
  have hfst : joint.map Prod.fst = ν := relativeProduct_fst hm ν K
  have hprod : joint.map (fun x : Ω × Z => (x.1, x.2)) = (joint.map Prod.fst).compProd K' := by
    rw [hfst]
    exact Measure.map_id
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := joint) Prod.fst
    measurable_snd.aemeasurable hprod
  rwa [hfst] at h

end ConditionalKernelsNondividing
