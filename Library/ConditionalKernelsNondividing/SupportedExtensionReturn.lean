import ConditionalKernelsNondividing.ConditioningTransport
import ConditionalKernelsNondividing.KernelIndependence
import ConditionalKernelsNondividing.StandardNakanoMorphism
import ConditionalKernelsNondividing.SupportedExtension
import ContinuousLogic.Elementary.StrongHomogeneity

/-! Returning a kernel-preserving supported realization along an elementary embedding. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
  ProbabilityTheory Set
open scoped ENNReal MeasureTheory

universe v z z'

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {Names : BallRadius → Type z} {More : BallRadius → Type z'}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
  (a : p.Space μ) (hp : parameters.Compatible p)
  (big : ∀ r, More r → ClosedBall (p.Space μ) r) (inc : ∀ r, Names r → More r)

local notation "small" => fun r name => big r (inc r name)
local notation "H" => parameterConditioning a small
local notation "D" => parameterConditioning a big
local notation "Q" => anchorProductMeasure a (parameterConditioning_le_ambient a small)
local notation "productExponent" => anchorProductExponent p
local notation "M" => standardNakanoStructure parameters p μ hp
local notation "N" => standardNakanoStructure parameters productExponent Q hp

local instance isFiniteMeasure_anchorWeight_forSupportedReturn
    {Z : Type*} [MeasurableSpace Z] {r : Exponent Z} {ρ : Measure Z} (f : r.Space ρ) :
    IsFiniteMeasure (anchorMeasure ρ r f.1) := isFiniteMeasure_anchorMeasure f.property

/-- The relative-product realization has the desired type and support.
Its kernel over the actual larger parameters equals the original tuple's
kernel over the smaller parameters, both interpreted via the base copy. -/
theorem exists_supportedExtension_over_imageParameters_of_models
    (ha : 0 ≤ a)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : (Structure.toPrestructure M).Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N),
      ∃ α : Exponent.Space productExponent Q, 0 ≤ α ∧
        (∀ (r : BallRadius) (x : ClosedBall (p.Space μ) r), x.1 = a → (base r x).1 = α) ∧
        ∃ w : (Structure.toPrestructure N).Assignment Γ, (∀ i, (w i).1 ∈ principalBand α) ∧
          CompleteTypeSpace.typeOfElementaryExtension (parameter := small) base w =
            CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
          conditionalKernel (parameterConditioning α (fun r b => base r (big r b)))
              (anchorMeasure Q productExponent α.1) (anchoredRatios α (fun i => (w i).1)) =ᵐ[anchorMeasure Q productExponent α.1]
            conditionalKernel (parameterConditioning α (fun r b => base r (small r b)))
              (anchorMeasure Q productExponent α.1) (anchoredRatios α (fun i => (base (Γ i) (u i)).1)) := by
  let b (i : Σ r, Names r) := (small i.1 i.2).1
  let c (i : Σ r, More r) := (big i.1 i.2).1
  let j (i : Σ r, Names r) : Σ r, More r := ⟨i.1, inc i.1 i.2⟩
  have hHd : H ≤ D := anchorConditioning_le_of_family j (fun _ => rfl)
  have hm := parameterConditioning_le_ambient a small
  have hpm := exists_measurable_anchorExponent_ae a ha (fun i ω => (b i).1 ω)
  obtain ⟨B, L, hmod, hAnchor, hagree, hsupport, hproj, _, hlaw⟩ :=
    exists_anchoredRelativeProduct_copies.{v, z'} a hm hHd
      (parameterConditioning_le_ambient a big) ha hpm
  have hq : parameters.Compatible (anchorProductExponent p) := hp
  let eB := standardNakanoEmbedding hp hq B (fun f => (hmod f).1)
  let eL := standardNakanoEmbedding hp hq L (fun f => (hmod f).2)
  let base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N) := ⟨eB, hqe.isElementary hM hN eB⟩
  let fresh : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N) := ⟨eL, hqe.isElementary hM hN eL⟩
  let α := L a
  let V : Fin n → p.Space μ := fun i => (u i).1
  refine ⟨base, α, nakanoIsometry_map_nonneg (J := L) ha, ?_, fresh.toEmbedding.mapAssignment u,
    fun i => hsupport (u i).1 (hu i), ?_, ?_⟩
  · intro r x hx
    change B x.1 = L a
    rw [hx, hAnchor]
  · have hnames : (fun r k => base r (small r k)) = fun r k => fresh r (small r k) := by
      funext r k
      exact Subtype.ext (hagree (small r k).1
        ⟨_, measurable_anchorRatio a.1 p (fun i ω => (b i).1 ω) ⟨r, k⟩, ae_eq_rfl⟩)
    apply Subtype.ext
    change realizedCompleteTypeProfile (Structure.toPrestructure N) (fun r k => base r (small r k))
      (fresh.toEmbedding.mapAssignment u) = realizedCompleteTypeProfile (Structure.toPrestructure M) small u
    rw [hnames]
    exact congrArg Subtype.val
      (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment (parameter := small) fresh u)
  · let weight := anchorMeasure Q productExponent α.1
    let KB := conditionalKernel (anchorConditioning α.1 productExponent (fun i x => (B (c i)).1 x))
      weight (anchoredRatios α (L ∘ V))
    let KA := conditionalKernel (anchorConditioning α.1 productExponent (fun i x => (B (b i)).1 x))
      weight (anchoredRatios α (B ∘ V))
    change (fun x => KB x) =ᵐ[weight] fun x => KA x
    symm
    apply conditionalKernel_ae_eq_of_ae_eq_apply (anchorConditioning_le_of_family j (fun _ => rfl))
      (anchorConditioning_le_ambient α.1.measurable (productExponent).measurable_toFun
        (fun i => (B (c i)).1.measurable)) (measurable_anchoredRatios α (L ∘ V)).aemeasurable
    intro s hs
    obtain ⟨f, _, _, hsource, himage⟩ :=
      exists_conditionalKernel_coefficient_transport B a ha (fun f => (hmod f).1) b V hs
    let represents (e : Exponent.Space productExponent Q) : Prop :=
      (fun x => (B f).1 x / e.1 x) =ᵐ[anchorMeasure Q productExponent e.1]
        fun x => (conditionalKernel (anchorConditioning e.1 productExponent (fun i y => (B (b i)).1 y))
          (anchorMeasure Q productExponent e.1) (anchoredRatios e (B ∘ V)) x s).toReal
    have himage' : (fun x => (B f).1 x / α.1 x) =ᵐ[weight] fun x => (KA x s).toReal :=
      (congrArg represents hAnchor).mp himage
    have hlaw' := hlaw c hHd V
    have hsrc' := hproj.1.quasiMeasurePreserving.ae_eq_comp hsource
    have hreturn : (fun x => (B f).1 x / α.1 x) =ᵐ[weight] fun x => (KB x s).toReal :=
      (hproj.2 f).trans (hsrc'.trans (hlaw'.symm.mono fun _ hx =>
        congrArg (fun ρ : Measure (Fin n → ℝ) => (ρ s).toReal) hx))
    have hresult := himage'.symm.trans hreturn
    exact hresult.mono fun x hx =>
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hx

/-- The relative-product realization over a finite base has the
prescribed kernel over the actual larger family of image parameters. -/
theorem exists_supportedExtension_over_imageParameters [IsFiniteMeasure μ]
    (ha : 0 ≤ a) (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : (Structure.toPrestructure M).Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N),
      ∃ α : Exponent.Space productExponent Q, 0 ≤ α ∧
        (∀ (r : BallRadius) (x : ClosedBall (p.Space μ) r), x.1 = a → (base r x).1 = α) ∧
        ∃ w : (Structure.toPrestructure N).Assignment Γ, (∀ i, (w i).1 ∈ principalBand α) ∧
          CompleteTypeSpace.typeOfElementaryExtension (parameter := small) base w =
            CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
          conditionalKernel (parameterConditioning α (fun r b => base r (big r b)))
              (anchorMeasure Q productExponent α.1) (anchoredRatios α (fun i => (w i).1)) =ᵐ[anchorMeasure Q productExponent α.1]
            conditionalKernel (parameterConditioning α (fun r b => base r (small r b)))
              (anchorMeasure Q productExponent α.1) (anchoredRatios α (fun i => (base (Γ i) (u i)).1)) := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models a
    (parameterConditioning_le_ambient a small) hp hμ hinterval hessential
  exact exists_supportedExtension_over_imageParameters_of_models a hp big inc ha hM hN hqe u hu

/-- The image-parameter version of supported extension over a strictly
localizable standard Borel base. -/
theorem exists_supportedExtension_over_imageParameters_of_strictLocalization
    (localization : Axioms2.StrictLocalization μ)
    (ha : 0 ≤ a) (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : (Structure.toPrestructure M).Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N),
      ∃ α : Exponent.Space productExponent Q, 0 ≤ α ∧
        (∀ (r : BallRadius) (x : ClosedBall (p.Space μ) r), x.1 = a → (base r x).1 = α) ∧
        ∃ w : (Structure.toPrestructure N).Assignment Γ, (∀ i, (w i).1 ∈ principalBand α) ∧
          CompleteTypeSpace.typeOfElementaryExtension (parameter := small) base w =
            CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
          conditionalKernel (parameterConditioning α (fun r b => base r (big r b)))
              (anchorMeasure Q productExponent α.1) (anchoredRatios α (fun i => (w i).1)) =ᵐ[anchorMeasure Q productExponent α.1]
            conditionalKernel (parameterConditioning α (fun r b => base r (small r b)))
              (anchorMeasure Q productExponent α.1) (anchoredRatios α (fun i => (base (Γ i) (u i)).1)) := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models_of_strictLocalization a
    (parameterConditioning_le_ambient a small) hp localization hμ hinterval hessential
  exact exists_supportedExtension_over_imageParameters_of_models a hp big inc ha hM hN hqe u hu

variable {Y : Type v} [mY : MeasurableSpace Y] {t : Exponent Y} {ν : Measure Y}
  (ht : parameters.Compatible t)

local notation "P" => standardNakanoStructure parameters t ν ht

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- Lift a supported realization through saturation while fixing the
included base. Its type and kernel follow the resulting elementary
embedding of the intermediate concrete model. -/
theorem exists_returnEmbedding_of_supportedExtension
    (inclusion : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure P))
    {Z : Type v} [MeasurableSpace Z] {r : Exponent Z} {ρ : Measure Z}
    (hr : parameters.Compatible r)
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure P) κ)
    (hsmall : Cardinal.mk (Σ s, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (standardNakanoStructure parameters r ρ hr).toPrestructure s) < κ)
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra)
    (u : (Structure.toPrestructure M).Assignment Γ)
    (base : ElementaryEmbedding (Structure.toPrestructure M)
      (standardNakanoStructure parameters r ρ hr).toPrestructure)
    (α : r.Space ρ) (hα : 0 ≤ α) (haBase : (base ra anchor).1 = α)
    (w : (standardNakanoStructure parameters r ρ hr).toPrestructure.Assignment Γ)
    (hw : ∀ i, (w i).1 ∈ principalBand α)
    (htype : CompleteTypeSpace.typeOfElementaryExtension (parameter := small) base w =
      CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u)
    (hK : conditionalKernel (parameterConditioning α (fun s b => base s (big s b)))
        (anchorMeasure ρ r α.1) (anchoredRatios α (fun i => (w i).1)) =ᵐ[anchorMeasure ρ r α.1]
      conditionalKernel (parameterConditioning α (fun s b => base s (small s b)))
        (anchorMeasure ρ r α.1) (anchoredRatios α (fun i => (base (Γ i) (u i)).1))) :
    ∃ returnMap : ElementaryEmbedding (standardNakanoStructure parameters r ρ hr).toPrestructure
        (Structure.toPrestructure P),
      (∀ s x, returnMap s (base s x) = inclusion s x) ∧
      let result := returnMap.toEmbedding.mapAssignment w
      let β := (inclusion ra anchor).1
      (∀ i, (result i).1 ∈ principalBand β) ∧
      CompleteTypeSpace.typeOfElementaryExtension (parameter := small) inclusion result =
        CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
      conditionalKernel (parameterConditioning β (fun s b => inclusion s (big s b)))
          (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (result i).1)) =ᵐ[anchorMeasure ν t β.1]
        conditionalKernel (parameterConditioning β (fun s b => inclusion s (small s b)))
          (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (inclusion (Γ i) (u i)).1)) := by
  have hsame : ParameterInterpretationsHaveSameType (standardNakanoStructure parameters r ρ hr).toPrestructure (Structure.toPrestructure P)
      (fun r (x : ClosedBall (p.Space μ) r) => base r x) (fun r x => inclusion r x) := by
    intro k Δ φ names
    exact (base.map_formula φ names).symm.trans (inclusion.map_formula φ names)
  obtain ⟨returnMap, hagree⟩ := CarrierSubsetPartialMap.exists_elementaryEmbedding_of_parameterSameType
    hsat hsmall (fun r (x : ClosedBall (p.Space μ) r) => base r x) (fun r x => inclusion r x) hsame
  let J := latticeIsometryOfStandardNakanoEmbedding (p := r) (q := t)
    (μ := ρ) (ν := ν) returnMap.toEmbedding
  have hJ (s : BallRadius) (x : ClosedBall (r.Space ρ) s) :
      J x.1 = (returnMap s x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := r) (q := t)
      (μ := ρ) (ν := ν) returnMap.toEmbedding s x
  have hmod := modular_latticeIsometryOfStandardNakanoEmbedding (p := r) (q := t)
    (μ := ρ) (ν := ν) returnMap.toEmbedding
  have hJa : J α = (inclusion ra anchor).1 := by
    rw [← haBase, hJ, hagree]
  refine ⟨returnMap, hagree, ?_, ?_, ?_⟩
  · intro i
    change (returnMap (Γ i) (w i)).1 ∈ principalBand (inclusion ra anchor).1
    rw [← hJ, ← hJa]
    exact map_mem_principalBand J hα (hw i)
  · have hparams : (fun r name => returnMap r (base r (small r name))) =
        (fun r name => inclusion r (small r name)) := by
      funext r name
      exact hagree r (small r name)
    have hprofile := congrArg Subtype.val
      (CompleteTypeSpace.typeOfElementaryExtension_comp_mapAssignment
        (parameter := small) base returnMap w)
    change realizedCompleteTypeProfile (Structure.toPrestructure P)
      (fun r name => returnMap r (base r (small r name))) (returnMap.toEmbedding.mapAssignment w) = _ at hprofile
    rw [hparams] at hprofile
    exact Subtype.ext (hprofile.trans (congrArg Subtype.val htype))
  · let b (i : Σ r, Names r) := (base i.1 (small i.1 i.2)).1
    let c (i : Σ r, More r) := (base i.1 (big i.1 i.2)).1
    let j (i : Σ r, Names r) : Σ r, More r := ⟨i.1, inc i.1 i.2⟩
    let U : Fin n → r.Space ρ := fun i => (base (Γ i) (u i)).1
    let W : Fin n → r.Space ρ := fun i => (w i).1
    let kernelEq (e : t.Space ν) (b' : (Σ r, Names r) → t.Space ν) (c' : (Σ r, More r) → t.Space ν)
        (u' w' : Fin n → t.Space ν) : Prop :=
      conditionalKernel (anchorConditioning e.1 t (fun i x => (c' i).1 x))
          (anchorMeasure ν t e.1) (anchoredRatios e w') =ᵐ[anchorMeasure ν t e.1]
        conditionalKernel (anchorConditioning e.1 t (fun i x => (b' i).1 x))
          (anchorMeasure ν t e.1) (anchoredRatios e u')
    have hK' : kernelEq (J α) (J ∘ b) (J ∘ c) (J ∘ U) (J ∘ W) :=
      (conditionalKernel_ae_eq_transport J α hα hmod b c j (fun _ => rfl) U W hK.symm).symm
    have hb : J ∘ b = fun (i : Σ r, Names r) => (inclusion i.1 (small i.1 i.2)).1 := by
      funext i
      change J (base i.1 (small i.1 i.2)).1 = _
      rw [hJ, hagree]
    have hc : J ∘ c = fun (i : Σ r, More r) => (inclusion i.1 (big i.1 i.2)).1 := by
      funext i
      change J (base i.1 (big i.1 i.2)).1 = _
      rw [hJ, hagree]
    have hU : J ∘ U = fun i => (inclusion (Γ i) (u i)).1 := by
      funext i
      change J (base (Γ i) (u i)).1 = _
      rw [hJ, hagree]
    have hW : J ∘ W = fun i => (returnMap (Γ i) (w i)).1 := funext fun i => hJ (Γ i) (w i)
    rw [hJa, hb, hc, hU, hW] at hK'
    exact hK'

/-- A saturated concrete Nakano presentation admits a return embedding
that agrees with the chosen elementary inclusion on the entire base model.
The returned tuple is supported on the original anchor and has its
prescribed smaller-base kernel even over the larger named family. -/
theorem exists_supportedExtension_in_saturatedModel_of_models
    (inclusion : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure P))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure P) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure N) r) < κ)
    (ha : 0 ≤ a)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : (Structure.toPrestructure M).Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ (base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N))
      (returnMap : ElementaryEmbedding (Structure.toPrestructure N) (Structure.toPrestructure P)),
      (∀ r x, returnMap r (base r x) = inclusion r x) ∧
      ∃ w : (Structure.toPrestructure N).Assignment Γ,
        let result := returnMap.toEmbedding.mapAssignment w
        let β := (inclusion ra anchor).1
        (∀ i, (result i).1 ∈ principalBand β) ∧
        CompleteTypeSpace.typeOfElementaryExtension (parameter := small) inclusion result =
          CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
        conditionalKernel (parameterConditioning β (fun r b => inclusion r (big r b)))
            (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (result i).1)) =ᵐ[anchorMeasure ν t β.1]
          conditionalKernel (parameterConditioning β (fun r b => inclusion r (small r b)))
            (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (inclusion (Γ i) (u i)).1)) := by
  obtain ⟨base, α, hα, haBase, w, hw, htype, hK⟩ :=
    exists_supportedExtension_over_imageParameters_of_models a hp big inc ha hM hN hqe u hu
  obtain ⟨returnMap, hagree, hresult⟩ :=
    exists_returnEmbedding_of_supportedExtension hp big inc ht inclusion
      (r := productExponent) (ρ := Q) hp hsat hsmall
      anchor u base α hα (haBase ra anchor haBall) w hw htype hK
  exact ⟨base, returnMap, hagree, w, hresult⟩

/-- Return the supported extension over a finite base into the saturated
target, preserving the prescribed type and joint conditional kernel. -/
theorem exists_supportedExtension_in_saturatedModel [IsFiniteMeasure μ]
    (inclusion : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure P))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure P) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure N) r) < κ)
    (ha : 0 ≤ a) (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : (Structure.toPrestructure M).Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ (base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N))
      (returnMap : ElementaryEmbedding (Structure.toPrestructure N) (Structure.toPrestructure P)),
      (∀ r x, returnMap r (base r x) = inclusion r x) ∧
      ∃ w : (Structure.toPrestructure N).Assignment Γ,
        let result := returnMap.toEmbedding.mapAssignment w
        let β := (inclusion ra anchor).1
        (∀ i, (result i).1 ∈ principalBand β) ∧
        CompleteTypeSpace.typeOfElementaryExtension (parameter := small) inclusion result =
          CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
        conditionalKernel (parameterConditioning β (fun r b => inclusion r (big r b)))
            (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (result i).1)) =ᵐ[anchorMeasure ν t β.1]
          conditionalKernel (parameterConditioning β (fun r b => inclusion r (small r b)))
            (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (inclusion (Γ i) (u i)).1)) := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models a
    (parameterConditioning_le_ambient a small) hp hμ hinterval hessential
  exact exists_supportedExtension_in_saturatedModel_of_models a hp big inc ht inclusion
    hsat hsmall ha hM hN hqe anchor haBall u hu

/-- Return a supported extension over a strictly localizable standard
Borel base while fixing the original inclusion on the entire base. -/
theorem exists_supportedExtension_in_saturatedModel_of_strictLocalization
    (localization : Axioms2.StrictLocalization μ)
    (inclusion : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure P))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Structure.toPrestructure P) κ)
    (hsmall : Cardinal.mk (Σ r, ElementaryEmbedding.LiftedSourceNames.{0, 0, 0, v, v}
      (Structure.toPrestructure N) r) < κ)
    (ha : 0 ≤ a) (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    {ra : BallRadius} (anchor : ClosedBall (p.Space μ) ra) (haBall : anchor.1 = a)
    (u : (Structure.toPrestructure M).Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ (base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N))
      (returnMap : ElementaryEmbedding (Structure.toPrestructure N) (Structure.toPrestructure P)),
      (∀ r x, returnMap r (base r x) = inclusion r x) ∧
      ∃ w : (Structure.toPrestructure N).Assignment Γ,
        let result := returnMap.toEmbedding.mapAssignment w
        let β := (inclusion ra anchor).1
        (∀ i, (result i).1 ∈ principalBand β) ∧
        CompleteTypeSpace.typeOfElementaryExtension (parameter := small) inclusion result =
          CompleteTypeSpace.realizedType (Structure.toPrestructure M) small u ∧
        conditionalKernel (parameterConditioning β (fun r b => inclusion r (big r b)))
            (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (result i).1)) =ᵐ[anchorMeasure ν t β.1]
          conditionalKernel (parameterConditioning β (fun r b => inclusion r (small r b)))
            (anchorMeasure ν t β.1) (anchoredRatios β (fun i => (inclusion (Γ i) (u i)).1)) := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models_of_strictLocalization a
    (parameterConditioning_le_ambient a small) hp localization hμ hinterval hessential
  exact exists_supportedExtension_in_saturatedModel_of_models a hp big inc ht inclusion
    hsat hsmall ha hM hN hqe anchor haBall u hu

/-- A returned tuple with the prescribed smaller-base kernel is
conditionally independent of the larger family over the smaller one.
This event factorization uses the weight of the returned anchor. -/
theorem supportedExtension_condExp_inter
    (β : t.Space ν) (large : ∀ r, More r → ClosedBall (t.Space ν) r)
    (inc : ∀ r, Names r → More r) (u w : Fin n → t.Space ν)
    (hK : let smallAlg := parameterConditioning β (fun r x => large r (inc r x))
          letI : MeasurableSpace Y := mY
          let largeAlg := parameterConditioning β large
          letI : MeasurableSpace Y := mY
          let ρ := anchorMeasure ν t β.1
          conditionalKernel largeAlg ρ (anchoredRatios β w) =ᵐ[ρ]
            conditionalKernel smallAlg ρ (anchoredRatios β u)) :
    let smallAlg := parameterConditioning β (fun r x => large r (inc r x))
    letI : MeasurableSpace Y := mY
    let largeAlg := parameterConditioning β large
    letI : MeasurableSpace Y := mY
    let ρ := anchorMeasure ν t β.1
    ∀ c d, MeasurableSet[smallAlg ⊔ (inferInstance : MeasurableSpace (Fin n → ℝ)).comap
      (anchoredRatios β w)] c → MeasurableSet[largeAlg] d →
      ρ⟦c ∩ d | smallAlg⟧ =ᵐ[ρ] ρ⟦c | smallAlg⟧ * ρ⟦d | smallAlg⟧ := by
  dsimp only at hK ⊢
  let j (i : Σ r, Names r) : Σ r, More r := ⟨i.1, inc i.1 i.2⟩
  have hHD : parameterConditioning β (fun r x => large r (inc r x)) ≤ parameterConditioning β large :=
    anchorConditioning_le_of_family j (fun _ => rfl)
  have hD := parameterConditioning_le_ambient β large
  have hw := measurable_anchoredRatios β w
  have hKH := conditionalKernel_ae_eq_of_larger_ae_eq hHD hD hw.aemeasurable hK
  exact (conditionalKernel_ae_eq_iff_condExp_inter hHD hD hw).mp (hK.trans hKH.symm)

end ConditionalKernelsNondividing
