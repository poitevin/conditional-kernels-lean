import ConditionalKernelsNondividing.AnchoredExtensionConditioning
import ConditionalKernelsNondividing.GeneratedKernelTypes
import ConditionalKernelsNondividing.KernelIndependence
import ConditionalKernelsNondividing.SampledAnchorExtension
import ConditionalKernelsNondividing.TypeComparison
import ContinuousLogic.Types.DefinableRepresentation

/-! The supported type realized by the sampled anchor extension. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

universe v z z'

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {Names : BallRadius → Type z} {More : BallRadius → Type z'}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
  (a : p.Space μ) (hp : parameters.Compatible p)
  (large : ∀ r, More r → ClosedBall (p.Space μ) r) (inc : ∀ r, Names r → More r)

local notation "small" => fun r name => large r (inc r name)
local notation "M" => standardNakanoStructure parameters p μ hp
local notation "H" => parameterConditioning a small
local notation "hm" => parameterConditioning_le_ambient a small
local notation "extensionExp" => anchorExtensionExponent p (Fin n → ℝ)

local instance finiteAnchorWeight {X : Type*} [MeasurableSpace X]
    {q : Exponent X} {ν : Measure X} (f : q.Space ν) :
    IsFiniteMeasure (anchorMeasure ν q f.1) := isFiniteMeasure_anchorMeasure f.property

set_option maxHeartbeats 1200000 in
/-- A supported tuple can be sampled in an elementary extension of an
arbitrary strictly localizable presentation. Its joint kernel over the
actual larger image parameters is the original smaller-base kernel,
and its type over the smaller image parameters is the original type. -/
theorem exists_sampledSupportedExtension
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (ha : 0 ≤ a)
    (u : (M).toPrestructure.Assignment Γ) (hu : ∀ i, (u i).1 ∈ principalBand a) :
    let sample := anchorSamplingMeasure a hm (fun i => (u i).1)
    let Q := anchorExtensionMeasure a sample
    let N := standardNakanoStructure parameters extensionExp Q hp
    ∃ base : ElementaryEmbedding (M).toPrestructure N.toPrestructure,
      ∃ α : Exponent.Space extensionExp Q, 0 ≤ α ∧
        (∀ r (x : ClosedBall (p.Space μ) r), x.1 = a → (base r x).1 = α) ∧
        ∃ w : N.toPrestructure.Assignment Γ, (∀ i, (w i).1 ∈ principalBand α) ∧
          CompleteTypeSpace.typeOfElementaryExtension (parameter := small) base w =
            CompleteTypeSpace.realizedType (M).toPrestructure small u ∧
          concreteAnchoredKernel (parameterConditioning α (fun r b => base r (large r b))) α w
            =ᵐ[anchorMeasure Q extensionExp α.1]
          concreteAnchoredKernel (parameterConditioning α (fun r b => base r (small r b))) α
            (base.toEmbedding.mapAssignment u) := by
  dsimp only
  let U : Fin n → p.Space μ := fun i => (u i).1
  let sample := anchorSamplingMeasure a hm U
  let Q := anchorExtensionMeasure a sample
  let N := standardNakanoStructure parameters extensionExp Q hp
  let τ : Sigma (AnchorExtensionFiber.{v,0} Ω (Fin n → ℝ)) → Ω := anchorExtensionFirstBase
  let hfst := measurePreserving_fst_anchorSampling a hm U
  let J := anchorExtensionFirstCopy a sample hfst ha
  let α := J a
  let ν := anchorMeasure Q extensionExp α.1
  letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
  let base := anchorSamplingElementaryEmbedding a hm U hp localization hμ hinterval hessential hqe ha
  let b (i : Σ r, Names r) := (small i.1 i.2).1
  let c (i : Σ r, More r) := (large i.1 i.2).1
  have hHD := parameterConditioning_le_of_family a small large inc (fun _ _ => rfl)
  have hD := parameterConditioning_le_ambient a large
  have hpExp := exists_measurable_anchorExponent_ae a ha (fun i x => (b i).1 x)
  obtain ⟨w, hnorm, hsupp, hlaw⟩ :=
    exists_anchoredSampleExtension a hm U hHD hD ha hpExp hu
  let z : N.toPrestructure.Assignment Γ := fun i =>
    ⟨w i, (hnorm i).le.trans (u i).2⟩
  let uImage := base.toEmbedding.mapAssignment u
  let smallImage := fun r k => base r (small r k)
  let largeImage := fun r k => base r (large r k)
  let F := anchoredRatios α w
  let G := anchoredRatios α (J ∘ U)
  have lawW : conditionalKernel (parameterConditioning α largeImage) ν F =ᵐ[ν]
      fun x => conditionalKernel H (anchorMeasure μ p a.1) (anchoredRatios a U) (τ x) :=
    (conditionalKernel_anchorExtensionFirstCopy a sample hfst ha c
      (measurable_anchoredRatios α w)).trans hlaw
  have hproj := anchorExtensionFirstCopy_weight_ratio a sample hfst ha
  have hratios : G =ᵐ[ν] (anchoredRatios a U) ∘ τ := by
    filter_upwards [ae_all_iff.mpr fun i : Fin n => hproj.2 (U i)] with x hx
    exact funext hx
  have lawU : conditionalKernel (parameterConditioning α smallImage) ν G =ᵐ[ν]
      fun x => conditionalKernel H (anchorMeasure μ p a.1) (anchoredRatios a U) (τ x) := by
    refine (conditionalKernel_anchorExtensionFirstCopy a sample hfst ha b
      (measurable_anchoredRatios α (J ∘ U))).trans ?_
    rw [conditionalKernel_congr_ae hratios]
    exact conditionalKernel_comp_measurePreserving hproj.1 hm (measurable_anchoredRatios a U)
  have hKernel : conditionalKernel (parameterConditioning α largeImage) ν F =ᵐ[ν]
      conditionalKernel (parameterConditioning α smallImage) ν G := lawW.trans lawU.symm
  have hsmallKernel := conditionalKernel_ae_eq_of_larger_ae_eq
    (parameterConditioning_le_of_family α smallImage largeImage inc (fun _ _ => rfl))
    (parameterConditioning_le_ambient α largeImage) (measurable_anchoredRatios α w).aemeasurable hKernel
  have hα : 0 ≤ α := nakanoIsometry_map_nonneg (J := J) ha
  refine ⟨base, α, hα, fun r x hx => congrArg J hx, z, hsupp, ?_, hKernel⟩
  have hN := (base.models_iff (Axioms2.theory parameters interval)).mp
    (Axioms2.strictlyLocalizable_standard_models parameters p μ hp
      localization interval hμ hinterval hessential)
  have hvanish (x : N.toPrestructure.Assignment Γ) (hx : ∀ i, (x i).1 ∈ principalBand α) :
      ∀ᵐ ω ∂Q, α.1 ω = 0 → assignmentValues x ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun i : Fin n => mem_principalBand_iff_ae_vanishes.mp (hx i)]
      with ω hω hz
    exact funext fun i => hω i hz
  have hcompat : parameters.Compatible extensionExp := hp
  have hQF := quantifierFreeRestriction_eq_of_generatedKernel_ae_eq (p := extensionExp) (μ := Q)
    hcompat α (ae_nonneg_of_nakano_nonneg hα) smallImage (u := z) (v := uImage)
    (hvanish z hsupp) (hvanish uImage (fun i => map_mem_principalBand J ha (hu i))) hsmallKernel
  have htype := completeProfile_eq_of_quantifierFreeRestriction_eq hqe hN hN hQF
  apply Subtype.ext
  change realizedCompleteTypeProfile N.toPrestructure smallImage z =
    realizedCompleteTypeProfile (M).toPrestructure small u
  have hmap := congrArg Subtype.val (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment
    (parameter := fun r (name : Names r) => large r (inc r name)) base u)
  change realizedCompleteTypeProfile N.toPrestructure smallImage uImage =
    realizedCompleteTypeProfile (M).toPrestructure small u at hmap
  exact htype.trans hmap

end

end ConditionalKernelsNondividing
