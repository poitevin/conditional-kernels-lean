import ConditionalKernelsNondividing.AnchoredProductLaw
import ConditionalKernelsNondividing.AnchoredRelativeProductModel
import ConditionalKernelsNondividing.GeneratedKernelTypes
import ContinuousLogic.Types.DefinableRepresentation

/-! The supported realization inside the concrete elementary relative product. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe v z

variable {Ω : Type v} {d : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] [Nonempty Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {Names : BallRadius → Type z} {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
  (a : p.Space μ) (hparameters : parameters.Compatible p)
  (param : ∀ r, Names r → ClosedBall (p.Space μ) r)

local notation "H" => parameterConditioning a param
local notation "Q" => anchorProductMeasure a (parameterConditioning_le_ambient a param)
local notation "q" => anchorProductExponent p
local notation "M" => standardNakanoStructure parameters p μ hparameters
local notation "N" => standardNakanoStructure parameters q Q hparameters

local instance isFiniteMeasure_anchorWeight_forSupportedExtension :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

/-- With uniform quantifier elimination, the glued relative product is
an elementary extension via the first copy. The second-copy image of a
supported tuple realizes its original type over the named parameters and
its original joint kernel over the larger first-copy conditioning algebra. -/
private theorem exists_supportedExtension_in_anchorProduct_of_models
    (hHd : H ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hM : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure M))
    (hN : Theory.Models (Axioms2.theory parameters interval) (Structure.toPrestructure N))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ base fresh : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N),
      ∃ α : (anchorProductExponent p).Space Q,
        (∀ r (anchor : ClosedBall (p.Space μ) r), anchor.1 = a →
          (base r anchor).1 = α ∧ (fresh r anchor).1 = α) ∧
        (let w := fresh.toEmbedding.mapAssignment u
         (∀ i, (w i).1 ∈ principalBand α) ∧
         CompleteTypeSpace.typeOfElementaryExtension (parameter := param) base w =
           CompleteTypeSpace.realizedType (Structure.toPrestructure M) param u ∧
         let ν := anchorMeasure Q q α.1
         letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
         conditionalKernel (d.comap anchorProductFirstBase) ν (anchoredRatios α (fun i => (w i).1)) =ᵐ[ν]
           fun x => conditionalKernel H (anchorMeasure μ p a.1) (anchoredRatios a (fun i => (u i).1))
             (anchorProductFirstBase x)) := by
  let b (i : Σ r, Names r) (ω : Ω) := (param i.1 i.2).1.1 ω
  have hm := parameterConditioning_le_ambient a param
  have hp := exists_measurable_anchorExponent_ae a ha b
  obtain ⟨B, L, hmod, hAnchor, hagree, hsupport, hlaw⟩ :=
    exists_anchoredRelativeProduct_kernelExtension a hm hHd hd ha hp
  have htarget : parameters.Compatible q := hparameters
  let eB := standardNakanoEmbedding hparameters htarget B (fun f => (hmod f).1)
  let eL := standardNakanoEmbedding hparameters htarget L (fun f => (hmod f).2)
  let base : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N) :=
    ⟨eB, hqe.isElementary hM hN eB⟩
  let fresh : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N) :=
    ⟨eL, hqe.isElementary hM hN eL⟩
  refine ⟨base, fresh, L a, ?_, ?_, ?_, ?_⟩
  · intro r anchor hanchor
    change B anchor.1 = L a ∧ L anchor.1 = L a
    rw [hanchor, hAnchor]
    exact ⟨rfl, rfl⟩
  · exact fun i => hsupport (u i).1 (hu i)
  · have hnames : (fun r b => base r (param r b)) = fun r b => fresh r (param r b) := by
      funext r name
      exact Subtype.ext (hagree (param r name).1
        ⟨_, measurable_anchorRatio a.1 p b ⟨r, name⟩, ae_eq_rfl⟩)
    apply Subtype.ext
    change realizedCompleteTypeProfile (Structure.toPrestructure N) (fun r b => base r (param r b))
      (fresh.toEmbedding.mapAssignment u) = realizedCompleteTypeProfile (Structure.toPrestructure M) param u
    rw [hnames]
    exact congrArg Subtype.val
      (CompleteTypeSpace.typeOfElementaryExtension_mapAssignment (parameter := param) fresh u)
  · exact hlaw (fun i => (u i).1)

/-- In the finite canonical presentation, the anchored relative product
realizes the supported type and its prescribed conditional kernel. -/
theorem exists_supportedExtension_in_anchorProduct [IsFiniteMeasure μ]
    (hHd : H ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ base fresh : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N),
      ∃ α : (anchorProductExponent p).Space Q,
        (∀ r (anchor : ClosedBall (p.Space μ) r), anchor.1 = a →
          (base r anchor).1 = α ∧ (fresh r anchor).1 = α) ∧
        (let w := fresh.toEmbedding.mapAssignment u
         (∀ i, (w i).1 ∈ principalBand α) ∧
         CompleteTypeSpace.typeOfElementaryExtension (parameter := param) base w =
           CompleteTypeSpace.realizedType (Structure.toPrestructure M) param u ∧
         let ν := anchorMeasure Q q α.1
         letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
         conditionalKernel (d.comap anchorProductFirstBase) ν (anchoredRatios α (fun i => (w i).1)) =ᵐ[ν]
           fun x => conditionalKernel H (anchorMeasure μ p a.1) (anchoredRatios a (fun i => (u i).1))
             (anchorProductFirstBase x)) := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models a
    (parameterConditioning_le_ambient a param) hparameters hμ hinterval hessential
  exact exists_supportedExtension_in_anchorProduct_of_models a hparameters param hHd hd ha hM hN hqe u hu

/-- The supported relative-product extension also exists on a strictly
localizable standard Borel base, with the same type and joint kernel. -/
theorem exists_supportedExtension_in_anchorProduct_of_strictLocalization
    (localization : Axioms2.StrictLocalization μ)
    (hHd : H ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (u : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (hu : ∀ i, (u i).1 ∈ principalBand a) :
    ∃ base fresh : ElementaryEmbedding (Structure.toPrestructure M) (Structure.toPrestructure N),
      ∃ α : (anchorProductExponent p).Space Q,
        (∀ r (anchor : ClosedBall (p.Space μ) r), anchor.1 = a →
          (base r anchor).1 = α ∧ (fresh r anchor).1 = α) ∧
        (let w := fresh.toEmbedding.mapAssignment u
         (∀ i, (w i).1 ∈ principalBand α) ∧
         CompleteTypeSpace.typeOfElementaryExtension (parameter := param) base w =
           CompleteTypeSpace.realizedType (Structure.toPrestructure M) param u ∧
         let ν := anchorMeasure Q q α.1
         letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
         conditionalKernel (d.comap anchorProductFirstBase) ν (anchoredRatios α (fun i => (w i).1)) =ᵐ[ν]
           fun x => conditionalKernel H (anchorMeasure μ p a.1) (anchoredRatios a (fun i => (u i).1))
             (anchorProductFirstBase x)) := by
  obtain ⟨hM, hN⟩ := anchoredRelativeProduct_standard_models_of_strictLocalization a
    (parameterConditioning_le_ambient a param) hparameters localization hμ hinterval hessential
  exact exists_supportedExtension_in_anchorProduct_of_models a hparameters param hHd hd ha hM hN hqe u hu

end ConditionalKernelsNondividing
