import ConditionalKernelsNondividing.SourceConditioningEvents
import ConditionalKernelsNondividing.KernelTypes

/-! Actual many-ball automorphisms and arbitrary definable anchors.
These interfaces do not restrict anchors to the generated parameter lattice. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} (hp : parameters.Compatible p)

variable (σ : Isomorphism (L := nakanoSignature parameters) ((standardNakanoStructure parameters p μ hp)).toPrestructure ((standardNakanoStructure parameters p μ hp)).toPrestructure)

local instance anchoredModelAutomorphismFiniteAnchorWeight (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

/-- The native lattice action of an actual base-fixing many-ball
automorphism fixes every definable anchor, in whichever ball it is named. -/
theorem latticeIsometry_fixes_definableAnchor_of_modelAutomorphism
    (A : ∀ r, Set (((standardNakanoStructure parameters p μ hp)).Carrier r)) (hσ : σ.Fixes A) {r : BallRadius}
    (a : ((standardNakanoStructure parameters p μ hp)).Carrier r) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r) : (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) a.1 = a.1 :=
  (latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding r a).trans
    (congrArg Subtype.val (σ.fixed_of_mem_definableClosure hσ haA))

/-- Every Borel event of a normalized native tuple transports to the
corresponding event of its image, for an arbitrary definable anchor. -/
theorem modelAutomorphism_transport_ratioEvent
    (A : ∀ r, Set (((standardNakanoStructure parameters p μ hp)).Carrier r)) (hσ : σ.Fixes A) {r : BallRadius}
    (a : ((standardNakanoStructure parameters p μ hp)).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r)
    {n : ℕ} (u : Fin n → p.Space μ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) (Exponent.Space.indicatorPart p a.1 (anchoredRatios a.1 u ⁻¹' s)
      (measurable_anchoredRatios a.1 u hs)) =
      Exponent.Space.indicatorPart p a.1 (anchoredRatios a.1 ((latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) ∘ u) ⁻¹' s)
        (measurable_anchoredRatios a.1 ((latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) ∘ u) hs) := by
  have hJa := latticeIsometry_fixes_definableAnchor_of_modelAutomorphism hp σ A hσ a haA
  simpa only [hJa] using map_anchorPart_ratioPreimage_between (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) a.1 ha u hs

/-- The anchored weight is preserved on EVERY ambient measurable event
by the actual component action of a base-fixing many-ball automorphism. -/
theorem modelAutomorphism_anchorComponentImage_weight_eq
    (A : ∀ r, Set (((standardNakanoStructure parameters p μ hp)).Carrier r)) (hσ : σ.Fixes A) {r : BallRadius}
    (a : ((standardNakanoStructure parameters p μ hp)).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r)
    {c : Set Ω} (hc : MeasurableSet c) :
    anchorMeasure μ p a.1.1 (anchorComponentImage (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) a.1 c hc) = anchorMeasure μ p a.1.1 c := by
  have hJa := latticeIsometry_fixes_definableAnchor_of_modelAutomorphism hp σ A hσ a haA
  have hmod := modular_latticeIsometryOfStandardNakanoEmbedding
    (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  simpa only [hJa] using anchorMeasure_anchorComponentImage (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) hmod a.1 ha c hc

/-- The full joint conditional law is fixed by an actual automorphism
over A, on every nonnegative anchor in dcl(A), with no tuple-cover premise. -/
theorem conditionalKernel_anchoredRatios_ae_eq_of_modelAutomorphism
    (A : ∀ r, Set (((standardNakanoStructure parameters p μ hp)).Carrier r)) (hσ : σ.Fixes A) {r : BallRadius}
    (a : ((standardNakanoStructure parameters p μ hp)).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r)
    {n : ℕ} (u : Fin n → p.Space μ) :
    conditionalKernel (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1))
        (anchorMeasure μ p a.1.1) (anchoredRatios a.1 ((latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) ∘ u)) =ᵐ[anchorMeasure μ p a.1.1]
      conditionalKernel (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1))
        (anchorMeasure μ p a.1.1) (anchoredRatios a.1 u) := by
  have hJ : Function.Surjective (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) := latticeIsometryOfStandardNakanoEmbedding_surjective
    (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding (fun k => (σ.bijective k).surjective)
  have hmod := modular_latticeIsometryOfStandardNakanoEmbedding
    (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  let b : (Σ k, A k) → p.Space μ := fun i => i.2.1.1
  have hJb (i : Σ k, A k) : (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) (b i) = b i :=
    (latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding i.1 i.2.1).trans
      (congrArg Subtype.val (hσ i.1 i.2.1 i.2.2))
  exact conditionalKernel_normalizeTuple_ae_eq (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) hJ a.1 ha
    (latticeIsometry_fixes_definableAnchor_of_modelAutomorphism hp σ A hσ a haA) hmod b hJb u

/-- This is the same invariance statement for the ACTUAL sorted tuple
action in the many-ball language, not just an action on native vectors. -/
theorem concreteAnchoredKernel_ae_eq_of_modelAutomorphism
    (A : ∀ r, Set (((standardNakanoStructure parameters p μ hp)).Carrier r)) (hσ : σ.Fixes A) {r : BallRadius}
    (a : ((standardNakanoStructure parameters p μ hp)).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n} (u : ((standardNakanoStructure parameters p μ hp)).Assignment Γ) :
    concreteAnchoredKernel (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1)) a.1
        (σ.toEmbedding.mapAssignment u) =ᵐ[anchorMeasure μ p a.1.1]
      concreteAnchoredKernel (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1)) a.1 u := by
  have htuple : (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) ∘ (fun i => (u i).1) = fun i => (σ.toEmbedding.mapAssignment u i).1 := by
    funext i
    exact latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding (Γ i) (u i)
  have hK := conditionalKernel_anchoredRatios_ae_eq_of_modelAutomorphism hp σ A hσ a ha haA
    (fun i => (u i).1)
  rw [htuple] at hK
  exact hK

/-- Completed conditioning events are fixed as weighted event classes.
The source event component is definable even in an unsaturated model. -/
theorem modelAutomorphism_anchorComponentImage_ae_eq_self
    (K : WeightedDefect.ExponentInterval)
    (hM : Theory.Models (Axioms2.theory parameters K) ((standardNakanoStructure parameters p μ hp)).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (A : ∀ r, Set (((standardNakanoStructure parameters p μ hp)).Carrier r)) (hσ : σ.Fixes A) {r : BallRadius}
    (a : ((standardNakanoStructure parameters p μ hp)).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r)
    {c : Set Ω} (hc : MeasurableSet c)
    (hcA : MeasurableSet[conditioningWithNullSets
      (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1))
      (anchorMeasure μ p a.1.1)] c) :
    anchorComponentImage (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) a.1 c hc =ᵐ[anchorMeasure μ p a.1.1] c := by
  obtain ⟨f, hf, _, _, hfA⟩ := exists_definable_anchorEvent_of_source_model
    hp K hM hbound A a ha haA hc hcA
  have hJf : (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) f.1 = f.1 :=
    (latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding r f).trans
      (congrArg Subtype.val (σ.fixed_of_mem_definableClosure hσ hfA))
  have hfix : (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) (Exponent.Space.indicatorPart p a.1 c hc) = Exponent.Space.indicatorPart p a.1 c hc :=
    hf ▸ hJf
  have hmap := map_indicatorPart_anchorComponentImage (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) a.1 ha c hc
  rw [latticeIsometry_fixes_definableAnchor_of_modelAutomorphism hp σ A hσ a haA] at hmap
  exact (indicatorPart_eq_iff_ae_anchorMeasure a.1
    (measurableSet_anchorComponentImage (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding) a.1 c hc) hc).mp (hmap.symm.trans hfix)

/-- Rational scalar cuts determine a finite measurable scalar modulo the
anchor weight. No finiteness of the unweighted ambient measure is used. -/
theorem ae_eq_of_anchorComponents_ratUpperCut_eq
    (a : p.Space μ) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hcut : ∀ q : ℚ,
      Exponent.Space.indicatorPart p a {x | (q : ℝ) < f x}
        (measurableSet_lt measurable_const hf) =
      Exponent.Space.indicatorPart p a {x | (q : ℝ) < g x}
        (measurableSet_lt measurable_const hg)) : f =ᵐ[anchorMeasure μ p a.1] g := by
  have hq (q : ℚ) : {x | (q : ℝ) < f x} =ᵐ[anchorMeasure μ p a.1] {x | (q : ℝ) < g x} :=
    (indicatorPart_eq_iff_ae_anchorMeasure a (measurableSet_lt measurable_const hf)
      (measurableSet_lt measurable_const hg)).mp (hcut q)
  filter_upwards [ae_all_iff.mpr hq] with x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hfg | hgf
  · obtain ⟨q, hfq, hqg⟩ := exists_rat_btwn hfg
    exact (not_lt_of_ge hfq.le) ((Iff.of_eq (hx q)).mpr hqg)
  · obtain ⟨q, hgq, hqf⟩ := exists_rat_btwn hgf
    exact (not_lt_of_ge hgq.le) ((Iff.of_eq (hx q)).mp hqf)

/-- Any scalar counterpart with the actual transported rational cuts
equals a conditioning-measurable scalar. This proves the fixation step;
it does not assert existence of a global scalar-algebra automorphism. -/
theorem modelAutomorphism_conditioningScalar_fixed_of_cutTransport
    (K : WeightedDefect.ExponentInterval)
    (hM : Theory.Models (Axioms2.theory parameters K)
      (standardNakanoStructure parameters p μ hp).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (A : ∀ r, Set ((standardNakanoStructure parameters p μ hp).Carrier r)) (hσ : σ.Fixes A)
    {r : BallRadius} (a : (standardNakanoStructure parameters p μ hp).Carrier r)
    (ha : 0 ≤ a.1) (haA : a ∈ definableClosure (standardNakanoStructure parameters p μ hp) A r)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfA : Measurable[conditioningWithNullSets
      (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1))
      (anchorMeasure μ p a.1.1)] f)
    (htransport : ∀ q : ℚ,
      (latticeIsometryOfStandardNakanoEmbedding (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding)
        (Exponent.Space.indicatorPart p a.1 {x | (q : ℝ) < f x}
          (measurableSet_lt measurable_const hf)) =
      Exponent.Space.indicatorPart p a.1 {x | (q : ℝ) < g x}
        (measurableSet_lt measurable_const hg)) :
    f =ᵐ[anchorMeasure μ p a.1.1] g := by
  apply ae_eq_of_anchorComponents_ratUpperCut_eq a.1 hf hg
  intro q
  let J := latticeIsometryOfStandardNakanoEmbedding
    (p := p) (q := p) (μ := μ) (ν := μ) σ.toEmbedding
  have hfixed := modelAutomorphism_anchorComponentImage_ae_eq_self hp σ K hM hbound A hσ a ha haA
    (c := {x | (q : ℝ) < f x}) (measurableSet_lt measurable_const hf) (hfA measurableSet_Ioi)
  have hmap := map_indicatorPart_anchorComponentImage J a.1 ha {x | (q : ℝ) < f x}
    (measurableSet_lt measurable_const hf)
  rw [latticeIsometry_fixes_definableAnchor_of_modelAutomorphism hp σ A hσ a haA] at hmap
  have heq : {x | (q : ℝ) < f x} =ᵐ[anchorMeasure μ p a.1.1] {x | (q : ℝ) < g x} :=
    hfixed.symm.trans ((indicatorPart_eq_iff_ae_anchorMeasure a.1
      (measurableSet_anchorComponentImage J a.1 _ (measurableSet_lt measurable_const hf))
      (measurableSet_lt measurable_const hg)).mp (hmap.symm.trans (htransport q)))
  exact (indicatorPart_eq_iff_ae_anchorMeasure a.1
    (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg)).mpr heq

end

end ConditionalKernelsNondividing
