import ConditionalKernelsNondividing.CoveringAnchorKernels
import ConditionalKernelsNondividing.ConditioningRepresentatives
import ConditionalKernelsNondividing.DefinableSupport
import ConditionalKernelsNondividing.SampledSupportedExtension
import ConditionalKernelsNondividing.StandardNakanoMorphism

/-! Definable ratios on an arbitrary strictly localizable presentation. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic ProbabilityTheory Set
open scoped ENNReal

universe v

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance (a : p.Space μ) : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

variable (hp : parameters.Compatible p)
  (localization : Axioms2.StrictLocalization μ)
  (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
  (hessential : p.HasEssentialRange μ (Icc interval.lower interval.upper))
  (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
  (A : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r))

local notation "M" => standardNakanoStructure parameters p μ hp
local notation "named(" S ")" => fun r (x : S r) => Subtype.val x

include localization hμ hinterval hessential hqe

set_option maxHeartbeats 1000000 in
/-- A definable vector supported by the anchor has a measurable ratio
over the original parameters. Sampling just this ratio suffices. -/
theorem exists_measurable_supportedRatio_of_mem_definableClosure
    (a : p.Space μ) (ha : 0 ≤ a) {r : BallRadius} {f : ClosedBall (p.Space μ) r}
    (hf : f ∈ definableClosure M A r) (hband : f.1 ∈ principalBand a) :
    ∃ g : Ω → ℝ, Measurable[parameterConditioning a named(A)] g ∧
      g =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω := by
  let u := (M).toPrestructure.singletonAssignment r f
  let large (s : BallRadius) (x : ClosedBall (p.Space μ) s) := x
  let inc (s : BallRadius) (x : A s) := x.val
  let H := parameterConditioning a named(A)
  letI : MeasurableSpace Ω := mΩ
  let D := parameterConditioning a large
  letI : MeasurableSpace Ω := mΩ
  let coordinates (_ : Fin 1) : p.Space μ := f.1
  let F := anchoredRatios a coordinates
  let ν := anchorMeasure μ p a.1
  let sample := anchorSamplingMeasure a (parameterConditioning_le_ambient a named(A))
    (fun _ : Fin 1 => f.1)
  let Q := anchorExtensionMeasure a sample
  let q := anchorExtensionExponent p (Fin 1 → ℝ)
  let N := standardNakanoStructure parameters q Q hp
  have hex : ∃ (e : ElementaryEmbedding (M).toPrestructure N.toPrestructure)
      (α : q.Space Q),
      (∀ s (x : ClosedBall (p.Space μ) s), x.1 = a → (e s x).1 = α) ∧
      ∃ w : N.toPrestructure.Assignment (Context.singleton r),
        CompleteTypeSpace.typeOfElementaryExtension (parameter := named(A)) e w =
          CompleteTypeSpace.realizedType (M).toPrestructure named(A) u ∧
        concreteAnchoredKernel (parameterConditioning α (fun s x => e s (large s x))) α w
          =ᵐ[anchorMeasure Q q α.1]
        concreteAnchoredKernel (parameterConditioning α (fun s x => e s (inc s x))) α
          (e.toEmbedding.mapAssignment u) := by
    obtain ⟨e, α, _, hα, w, _, htype, hK⟩ := exists_sampledSupportedExtension
      a hp large inc localization hμ hinterval hessential hqe ha u (fun _ => hband)
    exact ⟨e, α, hα, w, htype, hK⟩
  obtain ⟨e, α, hα, w, htype, hK⟩ := hex
  have hpoint : w 0 = e r f := by
    obtain ⟨predicate, hpredict⟩ := hf
    have heval : predicate.extend e w = predicate u := by
      calc
        _ = _ := predicate.extend_apply e w
        _ = _ := congrArg (fun t => predicate.toContinuousMap t) htype
        _ = _ := predicate.toContinuousMap_realizedType u
    have hw : N.toPrestructure.singletonAssignment r (w 0) = w := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    apply (pointDistancePredicate_eq_trueValue_iff N r (e r f) (w 0)).mp
    rw [hw]
    calc
      _ = predicate.extend e w := (congrFun (predicate.extend_eq_pointDistancePredicate f hpredict e) w).symm
      _ = predicate u := heval
      _ = pointDistancePredicate (M).toPrestructure r f u := congrFun hpredict u
      _ = trueValue := (pointDistancePredicate_eq_trueValue_iff M r f f).mpr rfl
  have hw : w = e.toEmbedding.mapAssignment u := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hpoint
  rw [hw] at hK
  let J := latticeIsometryOfStandardNakanoEmbedding (p := p) (q := q) (μ := μ) (ν := Q) e.toEmbedding
  have hJ (s : BallRadius) (x : ClosedBall (p.Space μ) s) : J x.1 = (e s x).1 :=
    latticeIsometryOfStandardNakanoEmbedding_apply_ball (p := p) (q := q) (μ := μ) (ν := Q)
      e.toEmbedding s x
  obtain ⟨s, hs⟩ := exists_ballRadius_ge ‖a‖
  have hαJ : α = J a := (hα s ⟨a, hs⟩ rfl).symm.trans (hJ s ⟨a, hs⟩).symm
  let b (i : Σ s, A s) : p.Space μ := (inc i.1 i.2).1
  let c (i : Σ s, ClosedBall (p.Space μ) s) : p.Space μ := (large i.1 i.2).1
  let bImage (i : Σ s, A s) : q.Space Q := (e i.1 (inc i.1 i.2)).1
  let cImage (i : Σ s, ClosedBall (p.Space μ) s) : q.Space Q := (e i.1 (large i.1 i.2)).1
  let uImage (i : Fin 1) : q.Space Q := (e.toEmbedding.mapAssignment u i).1
  have hbImage : bImage = J ∘ b := funext fun i => (hJ i.1 (inc i.1 i.2)).symm
  have hcImage : cImage = J ∘ c := funext fun i => (hJ i.1 (large i.1 i.2)).symm
  have huImage : uImage = J ∘ coordinates := funext fun _ => (hJ r f).symm
  change conditionalKernel (anchorConditioning α.1 q (fun i x => (cImage i).1 x))
      (anchorMeasure Q q α.1) (anchoredRatios α uImage) =ᵐ[anchorMeasure Q q α.1]
    conditionalKernel (anchorConditioning α.1 q (fun i x => (bImage i).1 x))
      (anchorMeasure Q q α.1) (anchoredRatios α uImage) at hK
  rw [hαJ, hbImage, hcImage, huImage] at hK
  have hlaw : conditionalKernel H ν F =ᵐ[ν] conditionalKernel D ν F :=
    conditionalKernel_ae_eq_of_transport J a ha
      (modular_latticeIsometryOfStandardNakanoEmbedding
        (p := p) (q := q) (μ := μ) (ν := Q) e.toEmbedding)
      b c (fun i => ⟨i.1, i.2.1⟩) (fun _ => rfl) coordinates coordinates hK.symm
  have hF : Measurable[D] F := by
    have hcoordinate := measurable_anchorRatio a.1 p (fun i ω => (c i).1 ω) ⟨r, f⟩
    letI : MeasurableSpace Ω := D
    exact measurable_pi_iff.mpr fun _ => hcoordinate
  have hdirac : conditionalKernel D ν F =ᵐ[ν] fun ω => Measure.dirac (F ω) := by
    have h := condDistrib_comp_self (μ := ν) (mβ := D) id hF
    rw [← trim_eq_map (μ := ν) (parameterConditioning_le_ambient a large)] at h
    apply ae_eq_of_ae_eq_trim (hm := parameterConditioning_le_ambient a large)
    filter_upwards [h] with ω hω
    exact hω.trans (Kernel.deterministic_apply _ _)
  let g (ω : Ω) := ∫ z : Fin 1 → ℝ, z 0 ∂conditionalKernel H ν F ω
  refine ⟨g, ?_, ?_⟩
  · letI : MeasurableSpace Ω := H
    exact ((measurable_pi_apply (0 : Fin 1)).stronglyMeasurable.integral_kernel
      (κ := conditionalKernel H ν F)).measurable
  · filter_upwards [hlaw.trans hdirac] with ω hω
    change (∫ z : Fin 1 → ℝ, z 0 ∂conditionalKernel H ν F ω) = F ω 0
    rw [hω, integral_dirac]

/-- The ratio of any definable vector on a nonnegative anchor is
measurable over the original parameter algebra modulo anchor-null sets. -/
theorem measurable_ratio_of_mem_definableClosure_conditioningWithNullSets
    (a : p.Space μ) (ha : 0 ≤ a) {r : BallRadius} {f : ClosedBall (p.Space μ) r}
    (hf : f ∈ definableClosure M A r) :
    Measurable[conditioningWithNullSets (parameterConditioning a named(A)) (anchorMeasure μ p a.1)]
      (fun ω => f.1.1 ω / a.1 ω) := by
  let vectors (i : Σ s, A s) : p.Space μ := i.2.1.1
  have hfBand := mem_parameterBand_of_mem_definableClosure_of_strictLocalization
    hp localization hμ hinterval hessential hqe A hf
  obtain ⟨c, hcS, hc, hcover, _⟩ := exists_coveringAnchor_tuple
    (ClosedBanachSublattice.generated (range vectors)) (fun _ : Unit => f.1) (fun _ => hfBand)
  let b := a + c
  have hb : 0 ≤ b := add_nonneg ha hc
  have hab : a ≤ b := le_add_of_nonneg_right hc
  have hcb : c ≤ b := le_add_of_nonneg_left ha
  have hbf : f.1 ∈ principalBand b := principalBand_mono_of_abs_le
    (by simpa only [abs_of_nonneg hc, abs_of_nonneg hb] using hcb) (hcover ())
  obtain ⟨g, hg, hge⟩ := exists_measurable_supportedRatio_of_mem_definableClosure
    hp localization hμ hinterval hessential hqe A b hb hf hbf
  obtain ⟨k, hk, hke⟩ := exists_measurable_anchorRatio_of_mem_generated a ha vectors hcS
  let ν := anchorMeasure μ p a.1
  have hac : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hle : a.1 ≤ᵐ[μ] b.1 := AEEqFun.coeFn_le.mpr (show a.1 ≤ b.1 from hab)
  have hposA := ae_anchorWeight_pos a ha
  have hposB : ∀ᵐ ω ∂ν, 0 < b.1 ω := by
    filter_upwards [hposA, hac.ae_le hle] with ω hω hl
    exact hω.trans_le hl
  have hweights : ν ≤ anchorMeasure μ p b.1 := by
    apply withDensity_mono
    filter_upwards [ae_nonneg_of_nakano_nonneg ha, hle] with ω hω hl
    simpa only [variablePower, abs_of_nonneg hω, abs_of_nonneg (hω.trans hl)] using
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hl) (p.nonneg ω)
  have hratio : (fun ω => 1 + k ω) =ᵐ[ν] fun ω => b.1 ω / a.1 ω := by
    filter_upwards [hke, hposA, hac.ae_eq (AEEqFun.coeFn_add a.1 c.1)] with ω hkω haω hadd
    change 1 + k ω = (a.1 + c.1 : Ω →ₘ[μ] ℝ) ω / a.1 ω
    rw [hkω, hadd, Pi.add_apply, add_div, div_self haω.ne']
  have hratioMeas : Measurable[parameterConditioning a named(A)] (fun ω => 1 + k ω) :=
    measurable_const.add hk
  have hcond := anchorConditioning_le_of_ratio_ae a b vectors hposA hposB hratioMeas hratio
  have hproduct : (fun ω => f.1.1 ω / a.1 ω) =ᵐ[ν] fun ω => g ω * (1 + k ω) := by
    filter_upwards [ae_mono hweights hge, hratio, hposB] with ω hgω hrω hbω
    rw [hgω, hrω, div_mul_div_cancel₀ hbω.ne']
  have hg' := hg.mono hcond le_rfl
  have hratio' := hratioMeas.mono (le_conditioningWithNullSets _ ν) le_rfl
  exact (measurable_conditioningWithNullSets_of_ae_eq (hg'.mul hratio') hproduct).mono
    (conditioningWithNullSets_le_of_le le_rfl) le_rfl

/-- A definable vector has a representative of its ratio measurable over
the original conditioning algebra on any nonnegative anchor. Only the
target of the conditional kernel needs to be standard Borel. -/
theorem exists_measurable_ratio_of_mem_definableClosure_of_strictLocalization
    (a : p.Space μ) (ha : 0 ≤ a) {r : BallRadius} {f : ClosedBall (p.Space μ) r}
    (hf : f ∈ definableClosure M A r) :
    ∃ g : Ω → ℝ, Measurable[parameterConditioning a named(A)] g ∧
      g =ᵐ[anchorMeasure μ p a.1] fun ω => f.1.1 ω / a.1 ω :=
  exists_measurable_eq_ae_of_conditioningWithNullSets
    (measurable_ratio_of_mem_definableClosure_conditioningWithNullSets
      hp localization hμ hinterval hessential hqe A a ha hf)

end ConditionalKernelsNondividing
