import ConditionalKernelsNondividing.ConditioningAE
import ConditionalKernelsNondividing.NondividingCriterion

/-! Descent of the joint supported kernel to a proposed nondividing base. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic ProbabilityTheory
open scoped ENNReal

section KernelDescent

variable {Ω Z : Type*} {mΩ small large : MeasurableSpace Ω}
  [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
  {ν : @Measure Ω mΩ} [IsFiniteMeasure ν] {f : Ω → Z}

/-- A conditional law descends to a smaller algebra exactly when the
larger law is measurable over that algebra modulo null events. -/
theorem conditionalKernel_ae_eq_iff_measurable_conditioningWithNullSets
    (hsmall : small ≤ large) (hlarge : large ≤ mΩ) (hf : AEMeasurable f ν) :
    (conditionalKernel large ν f =ᵐ[ν] conditionalKernel small ν f) ↔
      Measurable[conditioningWithNullSets small ν] (conditionalKernel large ν f) := by
  constructor
  · exact measurable_conditioningWithNullSets_of_ae_eq (conditionalKernel small ν f).measurable
  · intro h
    apply EventuallyEq.symm
    apply conditionalKernel_ae_eq_of_ae_eq_apply hsmall hlarge hf
    intro s hs
    apply EventuallyEq.symm
    let g := fun ω => conditionalKernel large ν f ω s
    have hg : Measurable[mΩ] g := ((conditionalKernel large ν f).measurable_coe hs).mono hlarge le_rfl
    have hdescends : Measurable[conditioningWithNullSets small ν] g := (Measure.measurable_coe hs).comp h
    exact ae_eq_conditionalKernel_apply_of_forall_setLIntegral_eq (hsmall.trans hlarge) hf hs hg hdescends
      (fun _ ht => setLIntegral_conditionalKernel hlarge hf (hsmall _ ht) hs)

end KernelDescent

section FiniteTuple

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {n : ℕ} {Γ : Context (nakanoSignature parameters) n}

local instance : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

variable (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "Assignments" => Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ
local notation "named(" A ")" => liftedSubsetParameter Model A
local notation "latticeOf(" A ")" => parameterLatticeCarrier (namedVectors named(A))
local notation "restrictTo(" A ")" =>
  CompleteTypeSpace.parameterRestriction named(A) M₀ (fun _ x => x)

private theorem kernel_equality_and_residual_iff_descent
    {C B : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hCB : ∀ r, C r ⊆ B r) (a : p.Space μ) (w : Assignments) :
    let supported := assignmentParameterBandPart latticeOf(C) w
    let residualDisjoint :=
      ∀ i, (assignmentParameterBandResidual latticeOf(C) w i).1 ∈ latticeDisjointComplement latticeOf(B)
    (residualDisjoint ∧ concreteAnchoredKernel (parameterConditioning a named(B)) a supported
      =ᵐ[anchorMeasure μ p a.1] concreteAnchoredKernel (parameterConditioning a named(C)) a supported) ↔
    (residualDisjoint ∧ Measurable[conditioningWithNullSets
      (parameterConditioning a named(C)) (anchorMeasure μ p a.1)]
        (concreteAnchoredKernel (parameterConditioning a named(B)) a (assignmentParameterBandPart latticeOf(B) w))) := by
  intro supported residualDisjoint
  let inc := CompleteTypeSpace.subsetNameInclusion (U := Model) hCB
  have hpart := assignmentParameterBandPart_eq_iff_residual_disjoint named(C) named(B) inc (fun _ _ => rfl) w
  have hle := parameterConditioning_le_of_family a named(C) named(B) inc (fun _ _ => rfl)
  letI : IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property
  have hdescends := conditionalKernel_ae_eq_iff_measurable_conditioningWithNullSets
    (small := parameterConditioning a named(C)) (large := parameterConditioning a named(B))
    (ν := anchorMeasure μ p a.1) (f := normalizeTuple a.1 (assignmentValues supported))
    hle (parameterConditioning_le_ambient a named(B))
    (measurable_normalizeTuple a.1.measurable (measurable_assignmentValues supported)).aemeasurable
  refine and_congr_right fun hresidual => ?_
  rw [hpart.mpr hresidual]
  exact hdescends

set_option maxHeartbeats 800000 in
/-- For a proposed smaller base `C`, nondividing of the type over `B`
is equivalent to disjointness of its `C`-residual from the `B`-band
and descent of the joint `B`-supported kernel to `C` on the anchor. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_kernel_descends_and_residual_on_anchor
    {C B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hCB : ∀ r, C r ⊆ B r) (hCD : ∀ r, C r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hC : Cardinal.mk (Σ r, LiftedSubsetNames Model C r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes C → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(C) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (a : p.Space μ) (ha : 0 ≤ a) (haC : a ∈ latticeOf(C))
    (w : Assignments) (hw : ∀ i, (assignmentParameterBandPart latticeOf(C) w i).1 ∈ principalBand a) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔
      (∀ i, (assignmentParameterBandResidual latticeOf(C) w i).1 ∈ latticeDisjointComplement latticeOf(B)) ∧
        Measurable[conditioningWithNullSets (parameterConditioning a named(C)) (anchorMeasure μ p a.1)]
          (concreteAnchoredKernel (parameterConditioning a named(B)) a (assignmentParameterBandPart latticeOf(B) w)) :=
  (realizedType_doesNotDivideOverInExtensions_iff_kernel_and_residual_of_strictLocalization hp
    hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
    localization hμ hinterval hessential hbound hqe a ha haC w hw).trans
    (kernel_equality_and_residual_iff_descent hp hCB a w)

set_option maxHeartbeats 800000 in
/-- The smaller base supports a nondividing extension precisely when
the residual is disjoint and the larger joint kernel descends on a
smaller-base anchor covering the larger supported part. -/
theorem realizedType_doesNotDivideOverInExtensions_iff_kernel_descends_and_residual
    {C B D : ∀ r : BallRadius, Set (ClosedBall (p.Space μ) r)}
    (hCB : ∀ r, C r ⊆ B r) (hCD : ∀ r, C r ⊆ D r)
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    (hC : Cardinal.mk (Σ r, LiftedSubsetNames Model C r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model D r) < κ)
    (hpreserved : ∀ σ : Isomorphism M₀ M₀, σ.Fixes C → ∀ r x, x ∈ D r → σ r x ∈ D r)
    (criterion : CompleteTypeSpace.ExactValueInvariantExtensionCriterion (U := Model) named(C) named(D) Γ)
    (hstationarity : ∀ {r s : CompleteTypeSpace M₀ (fun _ x => x) Γ},
      CompleteTypeSpace.IsInvariantOver named(D) r → CompleteTypeSpace.IsInvariantOver named(D) s →
      restrictTo(D) r = restrictTo(D) s → r = s)
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper))
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (w : Assignments) :
    CompleteTypeSpace.DoesNotDivideOverInExtensions (U := Model) named(C)
      (CompleteTypeSpace.realizedType M₀ named(B) w) ↔
      (∀ i, (assignmentParameterBandResidual latticeOf(C) w i).1 ∈ latticeDisjointComplement latticeOf(B)) ∧
      ∃ a ∈ latticeOf(C), 0 ≤ a ∧
        (∀ i, (assignmentParameterBandPart latticeOf(B) w i).1 ∈ principalBand a) ∧
        Measurable[conditioningWithNullSets (parameterConditioning a named(C)) (anchorMeasure μ p a.1)]
          (concreteAnchoredKernel (parameterConditioning a named(B)) a (assignmentParameterBandPart latticeOf(B) w)) := by
  let inc := CompleteTypeSpace.subsetNameInclusion (U := Model) hCB
  have hpart := assignmentParameterBandPart_eq_iff_residual_disjoint named(C) named(B) inc (fun _ _ => rfl) w
  let onAnchor := realizedType_doesNotDivideOverInExtensions_iff_kernel_descends_and_residual_on_anchor hp
    hCB hCD hsat hhom hcountable hC hB hD hpreserved criterion hstationarity
    localization hμ hinterval hessential hbound hqe
  constructor
  · intro h
    obtain ⟨a, haC, ha, hcover, _⟩ := exists_coveringAnchor_tuple
      (ClosedBanachSublattice.generated (Set.range (namedVectors named(C))))
      (fun i => (assignmentParameterBandPart latticeOf(C) w i).1)
      (fun i => parameterBandPart_mem latticeOf(C) (w i).1)
    obtain ⟨hresidual, hdescends⟩ := (onAnchor a ha haC w hcover).mp h
    refine ⟨hresidual, a, haC, ha, ?_, hdescends⟩
    rwa [hpart.mpr hresidual]
  · rintro ⟨hresidual, a, haC, ha, hcover, hdescends⟩
    have hcoverC : ∀ i, (assignmentParameterBandPart latticeOf(C) w i).1 ∈ principalBand a := by
      rwa [← hpart.mpr hresidual]
    exact (onAnchor a ha haC w hcoverC).mpr ⟨hresidual, hdescends⟩

end FiniteTuple

end ConditionalKernelsNondividing
