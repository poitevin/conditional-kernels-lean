import ConditionalKernelsNondividing.PositiveGeneratorModelhood
import ConditionalKernelsNondividing.ScheduledQuantifierElimination

/-! Positive-generator definable closures and least elementary submodels,
with uniform quantifier elimination supplied by the proved scheduled theory. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters}
  (K : WeightedDefect.ExponentInterval) (hpK : K.Contains p)
  (hp : parameters.Compatible p)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "qₖ" => intervalCoordinateExponent K
local notation "λ(" a ")" => anchorExponentDistribution K p hpK a
local notation "DistributionModel(" a ")" =>
  standardNakanoStructure parameters qₖ λ(a) hbound

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem mem_definableClosure_singletonVector_iff_exponentProduct_of_scheduled
    (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hpK : K.Contains p)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Model).toPrestructure κ)
    (hhom : IsStronglyHomogeneous Model κ) (hcountable : Cardinal.aleph0 < κ)
    {r s : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1)
    (f : ClosedBall (p.Space μ) s) :
    f ∈ definableClosure Model (singletonVectorParameters a) s ↔
      ∃ h : ↥(Icc K.lower K.upper) → ℝ, Measurable h ∧
        ((f.1.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1.1 ω * h (exponentCoordinate K p hpK ω)) := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact mem_definableClosure_singletonVector_iff_exponentProduct
    hp localization hμ hpK hessential hqe hsat hhom hcountable a ha f

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem mem_definableClosure_singletonVector_iff_mem_exponentGeneratorRange_of_scheduled
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Model).toPrestructure κ)
    (hhom : IsStronglyHomogeneous Model κ) (hcountable : Cardinal.aleph0 < κ)
    {r s : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) (f : ClosedBall (p.Space μ) s) :
    f ∈ definableClosure Model (singletonVectorParameters a) s ↔
      f.1 ∈ range (exponentGeneratorIsometry K hpK a.1 ha) := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact mem_definableClosure_singletonVector_iff_mem_exponentGeneratorRange
    K hpK hp localization hμ hessential hqe hsat hhom hcountable a ha f

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem exponentGeneratorSubstructure_isElementary_iff_models_of_scheduled
    (hM : Theory.Models (Axioms2.theory parameters K) M₀)
    (a : p.Space μ) (ha : 0 ≤ a) :
    (exponentGeneratorSubstructure K hpK hp hbound a ha).IsElementary ↔
      Theory.Models (Axioms2.theory parameters K) (Structure.toPrestructure DistributionModel(a)) := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact exponentGeneratorSubstructure_isElementary_iff_models
    K hpK hp hbound hM hqe a ha

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem exponentGeneratorSubstructure_isElementary_of_atomless_fullSupport_of_scheduled
    (hM : Theory.Models (Axioms2.theory parameters K) M₀)
    (a : p.Space μ) (ha : 0 ≤ a) (hatomless : IsAtomlessMeasure λ(a))
    (hfull : (λ(a)).support = univ) :
    (exponentGeneratorSubstructure K hpK hp hbound a ha).IsElementary := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  intro n Γ formula assignment
  exact exponentGeneratorSubstructure_isElementary_of_atomless_fullSupport
    K hpK hp hbound hM hqe a ha hatomless hfull formula assignment

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem exponentGeneratorSubstructure_carrier_eq_definableClosure_of_scheduled
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) (s : BallRadius) :
    (exponentGeneratorSubstructure K hpK hp hbound a.1 ha).carrier s =
      definableClosure Model (singletonVectorParameters a) s := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact exponentGeneratorSubstructure_carrier_eq_definableClosure
    K hpK hp hbound localization hμ hessential hqe hsat hhom hcountable a ha s

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem mem_exponentGeneratorSubstructure_of_scheduled
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) :
    a ∈ (exponentGeneratorSubstructure K hpK hp hbound a.1 ha).carrier r := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact mem_exponentGeneratorSubstructure
    K hpK hp hbound localization hμ hessential hqe hsat hhom hcountable a ha

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem exponentGeneratorSubstructure_included_of_mem_elementarySubmodel_of_scheduled
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1)
    (D : Substructure M₀) (hD : D.IsElementary)
    [∀ s, CompleteSpace (D.toPrestructure.Carrier s)] (haD : a ∈ D.carrier r) :
    Substructure.Included (exponentGeneratorSubstructure K hpK hp hbound a.1 ha) D := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact exponentGeneratorSubstructure_included_of_mem_elementarySubmodel
    K hpK hp hbound localization hμ hessential hqe hsat hhom hcountable a ha D hD haD

include hbound in
/-- The proved scheduled theory supplies the uniform quantifier elimination input. -/
theorem exponentGeneratorSubstructure_isElementary_iff_atomless_fullSupport_of_scheduled
    (hM : Theory.Models (Axioms2.theory parameters K) M₀)
    (a : p.Space μ) (ha : 0 ≤ a) :
    (exponentGeneratorSubstructure K hpK hp hbound a ha).IsElementary ↔
      IsAtomlessMeasure λ(a) ∧ (λ(a)).support = univ := by
  have hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v}
      (Axioms2.theory parameters K) := scheduled_hasUniformQuantifierElimination hbound
  exact exponentGeneratorSubstructure_isElementary_iff_atomless_fullSupport
    K hpK hp hbound hM hqe a ha

end

end ConditionalKernelsNondividing
