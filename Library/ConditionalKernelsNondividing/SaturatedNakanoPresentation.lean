import Axioms2.Characterization
import ContinuousLogic.Elementary.Completion
import ContinuousLogic.Elementary.TransfiniteZigzag
import ContinuousLogic.Types.AlgebraicTransitivity

/-! Every model, including an incomplete or unseparated prestructure, has
an elementary embedding into an uncountably saturated canonical atomless
Nakano presentation. This construction does not assume QE or stability. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

/-- A saturated canonical presentation can be constructed from any model
of the scheduled theory without source completeness or separation. -/
theorem exists_elementaryEmbedding_into_saturated_nakano
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (hM : Theory.Models (Axioms2.theory parameters interval) M)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 < κ) :
    ∃ (Ω : Type v) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (p : @Exponent Ω mΩ),
      letI := mΩ
      ∃ _D : Axioms2.StrictLocalization.{v, v} μ, ∃ hp : parameters.Compatible p,
        IsAtomlessMeasure μ ∧ interval.Contains p ∧
        p.HasEssentialRange μ (Icc interval.lower interval.upper) ∧
        ∃ _e : ElementaryEmbedding M (standardNakanoStructure parameters p μ hp).toPrestructure,
          IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ := by
  let theory := Axioms2.theory parameters interval
  let complete := M.completion
  let initial := M.completionElementaryEmbedding
  have hcomplete : Theory.Models theory complete.toPrestructure :=
    (initial.models_iff theory).mp hM
  let U := HomogeneousChainConstruction.universalDomain complete theory hcomplete κ hκ.le
  let inclusion := HomogeneousChainConstruction.universalDomainEmbedding complete theory hcomplete κ hκ.le
  letI : ∀ r, CompleteSpace (U.model.Carrier r) :=
    U.saturated.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  obtain ⟨Ω, mΩ, μ, p, D, hp, hμ, hi, he, ⟨iso⟩⟩ :=
    (Axioms2.models_iff_hasAtomlessNakanoPresentation hbound U.model).mp U.models
  letI : MeasurableSpace Ω := mΩ
  refine ⟨Ω, mΩ, μ, p, D, hp, hμ, hi, he, ?_⟩
  exact ⟨(ElementaryEmbedding.ofIsomorphism iso).comp (inclusion.comp initial),
    U.saturated.of_isomorphism iso⟩

end
end ConditionalKernelsNondividing
