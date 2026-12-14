import Axioms2.LocalizedNecessity
import Axioms2.ModelCharacterization
import Axioms2.Reconstruction

/-! The many-ball characterization in `thm:direct-main`. -/

namespace Axioms2

open ContinuousLogic MeasureTheory Set Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section

universe v

/-- A complete many-ball structure presents an atomless Nakano lattice with
the prescribed exponent range if it is isomorphic to such a canonical model. -/
def HasAtomlessNakanoPresentation (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (M : Structure.{0, 0, 0, v} (nakanoSignature parameters)) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (p : @Exponent Ω m),
    letI := m
    ∃ _ : StrictLocalization.{v, v} μ,
      ∃ hparameters : parameters.Compatible p,
        IsAtomlessMeasure μ ∧ interval.Contains p ∧
          p.HasEssentialRange μ (Icc interval.lower interval.upper) ∧
          Nonempty (Isomorphism M.toPrestructure
            (standardNakanoStructure parameters p μ hparameters).toPrestructure)

/-- The characterization of complete models of the scheduled Nakano theory.
The language bound is the manuscript's assumption on the fixed parameter
`k₀`. -/
theorem models_iff_hasAtomlessNakanoPresentation
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (M : Structure.{0, 0, 0, v} (nakanoSignature parameters))
    [∀ n, CompleteSpace (M.Carrier n)] :
    Theory.Models (theory parameters interval) M.toPrestructure ↔
      HasAtomlessNakanoPresentation parameters interval M := by
  constructor
  · intro hM
    let hCore := models_reconstructionTheory_of_models hM
    let R := modelGlobalNakanoRepresentation hCore
    letI := R.measurable
    have hp : parameters.Compatible R.exponent := by
      change (2 : ℝ≥0∞) ^ R.exponent.upper ≤ (parameters.k₀ : ℝ≥0∞)
      rw [R.upper_eq]
      exact hbound
    have hi : interval.Contains R.exponent := by
      unfold WeightedDefect.ExponentInterval.Contains
      rw [R.lower_eq, R.upper_eq]
      exact ⟨le_rfl, le_rfl⟩
    exact ⟨R.carrier, R.measurable, R.measure, R.exponent, R.localization, hp,
      modelGlobalNakano_atomless hM, hi, modelGlobalNakano_hasEssentialRange hM,
      ⟨modelCanonicalNakanoIsomorphism hCore hp⟩⟩
  · rintro ⟨Ω, m, μ, p, D, hp, hμ, hi, he, ⟨f⟩⟩
    letI := m
    exact ((ElementaryEmbedding.ofIsomorphism f).models_iff _).mpr
      (strictlyLocalizable_standard_models parameters p μ hp D interval hμ hi he)

end
end Axioms2
