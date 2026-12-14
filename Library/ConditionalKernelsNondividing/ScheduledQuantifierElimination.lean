import ConditionalKernelsNondividing.QuantifierFreeDetermination
import ConditionalKernelsNondividing.ScheduledFormulaComparison

/-! Uniform quantifier elimination for the scheduled real Nakano theory.
The actual many-ball formulas have uniform qf approximants on all models.
The scheduled language normalization bound remains explicit. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Nakano.ContinuousLogic
open scoped ENNReal

universe v

/-- The scheduled real Nakano theory has uniform quantifier elimination
in every prescribed carrier universe, under the fixed language bound. -/
theorem scheduled_hasUniformQuantifierElimination
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞)) :
    Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval) := by
  apply hasUniformQuantifierElimination_of_semanticDetermination
  intro M N hM hN m Γ a b hbase φ
  exact nakano_realize_eq_of_quantifierFree_eq_of_models hM hN hbound a b hbase φ

/-- Every actual embedding between scheduled-theory models is elementary;
no independent QE, completeness or saturation hypothesis is required. -/
theorem scheduled_embedding_isElementary
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    {M N : Prestructure.{0, 0, 0, v} (nakanoSignature parameters)}
    (hM : Theory.Models (Axioms2.theory parameters interval) M)
    (hN : Theory.Models (Axioms2.theory parameters interval) N)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (e : Embedding M N) : e.IsElementary :=
  Theory.HasUniformQuantifierElimination.isElementary
    (scheduled_hasUniformQuantifierElimination.{v} hbound) hM hN e

end ConditionalKernelsNondividing
