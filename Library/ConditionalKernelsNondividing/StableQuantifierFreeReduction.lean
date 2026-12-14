import NakanoFoundations.StableRelationLimits
import ConditionalKernelsNondividing.StableTypeUniqueness
import ConditionalKernelsNondividing.ScheduledQuantifierElimination

/-! Uniform QE reduces the project's full actual formula stability
property to stability of the actual quantifier-free formula schemas.
No stability of those qf schemas is asserted here. -/

namespace ContinuousLogic.CompleteTypeSpace

open ContinuousLogic

universe u v w x

/-- Stability of just the qf schemas in the original typed language. -/
def HasStableQuantifierFreeFormulas {L : Signature.{u, v, w}}
    (M : Prestructure.{u, v, w, x} L) : Prop :=
  ∀ (n : ℕ) (Γ : Context L n) (θ : FormulaSchema Γ), θ.formula.formula.IsQuantifierFree →
    IsStableRelation (fun (a : M.Assignment Γ) (b : M.Assignment θ.domain) =>
      θ.formula.value M (fun _ v => v.lookup b) a)

/-- Existing stable formulas restrict to the qf fragment. -/
theorem HasStableFormulas.quantifierFree {L : Signature.{u, v, w}}
    {M : Prestructure.{u, v, w, x} L} (hstable : HasStableFormulas M) :
    HasStableQuantifierFreeFormulas M := fun n Γ θ _ => hstable n Γ θ

/-- Uniform QE and qf stability imply full stability, preserving the
actual formula-schema variable/parameter assignment and every original sort. -/
theorem hasStableFormulas_of_uniformQE
    {L : Signature.{u, v, w}} {T : Theory L} {M : Prestructure.{u, v, w, x} L}
    (hM : T.Models M) (hqe : Theory.HasUniformQuantifierElimination.{u, v, w, x} T)
    (hqf : HasStableQuantifierFreeFormulas M) : HasStableFormulas M := by
  intro n Γ θ
  apply IsStableRelation.of_uniform_approximations
  intro ε hε
  obtain ⟨body, hbody, hclose⟩ := hqe θ.formula.formula hε
  let approximation : FormulaSchema Γ :=
    { arity := θ.arity
      domain := θ.domain
      formula :=
        { formulaArity := θ.formula.formulaArity
          formulaDomain := θ.formula.formulaDomain
          source := θ.formula.source
          formula := body } }
  refine ⟨fun a b => approximation.formula.value M (fun _ v => v.lookup b) a,
    hqf n Γ approximation hbody, ?_⟩
  intro a b
  have h := hclose M hM (θ.formula.assignment M (fun _ v => v.lookup b) a)
  change |(θ.formula.formula.realize M
      (θ.formula.assignment M (fun _ v => v.lookup b) a) : ℝ) -
    (body.realize M (θ.formula.assignment M (fun _ v => v.lookup b) a) : ℝ)| < ε
  simpa only [abs_sub_comm] using h

end ContinuousLogic.CompleteTypeSpace

namespace ConditionalKernelsNondividing

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Nakano.ContinuousLogic
open scoped ENNReal

universe v

/-- For scheduled Nakano models the only remaining stability obligation
is the qf fragment; the QE input is supplied by the proved theorem. -/
theorem scheduled_hasStableFormulas_iff_quantifierFree
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    {M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters)}
    (hM : Theory.Models (Axioms2.theory parameters interval) M)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞)) :
    HasStableFormulas M ↔ HasStableQuantifierFreeFormulas M :=
  ⟨HasStableFormulas.quantifierFree,
    hasStableFormulas_of_uniformQE hM (scheduled_hasUniformQuantifierElimination hbound)⟩

end ConditionalKernelsNondividing
