import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyRealRestriction
import ConditionalKernelsNondividing.DefinableExpansionIndiscernibles

/-! Parameter-free uniform real formulas for EVERY formula whose free
variables are real in an arbitrary completed countable quotient expansion. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open Filter

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
  (hδ : IsPseudometric F δ)

private def realOnlySubstitution {n : ℕ} (Γ : Context L n) (stage : ℕ) :
    CodeSubstitution F stage (Sum.inl ∘ Γ) Γ
  | _, .ofIndex j => fun _ => .variable (.ofIndex j)

private theorem matches_realOnlySubstitution {n : ℕ} (Γ : Context L n) (stage : ℕ)
    (a : M.Assignment Γ) :
    Matches F stage (realOnlySubstitution F Γ stage) a
      (fun j => (a j : ValueCode F M (.inl (Γ j)))) := by
  intro j
  funext i
  rfl

include hδ in
/-- Quantification over ANY real or imaginary sort is allowed. The SAME
parameter-free original formula approximates uniformly on all free real
tuples, with no stability, saturation or family-cardinality assumptions. -/
theorem hasUniformReductFormulas_realLanguage :
    (realLanguage F).HasUniformReductFormulas (expand F δ h) := by
  intro n Γ φ ε hε
  obtain ⟨stage, hs⟩ := (eventually_dist_translateFormula_lt F δ h hδ φ hε).exists
  refine ⟨translateFormula F stage (realOnlySubstitution F Γ stage) φ, fun a => ?_⟩
  exact hs (realOnlySubstitution F Γ stage) a
    (fun j => (a j : ValueCode F M (.inl (Γ j))))
    (matches_realOnlySubstitution F Γ stage a)

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
