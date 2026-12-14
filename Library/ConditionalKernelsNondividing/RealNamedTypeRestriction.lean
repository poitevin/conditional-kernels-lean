import ConditionalKernelsNondividing.RealParameterQuotientApproximation
import ConditionalKernelsNondividing.SignatureRestrictionNaturality

/-! Restriction and unique lifting of ORIGINAL named real types. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)
  {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
  {Names : L.SortType → Type z} (parameter : ∀ s, Names s → M.Carrier s)
  {n : ℕ} {Γ : Context L n}

def restrictRealNamedType
    (p : CompleteTypeSpace (expand F δ h) (realParameter F δ h parameter) (Sum.inl ∘ Γ)) :
    CompleteTypeSpace M parameter Γ :=
  (realLanguage F).restrictType (expand F δ h) (fun _ name => name)
    (realParameter F δ h parameter) p

theorem restrictRealNamedType_surjective :
    Function.Surjective (restrictRealNamedType (Γ := Γ) F δ h parameter) :=
  (realLanguage F).restrictType_surjective (expand F δ h) (fun _ name => name)
    (realParameter F δ h parameter)

theorem restrictRealNamedType_injective (hδ : IsPseudometric F δ) :
    Function.Injective (restrictRealNamedType (Γ := Γ) F δ h parameter) := by
  apply (realLanguage F).restrictType_injective_of_uniformApproximation (expand F δ h)
    (fun _ name => name) (realParameter F δ h parameter)
  intro φ ε hε
  obtain ⟨ψ, hψ⟩ := exists_uniform_originalName_formula F δ h hδ φ hε
  exact ⟨ψ, hψ parameter⟩

/-- Real language and actual named-parameter restriction commute on
EVERY global expanded type, not only on internally realized tuples. -/
theorem restrictRealNamedType_parameterRestriction
    (Q : OverModel (expand F δ h) (Sum.inl ∘ Γ)) :
    restrictRealNamedType F δ h parameter
        (parameterRestriction (realParameter F δ h parameter) (expand F δ h) (fun _ a => a) Q) =
      parameterRestriction parameter M (fun _ a => a) (restrictRealType F δ h Q) :=
  (realLanguage F).restrictType_parameterRestriction (expand F δ h)
    (realParameter F δ h parameter) (fun _ a => a) Q

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
