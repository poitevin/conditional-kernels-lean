import ConditionalKernelsNondividing.IndexedRealRestriction
import ConditionalKernelsNondividing.RationalFormulaSections

/-! Real formula sections inside a completed quotient expansion. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} {n : ℕ} {Γ : Context L n}
    {M : Prestructure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F M) (h : Approximates F δ)

/-- Read a real formula schema with real parameter variables in the expansion. -/
def liftRealFormulaSchema (θ : FormulaSchema Γ) : FormulaSchema (L := signature F) (Sum.inl ∘ Γ) where
  arity := θ.arity
  domain := Sum.inl ∘ θ.domain
  formula := (realLanguage F).liftParameterizedFormula
    (fun _ v => (realLanguage F).liftVariable v) θ.formula

private theorem lookup_liftRealVariable {m : ℕ} {Δ : Context L m} {s : L.SortType}
    (v : Context.Variable Δ s) (b : M.Assignment Δ) :
    ((realLanguage F).liftVariable v).lookup (realAssignment F δ h b) = v.lookup b := by
  cases v
  rfl

/-- A lifted real section is precisely the section of the real restriction. -/
theorem sectionValue_liftRealFormulaSchema (θ : FormulaSchema Γ)
    (q : OverModel (expand F δ h) (Sum.inl ∘ Γ)) (b : M.Assignment θ.domain) :
    (liftRealFormulaSchema F θ).sectionValue q (realAssignment F δ h b) =
      θ.sectionValue (restrictRealType F δ h q) b := by
  change q.1 (((realLanguage F).liftParameterizedFormula
      (fun _ v => (realLanguage F).liftVariable v) θ.formula).reindexParameters
        (fun _ v => v.lookup (realAssignment F δ h b))) =
    q.1 (liftRealParameterizedFormula F δ h
      (θ.formula.reindexParameters (fun _ v => v.lookup b)))
  apply congrArg q.1
  cases θ with
  | mk m Δ formula =>
    cases formula with
    | mk k Ξ source body =>
      simp only [SignatureMorphism.liftParameterizedFormula, liftRealParameterizedFormula,
        ParameterizedFormula.reindexParameters]
      congr 1
      funext j
      cases source j with
      | «variable» v => rfl
      | parameter v =>
        exact congrArg TupleVariableSource.parameter (lookup_liftRealVariable F δ h v b)

/-- Fixation of a mixed indexed type can be checked on its real restriction. -/
theorem restrictRealIndexedType_fixed_iff (hδ : IsPseudometric F δ)
    {I : Type z} {sorts : I → L.SortType}
    (q : IndexedGlobalType (expand F δ h) (Sum.inl ∘ sorts))
    (τ : Isomorphism (expand F δ h) (expand F δ h)) :
    (∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism τ) (q.finiteType n indices) =
      q.finiteType n indices) ↔
    (∀ n indices, pullbackAlong (ElementaryEmbedding.ofIsomorphism (restrictAutomorphism F δ h τ))
      ((restrictRealIndexedType F δ h hδ q).finiteType n indices) =
        (restrictRealIndexedType F δ h hδ q).finiteType n indices) := by
  simpa only [interpretIndexedType_restrictRealIndexedType] using
    interpretIndexedType_fixed_iff F δ h hδ (restrictRealIndexedType F δ h hδ q) τ

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
