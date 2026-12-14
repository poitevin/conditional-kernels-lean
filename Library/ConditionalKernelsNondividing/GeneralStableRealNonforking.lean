import ConditionalKernelsNondividing.UniversalRealNondividingTransfer

/-! GENERAL source-language nonforking equals ordinary nondividing.
The left side is the RAW real source definition, not an expanded-language
substitute; the right side uses actual universal imaginary acl(A). -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} [Nonempty L.SortType] {U : Structure.{u, v, w, x} L}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => universalStructure U

/-- Ordinary source nondividing is exactly the stable definability
formulation over ACTUAL imaginary algebraic closure, with ONE GLOBAL
extension of the ENTIRE type. No geometric, weak-code, schema-size,
invariant-extension or acl=dcl hypothesis is supplied. -/
theorem real_doesNotDivide_iff_exists_algebraicDefinableExtension
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (universalAlgebraicBase U A) s) < κ)
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ s, Names s → U.Carrier s)
    (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {n : ℕ} {Γ : Context L n} (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter U A) p ↔
      ∃ Q : OverModel (V).toPrestructure (Sum.inl ∘ Γ),
        HasDefinableFormulaSections (liftedSubsetParameter V (universalAlgebraicBase U A)) Q ∧
        parameterRestriction parameter U.toPrestructure (fun _ a => a) (restrictRealType F δ h Q) = p := by
  have hnamesV : Cardinal.mk (Σ s, realNames F Names s) < κ := by
    rw [mk_realNames]
    simpa only [Cardinal.lift_id] using hnames
  constructor
  · intro hnd
    obtain ⟨pE, hpE⟩ := restrictRealNamedType_surjective F δ h parameter p
    have hndE := (doesNotDivideInExtensions_actualRealBase_iff hsat hκ A hA parameter hnames pE).mpr
      (by simpa only [hpE] using hnd)
    obtain ⟨Q, hQ, hr⟩ := (doesNotDivide_iff_exists_algebraicDefinableExtension
      hsat hhom hκ hstable A hA hD hnamesV pE).mp hndE
    refine ⟨Q, hQ, ?_⟩
    exact (restrictRealNamedType_parameterRestriction F δ h parameter Q).symm.trans
      ((congrArg (restrictRealNamedType F δ h parameter) hr).trans hpE)
  · rintro ⟨Q, hQ, hr⟩
    let pE := parameterRestriction (realParameter F δ h parameter) (V).toPrestructure (fun _ a => a) Q
    have hndE := (doesNotDivide_iff_exists_algebraicDefinableExtension
      hsat hhom hκ hstable A hA hD hnamesV pE).mpr ⟨Q, hQ, rfl⟩
    have hnd := (doesNotDivideInExtensions_actualRealBase_iff hsat hκ A hA parameter hnames pE).mp hndE
    have hrestriction : restrictRealNamedType F δ h parameter pE = p :=
      (restrictRealNamedType_parameterRestriction F δ h parameter Q).trans hr
    exact hrestriction ▸ hnd

end
end ContinuousLogic.CountableImaginaryFamily
