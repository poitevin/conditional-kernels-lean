import NakanoLattices.Nondividing.StableStationarity

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => universalStructure U
local notation "D[" A "]" => universalAlgebraicBase U A
local notation "Names[" A "]" => LiftedSubsetNames U A
local notation "param[" A "]" => liftedSubsetParameter U A
local notation "Global" => OverModel U.toPrestructure Γ
local notation "ImaginaryGlobal" => OverModel (V).toPrestructure (Sum.inl ∘ Γ)
local notation "restrictReal" => restrictRealType F δ h
local notation "interpretReal" => interpretType F δ h hδ

local notation "res[" A "]" => parameterRestriction (domain := Γ) (param[A]) U.toPrestructure (fun _ a => a)
local notation "invD[" A "]" => IsInvariantOver (liftedSubsetParameter V (D[A]))

variable [Nonempty L.SortType] {κ : Cardinal.{max u v w x}}
  (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
  (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)
  {A B : ∀ s, Set (U.Carrier s)} (hAB : ∀ s, A s ⊆ B s)
  (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ) (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
  (hD : Cardinal.mk (Σ s, LiftedSubsetNames (universalStructure U) (universalAlgebraicBase U A) s) < κ)

include hsat hhom hκ hstable hA hB hD

/-- Lemma 7.4. The tests in elementary extensions detect precisely those
types admitting a global extension invariant over the imaginary algebraic base. -/
theorem paper_nonforking_iff_nondividing (p : CompleteTypeSpace U.toPrestructure (param[B]) Γ) :
    (∃ Q : ImaginaryGlobal, invD[A] Q ∧ res[B] (restrictReal Q) = p) ↔
      DoesNotDivideOverInExtensions (param[A]) p :=
  (real_passesAmbientFiniteClosedConjunctionTests_iff_exists_algebraicInvariantExtension
    hsat hhom hκ hstable A hA hD (param[B]) hB p).symm.trans
      (passesAmbientFiniteClosedConjunctionTests_iff_inExtensions hsat hhom hκ hA hB (param[A]) p)

/-- Theorem 7.5. Uniqueness over the algebraic base, uniqueness of the
global nonforking extension, and its consequence over the real set B. -/
theorem paper_stationarity {q : Global} (hq : IsInvariantOver (param[A]) q) :
    (∃! p : CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V (D[A])) (Sum.inl ∘ Γ),
      restrictAlgebraicTypeToRealBase A p = res[A] q) ∧
    (∃! Q : ImaginaryGlobal, res[A] (restrictReal Q) = res[A] q ∧ invD[A] Q) ∧
    ∀ p : CompleteTypeSpace U.toPrestructure (param[B]) Γ, subsetRestriction hAB p = res[A] q →
      (DoesNotDivideOverInExtensions (param[A]) p ↔ p = res[B] q) := by
  have uniqueGlobal := real_existsUnique_global_nonforkingExtension_of_invariant
    hsat hhom hκ hstable A hA hD q hq
  refine ⟨real_existsUnique_algebraicRestriction_of_invariant hsat hhom hκ A hA hD q hq,
    uniqueGlobal, ?_⟩
  intro p hp
  have hr : restrictReal (interpretReal q) = q := restrictRealType_interpretType F δ h hδ q
  have hi : invD[A] (interpretReal q) :=
    (realInvariant_interpreted_algebraicFormulaSections hsat hhom hκ hstable A hD q hq).isInvariantOver
  rw [← paper_nonforking_iff_nondividing hsat hhom hκ hstable hA hB hD p]
  constructor
  · rintro ⟨Q, hQ, hrB⟩
    have hrA : res[A] (restrictReal Q) = res[A] q :=
      (subsetRestriction_restrictGlobal hAB (restrictReal Q)).symm.trans
        ((congrArg (subsetRestriction hAB) hrB).trans hp)
    have he : Q = interpretReal q :=
      uniqueGlobal.unique ⟨hrA, hQ⟩ ⟨congrArg (res[A]) hr, hi⟩
    exact hrB.symm.trans (congrArg (res[B]) ((congrArg (restrictReal) he).trans hr))
  · exact fun he => ⟨interpretReal q, hi, (congrArg (res[B]) hr).trans he.symm⟩

end
end ContinuousLogic.CountableImaginaryFamily
