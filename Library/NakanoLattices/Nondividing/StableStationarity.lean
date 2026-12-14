import NakanoLattices.Nondividing.DividingTests
import ConditionalKernelsNondividing.ClosureCardinalBounds
import ConditionalKernelsNondividing.GeneralStableRealBridge

/-! Stable nonforking and the interpretation of real types in metric imaginaries. -/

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

/-- A saturation cardinal above the bound from the expanded language and
the original real base also bounds the full imaginary algebraic closure. -/
theorem universalAlgebraicBase_small_of_parameterBound {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ)
    (A : ∀ s, Set (U.Carrier s))
    (hbound : closureParameterBound V (universalRealBase U A) < κ) :
    Cardinal.mk (Σ s, LiftedSubsetNames V (D[A]) s) < κ := by
  letI : ∀ s, CompleteSpace ((V).Carrier s) := (isSaturated_expansion hsat hκ).completeSpace_carrier
    (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  exact (cardinal_liftedNames_algebraicClosure_le_parameterBound V (universalRealBase U A)).trans_lt hbound

/-- Proposition 9.8 for real types. Nondividing in the original language is
equivalent to the existence of one complete global extension in the metric
imaginary expansion invariant over the actual imaginary algebraic closure. -/
theorem real_passesAmbientFiniteClosedConjunctionTests_iff_exists_algebraicInvariantExtension
    [Nonempty L.SortType] {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s)) (hA : Cardinal.mk (Σ s, Names[A] s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (D[A]) s) < κ)
    {Names : L.SortType → Type (max u v w x)} (parameter : ∀ s, Names s → U.Carrier s)
    (hnames : Cardinal.mk (Σ s, Names s) < κ) (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    PassesAmbientFiniteClosedConjunctionTests (param[A]) p ↔
      ∃ Q : ImaginaryGlobal,
        IsInvariantOver (liftedSubsetParameter V (D[A])) Q ∧
        parameterRestriction parameter U.toPrestructure (fun _ a => a) (restrictReal Q) = p := by
  have htest := passesAmbientFiniteClosedConjunctionTests_iff_inExtensions hsat hhom hκ hA hnames (param[A]) p
  have hcriterion := real_doesNotDivide_iff_exists_algebraicDefinableExtension
    hsat hhom hκ hstable A hA hD parameter hnames p
  have hdefinitions (Q : ImaginaryGlobal) :
      IsInvariantOver (liftedSubsetParameter V (D[A])) Q ↔
        HasDefinableFormulaSections (liftedSubsetParameter V (D[A])) Q :=
    isInvariantOver_iff_hasDefinableFormulaSections (isSaturated_expansion hsat hκ)
      (isStronglyHomogeneous_expansion hsat hhom hκ) hκ.le hD
      (hasStableFormulas_expand F δ h hδ hstable)
  exact htest.trans (hcriterion.trans
    ⟨fun ⟨Q, hQ, hr⟩ => ⟨Q, (hdefinitions Q).mpr hQ, hr⟩,
      fun ⟨Q, hQ, hr⟩ => ⟨Q, (hdefinitions Q).mp hQ, hr⟩⟩)

/-- Lemma 9.9. The interpretation of a complete global real type is its
unique extension to the completed real quotient expansion. -/
theorem real_globalType_existsUnique_imaginaryExtension (q : Global) :
    ∃! Q : ImaginaryGlobal, restrictReal Q = q := by
  have hq := restrictRealType_interpretType F δ h hδ q
  refine ⟨interpretReal q, hq, fun Q hQ => ?_⟩
  exact (restrictRealType_injective F δ h hδ) (hQ.trans hq.symm)

/-- The unique interpretation commutes with the lift of a real automorphism
to the completed quotient sorts. -/
theorem real_globalType_imaginaryExtension_automorphism
    (q : Global) (f : Isomorphism U.toPrestructure U.toPrestructure) :
    interpretReal (pullbackAlong (ElementaryEmbedding.ofIsomorphism f) q) =
      pullbackAlong (ElementaryEmbedding.ofIsomorphism (mapAutomorphism U.toPrestructure f))
        (interpretReal q) :=
  interpretType_pullbackAlong_automorphism F δ h hδ f q

/-- The real-parameter conclusion of Lemma 9.10, stated for a specific
extension of the base type. -/
theorem real_doesNotDivideOverInExtensions_iff_eq_invariant_restriction
    [Nonempty L.SortType] {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)
    {A B : ∀ s, Set (U.Carrier s)} (hAB : ∀ s, A s ⊆ B s)
    (hA : Cardinal.mk (Σ s, Names[A] s) < κ) (hB : Cardinal.mk (Σ s, Names[B] s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (D[A]) s) < κ)
    {q : Global} (hq : IsInvariantOver (param[A]) q)
    {p : CompleteTypeSpace U.toPrestructure (param[B]) Γ}
    (hp : subsetRestriction hAB p = parameterRestriction (param[A]) U.toPrestructure (fun _ a => a) q) :
    DoesNotDivideOverInExtensions (param[A]) p ↔
      p = parameterRestriction (param[B]) U.toPrestructure (fun _ a => a) q := by
  have hqB := hq.restriction_doesNotDivideOverInExtensions hsat hhom hκ hA hB (param[B])
  have hstat := real_existsUnique_nondividingExtension_of_invariant hsat hhom hκ hstable hAB hA hB hD q hq
  exact ⟨fun hpnd => hstat.unique ⟨hp, hpnd⟩ ⟨subsetRestriction_restrictGlobal hAB q, hqB⟩,
    fun heq => heq.symm ▸ hqB⟩

/-- The algebraic-base conclusion of Lemma 9.10. The extension to actual
imaginary algebraic closure is unique even without stability. -/
theorem real_existsUnique_algebraicRestriction_of_invariant
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, Names[A] s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V (D[A]) s) < κ)
    (q : Global) (hq : IsInvariantOver (param[A]) q) :
    ∃! p : CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V (D[A])) (Sum.inl ∘ Γ),
      restrictAlgebraicTypeToRealBase A p = parameterRestriction (param[A]) U.toPrestructure (fun _ a => a) q := by
  refine ⟨parameterRestriction (liftedSubsetParameter V (D[A])) (V).toPrestructure
    (fun _ a => a) (interpretReal q), ?_, ?_⟩
  · exact (restrictAlgebraicTypeToRealBase_global A (interpretReal q)).trans
      (congrArg (parameterRestriction (param[A]) U.toPrestructure (fun _ a => a))
        (restrictRealType_interpretType F δ h hδ q))
  · exact fun _ hp => real_eq_algebraicRestriction_of_invariant hsat hhom hκ A hA hD q hq _ hp

end
end ContinuousLogic.CountableImaginaryFamily
