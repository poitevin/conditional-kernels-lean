import ConditionalKernelsNondividing.UniversalStableNonforking

/-! Stationarity from ONE invariant global type over an arbitrary real
base, in the actual universal imaginary expansion. Invariant extensions
over imaginary acl(A) are derived; none are assumed over A. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} [Nonempty L.SortType] {U : Structure.{u, v, w, x} L}
  {κ : Cardinal.{max u v w x}}
  (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
  (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)
  (A : ∀ s, Set (U.Carrier s))

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => universalStructure U
local notation "E" => universalRealBase U A
local notation "D" => universalAlgebraicBase U A

variable (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
  (hD : Cardinal.mk (Σ s : (signature (family U.toPrestructure)).SortType,
    LiftedSubsetNames (universalStructure U) (universalAlgebraicBase U A) s) < κ)

omit [Nonempty L.SortType] in
include hsat hhom hκ hstable hD in
/-- The given real-base-invariant global type is nonforking in the
actual stable definability formulation over imaginary acl(A). -/
theorem invariant_has_algebraicFormulaSections
    {n : ℕ} {Ξ : Context (signature F) n} {Q : OverModel (V).toPrestructure Ξ}
    (hQ : IsInvariantOver (liftedSubsetParameter V E) Q) :
    HasDefinableFormulaSections (liftedSubsetParameter V D) Q := by
  have hinv : IsInvariantOver (liftedSubsetParameter V D) Q := by
    intro σ hfix φ
    exact hQ σ (fun s name => hfix s (subsetNameInclusion (subset_algebraicClosure V E) s name)) φ
  exact hasDefinableFormulaSections_of_invariant_of_stable
    (hasStableFormulas_expand F δ h hδ hstable) (isSaturated_expansion hsat hκ)
    (isStronglyHomogeneous_expansion hsat hhom hκ) hκ.le hD hinv

include hsat hhom hκ hstable hA hD in
/-- Every ordinary nondividing extension of the base type of ONE
real-base-invariant global Q equals its restriction. The larger right
base may contain arbitrary mixed parameters. -/
theorem existsUnique_nondividingExtension_of_realBaseInvariant
    {n : ℕ} {Ξ : Context (signature F) n}
    {B : ∀ s, Set ((V).Carrier s)} (hEB : ∀ s, E s ⊆ B s)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames V B s) < κ)
    {Q : OverModel (V).toPrestructure Ξ}
    (hQ : IsInvariantOver (liftedSubsetParameter V E) Q) :
    ∃! p : CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V B) Ξ,
      subsetRestriction hEB p =
        parameterRestriction (liftedSubsetParameter V E) (V).toPrestructure (fun _ a => a) Q ∧
      DoesNotDivideOverInExtensions (liftedSubsetParameter V E) p := by
  have hsatV := isSaturated_expansion hsat hκ
  have hhomV := isStronglyHomogeneous_expansion hsat hhom hκ
  have hstableV := hasStableFormulas_expand F δ h hδ hstable
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    hsatV.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  have hE : Cardinal.mk (Σ s, LiftedSubsetNames V E s) < κ := by
    change Cardinal.mk (Σ s, LiftedSubsetNames (expandStructure F U δ h) (realBase F δ h A) s) < κ
    rw [mk_realBaseNames]
    simpa only [Cardinal.lift_id] using hA
  let restrictB : OverModel (V).toPrestructure Ξ →
      CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V B) Ξ :=
    parameterRestriction (liftedSubsetParameter V B) (V).toPrestructure (fun _ a => a)
  have hnd := CompleteTypeSpace.IsInvariantOver.restriction_doesNotDivideOverInExtensions
    hsatV hhomV hκ hE hB (liftedSubsetParameter V B) hQ
  refine ⟨restrictB Q, ⟨subsetRestriction_restrictGlobal hEB Q, hnd⟩, ?_⟩
  intro p hp
  obtain ⟨R, hR, hrB⟩ := (doesNotDivide_iff_exists_algebraicInvariantExtension
    hsat hhom hκ hstable A hA hD hB p).mp hp.2
  have hrE : parameterRestriction (liftedSubsetParameter V E) (V).toPrestructure (fun _ a => a) R =
      parameterRestriction (liftedSubsetParameter V E) (V).toPrestructure (fun _ a => a) Q :=
    ((subsetRestriction_restrictGlobal hEB R).symm.trans (congrArg (subsetRestriction hEB) hrB)).trans hp.1
  have hrD : parameterRestriction (liftedSubsetParameter V D) (V).toPrestructure (fun _ a => a) R =
      parameterRestriction (liftedSubsetParameter V D) (V).toPrestructure (fun _ a => a) Q :=
    eq_restrictGlobal_algebraicClosure_of_invariant hsatV hhomV hκ.le E hE hD hQ
      ((subsetRestriction_restrictGlobal (subset_algebraicClosure V E) R).trans hrE)
  have hQD : IsInvariantOver (liftedSubsetParameter V D) Q := by
    intro σ hfix φ
    exact hQ σ (fun s name => hfix s (subsetNameInclusion (subset_algebraicClosure V E) s name)) φ
  have heq : R = Q := eq_of_invariant_of_restriction_eq_of_stable hsatV hhomV hκ.le hD hstableV
    (HasInvariantExtensions.exists_definableExtension hsatV hhomV hκ.le hD hstableV
      (hasInvariantExtensions_algebraicClosure hsat hhom hκ hstable A hA hD)) hR hQD hrD
  exact hrB.symm.trans (congrArg restrictB heq)

include hsat hhom hκ hstable hA hD in
/-- In particular, the SAME unique imaginary interpretation of an
original real A-invariant global type controls all ordinary nondividing
extensions over larger small mixed bases in the universal expansion. -/
theorem interpretedInvariant_existsUnique_nondividingExtension
    {n : ℕ} {Γ : Context L n}
    {B : ∀ s, Set ((V).Carrier s)} (hEB : ∀ s, E s ⊆ B s)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames V B s) < κ)
    (q : OverModel U.toPrestructure Γ)
    (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    ∃! p : CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V B) (Sum.inl ∘ Γ),
      subsetRestriction hEB p =
        parameterRestriction (liftedSubsetParameter V E) (V).toPrestructure (fun _ a => a)
          (interpretType F δ h hδ q) ∧
      DoesNotDivideOverInExtensions (liftedSubsetParameter V E) p :=
  existsUnique_nondividingExtension_of_realBaseInvariant hsat hhom hκ hstable A hA hD hEB hB
    (isInvariantOver_realBase_interpretType F δ h hδ hq)

omit [Nonempty L.SortType] in
include hsat hhom hκ hA hD in
/-- The invariant global type's base type has only ONE extension to
actual imaginary acl(A), including arbitrary mixed object contexts. -/
theorem eq_algebraicRestriction_of_realBaseInvariant
    {n : ℕ} {Ξ : Context (signature F) n} {Q : OverModel (V).toPrestructure Ξ}
    (hQ : IsInvariantOver (liftedSubsetParameter V E) Q)
    {p : CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V D) Ξ}
    (hp : subsetRestriction (subset_algebraicClosure V E) p =
      parameterRestriction (liftedSubsetParameter V E) (V).toPrestructure (fun _ a => a) Q) :
    p = parameterRestriction (liftedSubsetParameter V D) (V).toPrestructure (fun _ a => a) Q := by
  have hsatV := isSaturated_expansion hsat hκ
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    hsatV.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  have hE : Cardinal.mk (Σ s, LiftedSubsetNames V E s) < κ := by
    change Cardinal.mk (Σ s, LiftedSubsetNames (expandStructure F U δ h) (realBase F δ h A) s) < κ
    rw [mk_realBaseNames]
    simpa only [Cardinal.lift_id] using hA
  exact eq_restrictGlobal_algebraicClosure_of_invariant hsatV
    (isStronglyHomogeneous_expansion hsat hhom hκ) hκ.le E hE hD hQ hp

end
end ContinuousLogic.CountableImaginaryFamily
