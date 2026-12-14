import ConditionalKernelsNondividing.UniversalAlgebraicMixedExtensions
import ConditionalKernelsNondividing.NondividingAlgebraicBase
import ConditionalKernelsNondividing.StableExactConditions

/-! General stable stationarity and ordinary nondividing over actual
imaginary algebraic closure in the fixed universal expansion. All finite
mixed invariant-extension existence is derived from the real source. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

abbrev universalStructure {L : Signature.{u, v, w}} (U : Structure.{u, v, w, x} L) :=
  expandStructure (family U.toPrestructure) U (distances U.toPrestructure) (approximates U.toPrestructure)

def universalRealBase {L : Signature.{u, v, w}} (U : Structure.{u, v, w, x} L)
    (A : ∀ s, Set (U.Carrier s)) : ∀ s, Set ((universalStructure U).Carrier s) :=
  realBase (family U.toPrestructure) (distances U.toPrestructure) (approximates U.toPrestructure) A

def universalAlgebraicBase {L : Signature.{u, v, w}} (U : Structure.{u, v, w, x} L)
    (A : ∀ s, Set (U.Carrier s)) : ∀ s, Set ((universalStructure U).Carrier s) :=
  algebraicClosure (universalStructure U) (universalRealBase U A)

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

include hsat hhom hκ hstable hA hD in
/-- EVERY finite mixed type over actual imaginary acl(A) has exactly
one invariant global extension. No invariant-existence premise or
equality between algebraic and definable closure occurs. -/
theorem existsUnique_invariantExtension_algebraicClosure
    {n : ℕ} {Ξ : Context (signature F) n}
    (p : CompleteTypeSpace (V).toPrestructure (liftedSubsetParameter V D) Ξ) :
    ∃! Q : OverModel (V).toPrestructure Ξ,
      IsInvariantOver (liftedSubsetParameter V D) Q ∧
      parameterRestriction (liftedSubsetParameter V D) (V).toPrestructure (fun _ a => a) Q = p :=
  existsUnique_invariantExtension (isSaturated_expansion hsat hκ)
    (isStronglyHomogeneous_expansion hsat hhom hκ) hκ.le hD
    (hasStableFormulas_expand F δ h hδ hstable)
    (hasInvariantExtensions_algebraicClosure hsat hhom hκ hstable A hA hD) p

include hsat hhom hκ hstable hA hD in
/-- Ordinary nondividing over the original real base is equivalent to
a GLOBAL extension invariant over ACTUAL imaginary acl(A). All finite
mixed object and parameter contexts are included. -/
theorem doesNotDivide_iff_exists_algebraicInvariantExtension
    {n : ℕ} {Ξ : Context (signature F) n}
    {Names : (signature F).SortType → Type (max u v w x)}
    (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {parameter : ∀ s, Names s → (V).Carrier s}
    (p : CompleteTypeSpace (V).toPrestructure parameter Ξ) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter V E) p ↔
      ∃ Q : OverModel (V).toPrestructure Ξ,
        IsInvariantOver (liftedSubsetParameter V D) Q ∧
        parameterRestriction parameter (V).toPrestructure (fun _ a => a) Q = p := by
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    (isSaturated_expansion hsat hκ).completeSpace_carrier
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  exact (doesNotDivideOverInExtensions_iff_algebraicClosureBase E p).trans
    (doesNotDivideOverInExtensions_iff_exists_invariantExtension_of_hasInvariantExtensions
      (isSaturated_expansion hsat hκ) (isStronglyHomogeneous_expansion hsat hhom hκ)
      hκ hD (hasStableFormulas_expand F δ h hδ hstable)
      (hasInvariantExtensions_algebraicClosure hsat hhom hκ hstable A hA hD) hnames p)

include hsat hhom hκ hstable hA hD in
/-- The stable definability formulation of nonforking is EXACTLY ordinary
nondividing, and supplies a single global extension of the whole type.
Definitions use actual imaginary acl(A), not an arbitrary supplied set. -/
theorem doesNotDivide_iff_exists_algebraicDefinableExtension
    {n : ℕ} {Ξ : Context (signature F) n}
    {Names : (signature F).SortType → Type (max u v w x)}
    (hnames : Cardinal.mk (Σ s, Names s) < κ)
    {parameter : ∀ s, Names s → (V).Carrier s}
    (p : CompleteTypeSpace (V).toPrestructure parameter Ξ) :
    DoesNotDivideOverInExtensions (liftedSubsetParameter V E) p ↔
      ∃ Q : OverModel (V).toPrestructure Ξ,
        HasDefinableFormulaSections (liftedSubsetParameter V D) Q ∧
        parameterRestriction parameter (V).toPrestructure (fun _ a => a) Q = p := by
  have hcriterion := doesNotDivide_iff_exists_algebraicInvariantExtension
    hsat hhom hκ hstable A hA hD hnames p
  have hdefs : ∀ Q : OverModel (V).toPrestructure Ξ,
      IsInvariantOver (liftedSubsetParameter V D) Q ↔
        HasDefinableFormulaSections (liftedSubsetParameter V D) Q := fun _ =>
    isInvariantOver_iff_hasDefinableFormulaSections (isSaturated_expansion hsat hκ)
      (isStronglyHomogeneous_expansion hsat hhom hκ) hκ.le hD
      (hasStableFormulas_expand F δ h hδ hstable)
  exact hcriterion.trans ⟨fun ⟨Q, hQ, hr⟩ => ⟨Q, (hdefs Q).mp hQ, hr⟩,
    fun ⟨Q, hQ, hr⟩ => ⟨Q, (hdefs Q).mpr hQ, hr⟩⟩

end
end ContinuousLogic.CountableImaginaryFamily
