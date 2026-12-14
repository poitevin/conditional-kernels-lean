import ConditionalKernelsNondividing.CanonicalParameterAlgebraicity
import ConditionalKernelsNondividing.AlgebraicBaseDefinitions
import ConditionalKernelsNondividing.CountableQuotientStability

/-! Definitions over canonical parameters and their algebraic closure.

The interpreted global type is invariant over its actual canonical family.
When the source saturation cardinal dominates the formula-schema family,
stable definability descends to that family. Enlarging the parameter set
then gives definitions over the algebraic closure obtained from compact
invariant families, without an invariant-extension or weak-code hypothesis.
-/

namespace ContinuousLogic.CompleteTypeSpace

open Set
open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x y

namespace CanonicalBaseRepresentation

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

/-- Every automorphism fixing the actual canonical-parameter family fixes
the interpreted global type, including automorphisms of the whole expansion. -/
theorem isInvariantOver_canonicalParameterFamily_interpretedType :
    IsInvariantOver (liftedSubsetParameter V R.canonicalParameterFamily) R.interpretedType := by
  intro τ hτ φ
  have hfix : τ.Fixes R.canonicalParameterFamily :=
    fun s a ha => hτ s (ULift.up ⟨a, ha⟩)
  let σ := restrictAutomorphism R.schema R.distances R.approximates τ
  have hlift : R.liftAutomorphism σ = τ :=
    mapAutomorphism_restrictAutomorphism R.schema R.distances R.approximates
      R.distances_isPseudometric τ
  have hcanon (θ : FormulaSchema Γ) :
      R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ :=
    (congrArg (fun ρ => ρ (.inr θ) (R.canonicalParameter θ)) hlift).trans
      (hfix (.inr θ) (R.canonicalParameter θ) (mem_singleton _))
  have hfixed := R.fixes_interpretedType_of_fixes_canonicalBase σ hcanon
  rw [hlift] at hfixed
  have hv := congrArg (fun p => p.1 φ) hfixed
  simpa only [pullbackAlong_val, CompleteTypeProfile.restrictParameters] using hv

/-- A small actual canonical family defines the entire interpreted global
type. Expanded stability, saturation, and homogeneity come from the source. -/
theorem hasDefinableFormulaSections_interpretedType_canonicalParameters
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (hschemas : Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) < κ) :
    HasDefinableFormulaSections (liftedSubsetParameter V R.canonicalParameterFamily) R.interpretedType := by
  exact hasDefinableFormulaSections_of_invariant_of_stable
    (hasStableFormulas_expand R.schema R.distances R.approximates R.distances_isPseudometric hstable)
    (R.isSaturated_expansion hsat hκ) (R.isStronglyHomogeneous_expansion hsat hhom hκ)
    hκ.le (R.canonicalParameterFamily_small_iff.mpr hschemas)
    R.isInvariantOver_canonicalParameterFamily_interpretedType

/-- Definitions over the canonical family can be enlarged to any containing
parameter set, with no cardinality bound on the latter set. -/
theorem hasDefinableFormulaSections_interpretedType_of_canonicalParameters_subset
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (hschemas : Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) < κ)
    (B : ∀ s, Set ((V).Carrier s)) (hCB : ∀ s, R.canonicalParameterFamily s ⊆ B s) :
    HasDefinableFormulaSections (liftedSubsetParameter V B) R.interpretedType :=
  (R.hasDefinableFormulaSections_interpretedType_canonicalParameters
    hsat hhom hκ hstable hschemas).reindexParameters
    (subsetNameInclusion hCB) (fun _ _ => rfl)

end CanonicalBaseRepresentation

/-- Without a supplied weak code or invariant-extension hypothesis, a type
over a small parameter range extends globally and has definitions over the
actual algebraic closure in its constructed canonical expansion. The source
cardinal must also dominate its formula-schema family. -/
theorem exists_algebraicDefinable_extension_in_canonicalExpansion
    {L : Signature.{u, v, w}} [Nonempty L.SortType] {U : Structure.{u, v, w, x} L}
    {n : ℕ} {Γ : Context L n} {Names : L.SortType → Type y}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (hschemas : Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) < κ)
    (base : ∀ sort, Names sort → U.Carrier sort)
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U (fun sort => range (base sort)) s) < κ)
    (p : CompleteTypeSpace U.toPrestructure base Γ) :
    ∃ (q : OverModel U.toPrestructure Γ) (R : CanonicalBaseRepresentation q),
      parameterRestriction base U.toPrestructure (fun _ a => a) q = p ∧
      HasDefinableFormulaSections
        (liftedSubsetParameter
          (expandStructure R.schema U R.distances R.approximates)
          (algebraicClosure
            (expandStructure R.schema U R.distances R.approximates)
            (realBase R.schema R.distances R.approximates (fun sort => range (base sort)))))
        R.interpretedType := by
  obtain ⟨q, R, hrestrict, hcanonical⟩ :=
    exists_global_extension_with_algebraic_canonicalParameters hsat hhom hκ hstable base hsmall p
  exact ⟨q, R, hrestrict,
    R.hasDefinableFormulaSections_interpretedType_of_canonicalParameters_subset
      hsat hhom hκ hstable hschemas _ hcanonical⟩

end

end ContinuousLogic.CompleteTypeSpace
