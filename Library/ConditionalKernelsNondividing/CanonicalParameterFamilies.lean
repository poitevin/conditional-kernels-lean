import ConditionalKernelsNondividing.CountableQuotientStationarity
import ConditionalKernelsNondividing.ImaginarySliceBase

/-! Actual imaginary canonical-parameter families and their interdefinability with real stabilizer bases. -/

namespace ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

/-- The canonical parameter of each formula section, collected as a many-sorted family. -/
def canonicalParameterFamily : (s : (signature R.schema).SortType) → Set ((V).Carrier s)
  | .inl _ => ∅
  | .inr θ => {R.canonicalParameter θ}

/-- Fixing the actual canonical-parameter family is equivalent to preserving the real global type.
Every automorphism of the completed quotient expansion is covered, by real restriction. -/
theorem fixes_canonicalParameterFamily_iff (τ : Isomorphism R.expansion R.expansion) :
    τ.Fixes R.canonicalParameterFamily ↔
      ∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s a =>
          restrictAutomorphism R.schema R.distances R.approximates τ s a)) = q.1 φ := by
  have hfamily : τ.Fixes R.canonicalParameterFamily ↔
      ∀ θ, τ (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ := by
    constructor
    · intro h θ
      exact h (.inr θ) (R.canonicalParameter θ) (Set.mem_singleton _)
    · intro h s a ha
      cases s with
      | inl r => exact False.elim ha
      | inr θ =>
        have he : a = R.canonicalParameter θ := ha
        subst a
        exact h θ
  refine hfamily.trans ?_
  have h := R.fixes_canonicalBase_iff (restrictAutomorphism R.schema R.distances R.approximates τ)
  change (∀ θ,
    mapAutomorphism R.schema R.distances R.approximates R.distances_isPseudometric
      (restrictAutomorphism R.schema R.distances R.approximates τ)
        (.inr θ) (R.canonicalParameter θ) = R.canonicalParameter θ) ↔ _ at h
  rwa [mapAutomorphism_restrictAutomorphism] at h

set_option maxHeartbeats 1500000 in
/-- A countable real family with the global type's stabilizer is interdefinable with its
actual canonical parameters in the completed quotient expansion. Saturation, homogeneity,
and smallness of the canonical-parameter family in that expansion remain explicit. -/
theorem definableClosure_realImage_eq_canonicalParameterFamily
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated R.expansion κ) (hhom : IsStronglyHomogeneous V κ)
    (hcountable : Cardinal.aleph0 < κ)
    (S : ∀ s, Set (U.Carrier s)) [Countable (Σ s, LiftedSubsetNames U S s)]
    (hP : Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) < κ)
    (hstabilizer : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s a => σ s a)) = q.1 φ) ↔ σ.Fixes S) :
    definableClosure V (ConditionalKernelsNondividing.sortedParameterImage (M := U) (N := V)
      Sum.inl (fun _ a => a) S) = definableClosure V R.canonicalParameterFamily := by
  let T := ConditionalKernelsNondividing.sortedParameterImage (M := U) (N := V)
    Sum.inl (fun _ a => a) S
  have hT : Cardinal.mk (Σ s, LiftedSubsetNames V T s) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr
      (ConditionalKernelsNondividing.countable_liftedNames_sortedParameterImage
        (M := U) (N := V) Sum.inl (fun _ a => a) S)).trans_lt hcountable
  apply (ConditionalKernelsNondividing.definableClosure_eq_iff_same_pointwise_stabilizer
    hsat hhom hcountable.le T R.canonicalParameterFamily hT hP).mpr
  intro τ
  exact (ConditionalKernelsNondividing.fixes_sortedParameterImage_iff (M := U) (N := V)
    Sum.inl (fun _ a => a) (fun _ => Function.injective_id) S τ
      (restrictAutomorphism R.schema R.distances R.approximates τ) (fun _ _ => rfl)).trans
    ((hstabilizer (restrictAutomorphism R.schema R.distances R.approximates τ)).symm.trans
      (R.fixes_canonicalParameterFamily_iff τ).symm)

end

end ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation
