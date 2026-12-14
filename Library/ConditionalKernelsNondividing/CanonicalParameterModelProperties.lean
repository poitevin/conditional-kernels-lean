import ConditionalKernelsNondividing.CanonicalParameterCardinality
import ConditionalKernelsNondividing.CountableQuotientHomogeneity

/-! Canonical-parameter model properties and interdefinability from the real source. -/

namespace ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
    {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
    (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

/-- The actual canonical-parameter expansion inherits uncountable saturation from the
real source, at the same controlling cardinal. -/
theorem isSaturated_expansion {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ) :
    IsSaturated R.expansion κ := by
  have hlift : Cardinal.lift.{max u v w} κ = κ := Cardinal.lift_id'.{max u v w, x} κ
  have hs := CountableDefinableMetricQuotientFamily.isSaturated_expand R.schema hsat hκ
    R.distances R.approximates R.distances_isPseudometric
  rw [hlift] at hs
  exact hs

/-- The actual canonical-parameter expansion inherits strong homogeneity from the
uncountably saturated strongly homogeneous real source, at the same cardinal. -/
theorem isStronglyHomogeneous_expansion {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) : IsStronglyHomogeneous V κ := by
  have hlift : Cardinal.lift.{max u v w} κ = κ := Cardinal.lift_id'.{max u v w, x} κ
  have hh := CountableDefinableMetricQuotientFamily.isStronglyHomogeneous_expand R.schema hsat hhom hκ
    R.distances R.approximates R.distances_isPseudometric
  rw [hlift] at hh
  exact hh

/-- A countable real stabilizer base and the actual imaginary canonical parameters are
interdefinable using only real source model properties. Canonical-family smallness remains
explicit; no independent expansion saturation or homogeneity is assumed. -/
theorem definableClosure_realImage_eq_canonicalParameterFamily_of_realModel
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (S : ∀ s, Set (U.Carrier s)) [Countable (Σ s, LiftedSubsetNames U S s)]
    (hP : Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) < κ)
    (hstabilizer : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s a => σ s a)) = q.1 φ) ↔ σ.Fixes S) :
    definableClosure V (ConditionalKernelsNondividing.sortedParameterImage (M := U) (N := V)
      Sum.inl (fun _ a => a) S) = definableClosure V R.canonicalParameterFamily :=
  R.definableClosure_realImage_eq_canonicalParameterFamily
    (R.isSaturated_expansion hsat hκ) (R.isStronglyHomogeneous_expansion hsat hhom hκ)
    hκ S hP hstabilizer

/-- The real-source interdefinability theorem can express canonical-family smallness as
the exact lifted formula-schema cardinal bound, independent of the representation. -/
theorem definableClosure_realImage_eq_canonicalParameterFamily_of_realModel_schemaSmall
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (S : ∀ s, Set (U.Carrier s)) [Countable (Σ s, LiftedSubsetNames U S s)]
    (hschemas : Cardinal.lift.{max u v w x} (Cardinal.mk (FormulaSchema Γ)) < κ)
    (hstabilizer : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s a => σ s a)) = q.1 φ) ↔ σ.Fixes S) :
    definableClosure V (ConditionalKernelsNondividing.sortedParameterImage (M := U) (N := V)
      Sum.inl (fun _ a => a) S) = definableClosure V R.canonicalParameterFamily :=
  R.definableClosure_realImage_eq_canonicalParameterFamily_of_realModel hsat hhom hκ S
    (R.canonicalParameterFamily_small_iff.mpr hschemas) hstabilizer

end

end ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation
