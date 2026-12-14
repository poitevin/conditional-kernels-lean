import ConditionalKernelsNondividing.RationalCanonicalParameters
import ConditionalKernelsNondividing.CountableQuotientHomogeneity
import ConditionalKernelsNondividing.QuotientRealClosures
import ConditionalKernelsNondividing.ImaginarySliceBase

/-! Countable rational canonical bases are interdefinable with small real stabilizer families. -/

namespace ContinuousLogic.CompleteTypeSpace.RationalCanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : RationalCanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

/-- Exactly one canonical-parameter name occurs in each imaginary formula-schema sort,
while every original real sort contributes no names. -/
def canonicalParameterNamesEquiv :
    (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) ≃
      ULift.{max u v w x} (RationalFormulaSchema Γ) where
  toFun i := match i with
    | ⟨.inl _, a⟩ => False.elim a.down.2
    | ⟨.inr θ, _⟩ => ULift.up θ
  invFun θ := ⟨.inr θ.down, ULift.up ⟨R.canonicalParameter θ.down, Set.mem_singleton _⟩⟩
  left_inv := by
    rintro ⟨s, a⟩
    cases s with
    | inl r => exact False.elim a.down.2
    | inr θ =>
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply ULift.ext
      apply Subtype.ext
      exact (show a.down.1 = R.canonicalParameter θ from a.down.2).symm
  right_inv := by
    rintro ⟨θ⟩
    rfl

/-- The canonical family has the lifted cardinality of the formula-schema index set. -/
theorem mk_liftedCanonicalParameterFamily :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) =
      Cardinal.lift.{max u v w x} (Cardinal.mk (RationalFormulaSchema Γ)) := by
  simpa only [Cardinal.mk_uLift] using Cardinal.mk_congr R.canonicalParameterNamesEquiv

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

local notation "real(" S ")" => realBase R.schema R.distances R.approximates S

/-- The actual imaginary canonical parameters and a real stabilizer family
have the same pointwise stabilizer for every automorphism of the expansion. -/
theorem fixes_canonicalParameterFamily_iff_realBase
    (S : ∀ s, Set (U.Carrier s))
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S)
    (τ : Isomorphism R.expansion R.expansion) :
    τ.Fixes R.canonicalParameterFamily ↔ τ.Fixes real(S) :=
  (R.fixes_canonicalParameterFamily_iff τ).trans
    ((hS (restrictAutomorphism R.schema R.distances R.approximates τ)).trans
      (fixes_realBase_iff R.schema R.distances R.approximates S τ).symm)

/-- Rational-schema canonical parameters form a countable family in a
countable signature, regardless of the size of unrestricted semantic syntax. -/
instance countable_canonicalParameterFamily [Countable L.SortType]
    [Countable L.FunctionSymbol] [Countable L.PredicateSymbol] :
    Countable (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) :=
  Countable.of_equiv _ R.canonicalParameterNamesEquiv.symm

/-- Uncountable saturation automatically dominates the actual rational
canonical family; no separate formula-schema or canonical-family bound remains. -/
theorem canonicalParameterFamily_small [Countable L.SortType]
    [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x}} (hκ : Cardinal.aleph0 < κ) :
    Cardinal.mk (Σ s, LiftedSubsetNames V R.canonicalParameterFamily s) < κ :=
  (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ

/-- In a countable signature, the actual rational imaginary canonical base
is interdefinable with any small real family having the type's stabilizer.
Only real source saturation/homogeneity and smallness of the real family are
needed; the full semantic formula-schema size plays no role. -/
theorem definableClosure_realBase_eq_canonicalParameterFamily
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (S : ∀ s, Set (U.Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U S s) < κ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S) :
    definableClosure V real(S) = definableClosure V R.canonicalParameterFamily := by
  have hsmallV : Cardinal.mk (Σ s, LiftedSubsetNames V real(S) s) < κ := by
    rw [mk_realBaseNames]
    have hlift : Cardinal.lift.{max u v w} (Cardinal.mk (Σ s, LiftedSubsetNames U S s)) =
        Cardinal.mk (Σ s, LiftedSubsetNames U S s) := Cardinal.lift_id'.{max u v w, x} _
    rwa [hlift]
  exact (ConditionalKernelsNondividing.definableClosure_eq_iff_same_pointwise_stabilizer
    (R.isSaturated_expansion hsat hκ) (R.isStronglyHomogeneous_expansion hsat hhom hκ)
    hκ.le real(S) R.canonicalParameterFamily hsmallV (R.canonicalParameterFamily_small hκ)).mpr
      (fun τ => (R.fixes_canonicalParameterFamily_iff_realBase S hS τ).symm)

end

end ContinuousLogic.CompleteTypeSpace.RationalCanonicalBaseRepresentation
