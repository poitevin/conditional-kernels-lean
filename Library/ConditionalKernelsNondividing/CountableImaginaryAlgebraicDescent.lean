import ConditionalKernelsNondividing.CountableCanonicalAlgebraicDescent
import ConditionalKernelsNondividing.CountableQuotientSignature
import ConditionalKernelsNondividing.ImaginaryBaseDescent
import ConditionalKernelsNondividing.QuotientRealClosures

/-! Real canonical-family descent over arbitrary imaginary bases, without closure size bounds. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

noncomputable section

universe u v w a x z

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "V" => expandStructure F U δ h

include hδ in
/-- In a countable quotient expansion of a countable stable source signature,
definitions of an interpreted finite type over actual acl(E) are equivalent to
algebraicity of its small real canonical family over E. E and its actual
closure may have arbitrary cardinality. -/
theorem interpretType_algebraicDefinable_iff_stabilizerBase_subset_algebraicClosure_of_countable
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol] [Countable ι]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (E : ∀ s, Set ((V).Carrier s)) (S : ∀ s, Set (U.Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U S s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S) :
    HasDefinableFormulaSections (liftedSubsetParameter V (algebraicClosure V E))
      (interpretType F δ h hδ q) ↔
      ∀ s, realBase F δ h S s ⊆ algebraicClosure V E s := by
  have hκI : Cardinal.aleph0 < Cardinal.lift.{a} κ := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.2 hκ : Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{a} κ)
  have hsmallV : Cardinal.mk (Σ s, LiftedSubsetNames V (realBase F δ h S) s) < Cardinal.lift.{a} κ := by
    rw [mk_realBaseNames]
    exact Cardinal.lift_lt.2 hsmall
  exact algebraicDefinable_iff_stabilizerBase_subset_algebraicClosure
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ) hκI
    (hasStableFormulas_expand F δ h hδ hstable) E (realBase F δ h S) hsmallV
    (interpretType F δ h hδ q) (interpretType_stabilizer_iff F δ h hδ q S hS)

include hδ in
/-- Countable indexed types satisfy the same equivalence over every mixed E,
without bounding E or acl(E). Only the common real stabilizer family is small. -/
theorem interpretIndexedType_algebraicDefinable_iff_stabilizerBase_subset_algebraicClosure_of_countable
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol] [Countable ι]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (E : ∀ s, Set ((V).Carrier s)) (S : ∀ s, Set (U.Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U S s) < κ)
    {I : Type z} [Countable I] {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S) :
    (∀ n indices, HasDefinableFormulaSections (liftedSubsetParameter V (algebraicClosure V E))
      ((interpretIndexedType F δ h hδ q).finiteType n indices)) ↔
      ∀ s, realBase F δ h S s ⊆ algebraicClosure V E s := by
  have hκI : Cardinal.aleph0 < Cardinal.lift.{a} κ := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.2 hκ : Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{a} κ)
  have hsmallV : Cardinal.mk (Σ s, LiftedSubsetNames V (realBase F δ h S) s) < Cardinal.lift.{a} κ := by
    rw [mk_realBaseNames]
    exact Cardinal.lift_lt.2 hsmall
  exact indexedAlgebraicDefinable_iff_stabilizerBase_subset_algebraicClosure
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ) hκI
    (hasStableFormulas_expand F δ h hδ hstable) E (realBase F δ h S) hsmallV
    (interpretIndexedType F δ h hδ q) (interpretIndexedType_stabilizer_iff F δ h hδ q S hS)

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
