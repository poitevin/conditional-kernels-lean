import ConditionalKernelsNondividing.ImaginaryBaseDescent
import ContinuousLogic.Types.AlgebraicTransitivity

/-! Descent of real canonical bases into actual algebraic closure of mixed parameters. -/

namespace ContinuousLogic

open CompleteTypeSpace

noncomputable section

universe u v w a x z

/-- Actual algebraic closure is definably closed in every complete continuous
structure. This uses algebraic transitivity, without saturation or smallness. -/
theorem definableClosure_algebraicClosure_eq
    {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    [∀ s, CompleteSpace (M.Carrier s)] (E : ∀ s, Set (M.Carrier s)) :
    definableClosure M (algebraicClosure M E) = algebraicClosure M E := by
  funext s
  apply Set.Subset.antisymm
  · have hsub := definableClosure_subset_algebraicClosure M (algebraicClosure M E) s
    simpa only [algebraicClosure_idempotent M E s] using hsub
  · exact subset_definableClosure M (algebraicClosure M E) s

namespace CountableDefinableMetricQuotientFamily

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)

local notation "V" => expandStructure F U δ h

include hsat hhom hκ in
/-- Over an arbitrary mixed imaginary family E, definitions of the interpreted
type over actual acl(E) are equivalent to algebraicity of its real canonical
family over E. Smallness of the actual acl(E) is explicit; existence of invariant
extensions over E is not assumed. -/
theorem interpretType_algebraicDefinable_iff_stabilizerBase_subset_algebraicClosure
    (hstable : HasStableFormulas U.toPrestructure)
    (E : ∀ s, Set ((V).Carrier s))
    (hacl : Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V E) s) < Cardinal.lift.{a} κ)
    (S : ∀ s, Set (U.Carrier s))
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
  have hsatV := isSaturated_expand F hsat hκ δ h hδ
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    hsatV.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκI)
  simpa only [definableClosure_algebraicClosure_eq V E] using
    interpretType_definable_iff_stabilizerBase_subset_definableClosure
      F δ h hδ hsat hhom hκ hstable (algebraicClosure V E) hacl S q hS

include hsat hhom hκ in
/-- All finite interpreted restrictions of an indexed global type have
definitions over actual acl(E) exactly when its common real canonical family
belongs to acl(E). E may contain arbitrary imaginary sorts; actual acl(E) must
be small at the inherited saturation cardinal. -/
theorem interpretIndexedType_algebraicDefinable_iff_stabilizerBase_subset_algebraicClosure
    (hstable : HasStableFormulas U.toPrestructure)
    (E : ∀ s, Set ((V).Carrier s))
    (hacl : Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V E) s) < Cardinal.lift.{a} κ)
    (S : ∀ s, Set (U.Carrier s))
    {I : Type z} {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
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
  have hsatV := isSaturated_expand F hsat hκ δ h hδ
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    hsatV.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκI)
  simpa only [definableClosure_algebraicClosure_eq V E] using
    interpretIndexedType_definable_iff_stabilizerBase_subset_definableClosure
      F δ h hδ hsat hhom hκ hstable (algebraicClosure V E) hacl S q hS

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
