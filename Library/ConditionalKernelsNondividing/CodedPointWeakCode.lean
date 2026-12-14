import ConditionalKernelsNondividing.DecodedInvariantPoints
import ConditionalKernelsNondividing.CountableImaginaryAlgebraicDescent

/-! A real canonical family weakly codes a point from an algebraic-definable code extension. -/

namespace ContinuousLogic

noncomputable section

universe u v w a x

/-- The many-sorted singleton containing exactly the indicated named point. -/
def pointParameterFamily {L : Signature.{u, v, w}} (M : Structure.{u, v, w, x} L)
    {s : L.SortType} (point : M.Carrier s) (r : L.SortType) : Set (M.Carrier r) :=
  {value | (⟨r, value⟩ : Σ t, M.Carrier t) = ⟨s, point⟩}

namespace CountableDefinableMetricQuotientFamily

open CompleteTypeSpace

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "V" => expandStructure F U δ h

/-- A real family weakly codes a point when it defines the point and all its
real coordinates are algebraic over that point in the actual expansion. -/
def IsWeakRealCode {s : (signature F).SortType} (point : (V).Carrier s)
    (S : ∀ r, Set (U.Carrier r)) : Prop :=
  point ∈ definableClosure V (realBase F δ h S) s ∧
    ∀ r, realBase F δ h S r ⊆ algebraicClosure V (pointParameterFamily V point) r

/-- A supported code extension whose interpreted finite types have definitions
over actual acl(point) yields a real weak code from its small common canonical
family. The algebraic-definable extension is an explicit hypothesis. No bound
on acl(point) or stability assumption is added to this conditional criterion. -/
theorem isWeakRealCode_of_algebraicDefinable_codeExtension
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol] [Countable ι]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    {s : (signature F).SortType} (enumeration : ℕ ≃ Fin 1 × ℕ)
    (original : ∀ j, ValueCode F U.toPrestructure ((Context.singleton s) j))
    (q : IndexedGlobalType U.toPrestructure
      (countableCodeArrayContext F (Context.singleton s) enumeration))
    {A : ∀ r, Set (U.Carrier r)}
    (hbase : ∀ n indices,
      parameterRestriction (liftedSubsetParameter U A) U.toPrestructure (fun _ a => a)
        (q.finiteType n indices) =
      realizedType U.toPrestructure (liftedSubsetParameter U A)
        (fun j => countableCodeArrayTuple F (Context.singleton s) enumeration original (indices j)))
    {Names : (signature F).SortType → Type (max u v w a x)}
    (parameter : ∀ r, Names r → (V).Carrier r)
    (code : ∀ r, Names r → ValueCode F U.toPrestructure r)
    (hcodes : ∀ r name, realizeValueCode F δ h (code r name) = parameter r name)
    (hcodeIn : ∀ r name, CodeIn F A (code r name))
    (name : Names s) (hname : parameter s name = (realizeCodes F δ h original) 0)
    {S : ∀ r, Set (U.Carrier r)}
    (hsmall : Cardinal.mk (Σ r, LiftedSubsetNames U S r) < κ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier
          (countableCodeArrayContext F (Context.singleton s) enumeration ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun r p => σ r p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S)
    (hdefs : ∀ n indices, HasDefinableFormulaSections
      (liftedSubsetParameter V (algebraicClosure V
        (pointParameterFamily V ((realizeCodes F δ h original) 0))))
      ((interpretIndexedType F δ h hδ q).finiteType n indices)) :
    IsWeakRealCode F δ h ((realizeCodes F δ h original) 0) S := by
  have hinv : ∀ n indices, IsInvariantOver (liftedSubsetParameter U S) (q.finiteType n indices) := by
    intro n indices σ hfix φ
    exact (hS σ).mpr (fun r point hp => hfix r (ULift.up ⟨point, hp⟩)) n indices φ
  refine ⟨point_mem_definableClosure_of_invariant_codeExtension F δ h hδ hsat hhom hκ
    enumeration original q hbase parameter code hcodes hcodeIn name hname hsmall hinv, ?_⟩
  have hκI : Cardinal.aleph0 < Cardinal.lift.{a} κ := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.2 hκ : Cardinal.lift.{a} (Cardinal.aleph0 : Cardinal.{max u v w x}) <
        Cardinal.lift.{a} κ)
  exact indexedStabilizerBase_subset_algebraicClosure_of_algebraicDefinable_type
    (isSaturated_expand F hsat hκ δ h hδ)
    (isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ) hκI
    (pointParameterFamily V ((realizeCodes F δ h original) 0)) (realBase F δ h S)
    (interpretIndexedType F δ h hδ q) (interpretIndexedType_stabilizer_iff F δ h hδ q S hS) hdefs

end CountableDefinableMetricQuotientFamily

end

end ContinuousLogic
