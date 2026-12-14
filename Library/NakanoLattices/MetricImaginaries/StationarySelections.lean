import NakanoLattices.MetricImaginaries.MixedBaseStationarity
import ConditionalKernelsNondividing.IndexedTypeRealization

/-! From finite nonforking extensions to one indexed type. Use the
uniqueness of each selection before taking a simultaneous realization. -/

namespace NakanoLattices.MetricImaginaries.Stationary

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Set
open ContinuousLogic.CountableImaginaryFamily
open ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}

local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "δ" => distances P
local notation "ha" => approximates P
local notation "hd" => isPseudometric P
local notation "V" => expandStructure F U δ ha
local notation "W" => expansion P
local notation "names(" D ")" => liftedSubsetParameter V D
local notation "stable(" h ")" => hasStableFormulas_expand F δ ha hd h
local notation "Aut" => Isomorphism W W

variable [Nonempty L.SortType] {κ : Cardinal.{v}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)
include hsat hhom hκ hstable

/-- Restrictions of the finite extensions are again nonforking, so
uniqueness gives coherence even for repeated or permuted indices.
The compactness construction realizes every finite part in one extension. -/
theorem assemble (E : ∀ s, Set ((V).Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V E) s) < κ)
    {I : Type} (sorts : I → (signature F).SortType) (b : ∀ j, (V).Carrier (sorts j)) :
    let base := names(algebraicClosure V E)
    ∃ R : IndexedGlobalType W sorts,
      (∀ n indices,
        (HasDefinableFormulaSections base (R.finiteType n indices) ∧
          IsInvariantOver base (R.finiteType n indices)) ∧
        parameterRestriction base W (fun _ x => x) (R.finiteType n indices) =
          realizedType W base (fun j => b (indices j))) ∧
      ∃ N : Structure.{v,v,v,v} (signature F), ∃ f : ElementaryEmbedding W N.toPrestructure,
        ∃ a : ∀ j, N.Carrier (sorts j), ∀ n indices,
          typeOfElementaryExtension (parameter := fun _ x => x) f (fun j => a (indices j)) =
            R.finiteType n indices := by
  intro base
  have finite (n : ℕ) (indices : Fin n → I) := finite_stationarity hsat hhom hκ hstable E hsmall
    (Γ := sorts ∘ indices) (realizedType W base (fun j => b (indices j)))
  let q := fun n indices => (finite n indices).exists.choose
  have spec := fun n indices => (finite n indices).exists.choose_spec
  have coherent {m n : ℕ} (indices : Fin n → I) (select : Fin m → Fin n) :
      variableRestriction (indexedRenaming sorts indices select) W (fun _ x => x)
        (q n indices) = q m (indices ∘ select) := by
    have hi := isInvariantOver_variableRestriction (indexedRenaming sorts indices select)
      (spec n indices).1.2
    have hdef := (isInvariantOver_iff_hasDefinableFormulaSections
      (isSaturated_expansion hsat hκ) (isStronglyHomogeneous_expansion hsat hhom hκ)
      hκ.le hsmall (stable(hstable))).mp hi
    refine (finite m (indices ∘ select)).unique ⟨⟨hdef, hi⟩, ?_⟩ (spec m (indices ∘ select))
    refine (parameterRestriction_variableRestriction base (indexedRenaming sorts indices select)
      (q n indices)).trans ?_
    refine (congrArg (variableRestriction (indexedRenaming sorts indices select) W base)
      (spec n indices).2).trans ?_
    rw [variableRestriction_realizedType]
    rfl
  let R : IndexedGlobalType W sorts := ⟨q, coherent⟩
  exact ⟨R, spec, R.exists_elementaryRealization⟩

end
end NakanoLattices.MetricImaginaries.Stationary
