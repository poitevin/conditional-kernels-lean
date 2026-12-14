import NakanoLattices.MetricImaginaries.MixedBaseSections
import ConditionalKernelsNondividing.CompactIndexedExtensions
import ConditionalKernelsNondividing.MixedBaseDecodedInvariance
import ConditionalKernelsNondividing.MixedBaseDecodedRestriction
import ConditionalKernelsNondividing.EmptyTypeSpaces
import ContinuousLogic.Types.AlgebraicTransitivity

/-! Stable stationarity over the algebraic closure of a mixed family.
The finite uniqueness theorem tests parameter tuples of arbitrary sorts.
For this input we decode mixed tuples as in UniversalAlgebraicMixedExtensions.
The representatives in Lemma 11.11 itself will be chosen by density in
the small model. -/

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

/-- Even mixed parameter tuples have invariant extensions over the
given closed base. No weak elimination assumption is used. -/
theorem mixed_extensions (D : ∀ s, Set ((V).Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V D s) < κ)
    (hclosed : ∀ s, algebraicClosure V D s = D s) : HasInvariantExtensions V D := by
  choose codes hcodes using fun s (point : (V).Carrier s) =>
    realizeValueCode_surjective_of_isSaturated F hsat hκ δ ha hd s point
  intro k Ξ b
  cases k with
  | zero =>
    let Q := realizedType W (fun _ a => a) b
    exact ⟨Q, isInvariantOver_empty (names(D)) Q, Subsingleton.elim _ _⟩
  | succ k =>
    let enumeration := finiteCodeEnumeration k
    let original := fun j => codes (Ξ j) (b j)
    let sorts := countableCodeArrayContext F Ξ enumeration
    let array := countableCodeArrayTuple F Ξ enumeration original
    let liftedSorts : ℕ → (signature F).SortType := fun j => .inl (sorts j)
    obtain ⟨Q, hQ⟩ := exists_indexedInvariantExtension_of_finite liftedSorts
      (names(D)) (names(D)) (fun j => array j) (fun m indices =>
        real_extension (Γ := sorts ∘ indices) hsat hhom hκ hstable D hsmall hclosed
          (realizedType W (names(D)) (domain := liftedSorts ∘ indices) (fun j => array (indices j))))
    let q := restrictRealIndexedType F δ ha hd Q
    let R := typeOfDecodedCodeArray F δ ha hd Ξ enumeration q.realizationEmbedding q.realizationTuple
    have hR : IsInvariantOver (names(D)) R :=
      typeOfDecodedCodeArray_isInvariantOver_mixedBase F δ ha hd Ξ enumeration Q
        q.realizationEmbedding q.realizationTuple q.realization_type codes hcodes D
        (fun n indices => (hQ n indices).1)
    have hrestrict := typeOfDecodedCodeArray_restrict_mixedBase F δ ha hd Ξ enumeration
      (isSaturated_expansion hsat hκ) hκ D hsmall Q q.realizationEmbedding q.realizationTuple
      q.realization_type original (fun n indices => (hQ n indices).2)
    have hdecoded : realizeCodes F δ ha original = b := funext fun j => hcodes (Ξ j) (b j)
    exact ⟨R, hR, hrestrict.trans (congrArg (realizedType W (names(D))) hdecoded)⟩

/-- The stationary global type of every finite selection. Both invariance
and stable nonforking (definability of all formula sections) are explicit. -/
theorem finite_stationarity (E : ∀ s, Set ((V).Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V (algebraicClosure V E) s) < κ)
    {n : ℕ} {Γ : Context (signature F) n}
    (p : CompleteTypeSpace W (names(algebraicClosure V E)) Γ) :
    ∃! q : OverModel W Γ,
      (HasDefinableFormulaSections (names(algebraicClosure V E)) q ∧
       IsInvariantOver (names(algebraicClosure V E)) q) ∧
      parameterRestriction (names(algebraicClosure V E)) W (fun _ x => x) q = p := by
  have hs := isSaturated_expansion hsat hκ
  have hh := isStronglyHomogeneous_expansion hsat hhom hκ
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    hs.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  have hex := mixed_extensions hsat hhom hκ hstable _ hsmall (algebraicClosure_idempotent V E)
  obtain ⟨q, ⟨hi, hr⟩, hun⟩ :=
    existsUnique_invariantExtension hs hh hκ.le hsmall (stable(hstable)) hex p
  exact ⟨q, ⟨⟨(isInvariantOver_iff_hasDefinableFormulaSections hs hh hκ.le hsmall
    (stable(hstable))).mp hi, hi⟩, hr⟩, fun r h => hun r ⟨h.1.2,h.2⟩⟩

end
end NakanoLattices.MetricImaginaries.Stationary
