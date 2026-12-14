import ConditionalKernelsNondividing.UniversalAlgebraicRealExtensions
import ConditionalKernelsNondividing.MixedBaseDecodedInvariance
import ConditionalKernelsNondividing.MixedBaseDecodedRestriction
import ConditionalKernelsNondividing.EmptyTypeSpaces

/-! Invariant extensions for ALL finite mixed tuple types over actual
imaginary algebraic closure, derived from the original stable real model. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => expandStructure F U δ h

/-- Actual universal imaginary acl(A) admits invariant extensions for
EVERY finite mixed parameter-tuple type. This conclusion is DERIVED from
source stability, saturation and homogeneity; it is not an input premise.
Both the original real A and actual imaginary closure are small. -/
theorem hasInvariantExtensions_algebraicClosure
    [Nonempty L.SortType] {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)
    (A : ∀ s, Set (U.Carrier s))
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hD : Cardinal.mk (Σ s, LiftedSubsetNames V
      (algebraicClosure V (realBase F δ h A)) s) < κ) :
    HasInvariantExtensions V (algebraicClosure V (realBase F δ h A)) := by
  let D := algebraicClosure V (realBase F δ h A)
  let base := liftedSubsetParameter V D
  choose codes hcodes using fun s (point : (V).Carrier s) =>
    realizeValueCode_surjective_of_isSaturated F hsat hκ δ h hδ s point
  intro k Ξ b
  cases k with
  | zero =>
    let Q := realizedType (V).toPrestructure (fun _ a => a) b
    exact ⟨Q, isInvariantOver_empty base Q, Subsingleton.elim _ _⟩
  | succ k =>
    let enumeration := finiteCodeEnumeration k
    let original := fun j => codes (Ξ j) (b j)
    let sorts := countableCodeArrayContext F Ξ enumeration
    let array := countableCodeArrayTuple F Ξ enumeration original
    obtain ⟨Q, hQ⟩ := exists_indexedInvariantExtension_real_over_algebraicClosure sorts array
      hsat hhom hκ hstable A hA hD
    let q := restrictRealIndexedType F δ h hδ Q
    let R := typeOfDecodedCodeArray F δ h hδ Ξ enumeration q.realizationEmbedding q.realizationTuple
    have hR : IsInvariantOver base R :=
      typeOfDecodedCodeArray_isInvariantOver_mixedBase F δ h hδ Ξ enumeration Q
        q.realizationEmbedding q.realizationTuple q.realization_type codes hcodes D
        (fun n indices => (hQ n indices).1)
    have hrestrict := typeOfDecodedCodeArray_restrict_mixedBase F δ h hδ Ξ enumeration
      (isSaturated_expansion hsat hκ) hκ D hD Q q.realizationEmbedding q.realizationTuple
      q.realization_type original (fun n indices => (hQ n indices).2)
    have hdecoded : realizeCodes F δ h original = b := by
      funext j
      exact hcodes (Ξ j) (b j)
    exact ⟨R, hR, hrestrict.trans (congrArg (realizedType (V).toPrestructure base) hdecoded)⟩

end
end ContinuousLogic.CountableImaginaryFamily
