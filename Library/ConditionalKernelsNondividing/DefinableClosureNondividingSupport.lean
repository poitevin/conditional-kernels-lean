import ConditionalKernelsNondividing.NondividingDefinableClosure
import ConditionalKernelsNondividing.SupportedIndiscernibleLift

/-! LEFT/RIGHT definable-closure nondividing using only the ORIGINAL
small defining family, without a cardinal bound on either closure. -/

namespace ContinuousLogic

open Set

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

/-- Right restriction for arbitrary object families whose right-hand
parameters have a small defining support. The original right-hand names
and the entire object family need no cardinal bounds. -/
theorem FamilyDoesNotDivideOverInExtensions.restrictParameters_definableSupport
    {Base Small Support Right Left : L.SortType → Type (max u v w x)}
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hbase : Cardinal.mk (Σ r, Base r) < κ) (hsmall : Cardinal.mk (Σ r, Small r) < κ)
    (hsupport : Cardinal.mk (Σ r, Support r) < κ)
    {base : ∀ r, Base r → U.Carrier r} (support : ∀ r, Support r → U.Carrier r)
    {parameter : ∀ r, Right r → U.Carrier r} {objects : ∀ r, Left r → U.Carrier r}
    (hdef : ∀ r a, parameter r a ∈ ContinuousLogic.definableClosure U
      (fun s => range (Sum.elim (base s) (support s))) r)
    (inc : ∀ r, Small r → Right r)
    (h : FamilyDoesNotDivideOverInExtensions (U := U) base parameter objects) :
    FamilyDoesNotDivideOverInExtensions (U := U) base (fun r a => parameter r (inc r a)) objects := by
  apply (familyDoesNotDivideOverInExtensions_iff_finiteSelection _ _ _).mpr
  intro n Γ selected
  have hfinite := CompleteTypeSpace.DoesNotDivideOverInExtensions.parameterRestriction_definableSupport
    hsat hhom hκ hbase hsmall hsupport support hdef inc (h.finiteSelection selected)
  rw [CompleteTypeSpace.parameterRestriction_realizedType] at hfinite
  exact hfinite

local notation "named(" A ")" => ContinuousLogic.liftedSubsetParameter U A

/-- Ordinary nondividing is unchanged by adjoining dcl(A X) on the LEFT
and dcl(R) on the RIGHT, when A is contained in R. ONLY the original
A/R names must be small. Neither definable closure has a size premise. -/
theorem familyDoesNotDivideOverInExtensions_iff_definableClosure_of_small_defining_family
    {A R X : ∀ r, Set (U.Carrier r)} (hAR : ∀ r, A r ⊆ R r)
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, ContinuousLogic.LiftedSubsetNames U A r) < κ)
    (hR : Cardinal.mk (Σ r, ContinuousLogic.LiftedSubsetNames U R r) < κ) :
    FamilyDoesNotDivideOverInExtensions (U := U) named(A) named(R) named(X) ↔
      FamilyDoesNotDivideOverInExtensions (U := U) named(A)
        named(ContinuousLogic.definableClosure U R) named(ContinuousLogic.definableClosure U (fun r => A r ∪ X r)) := by
  constructor
  · exact fun h => h.definableClosure hAR
  · intro h
    let includeRight := CompleteTypeSpace.subsetNameInclusion (U := U) (subset_definableClosure U R)
    have hdef (r : L.SortType)
        (a : ContinuousLogic.LiftedSubsetNames U (ContinuousLogic.definableClosure U R) r) :
        named(ContinuousLogic.definableClosure U R) r a ∈ ContinuousLogic.definableClosure U
          (fun s => range (Sum.elim (named(A) s) (named(R) s))) r := by
      apply definableClosure_mono U (fun s => ?_) r a.down.2
      intro b hb
      exact ⟨.inr (ULift.up ⟨b, hb⟩), rfl⟩
    have hrestricted := h.restrictParameters_definableSupport hsat hhom hκ hA hR hR
      named(R) hdef includeRight
    let includeLeft := CompleteTypeSpace.subsetNameInclusion (U := U)
      (A := X) (D := ContinuousLogic.definableClosure U (fun r => A r ∪ X r))
      (fun r _ hb => subset_definableClosure U (fun r => A r ∪ X r) r (Or.inr hb))
    exact hrestricted.restrictObjects includeLeft

/-- The left definable closure can also be tested over the ORIGINAL
right family, with no closure-size premise on either side. -/
theorem familyDoesNotDivideOverInExtensions_iff_left_definableClosure_of_small_defining_family
    {A R X : ∀ r, Set (U.Carrier r)} (hAR : ∀ r, A r ⊆ R r)
    {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames U A r) < κ)
    (hR : Cardinal.mk (Σ r, LiftedSubsetNames U R r) < κ) :
    FamilyDoesNotDivideOverInExtensions (U := U) named(A) named(R) named(X) ↔
      FamilyDoesNotDivideOverInExtensions (U := U) named(A) named(R)
        named(ContinuousLogic.definableClosure U (fun r => A r ∪ X r)) := by
  constructor
  · intro h
    have hclosure := h.definableClosure hAR
    have hdef (r : L.SortType) (a : LiftedSubsetNames U (ContinuousLogic.definableClosure U R) r) :
        named(ContinuousLogic.definableClosure U R) r a ∈ ContinuousLogic.definableClosure U
          (fun s => range (Sum.elim (named(A) s) (named(R) s))) r := by
      apply definableClosure_mono U (fun s => ?_) r a.down.2
      intro b hb
      exact ⟨.inr (ULift.up ⟨b, hb⟩), rfl⟩
    exact hclosure.restrictParameters_definableSupport hsat hhom hκ hA hR hR named(R) hdef
      (CompleteTypeSpace.subsetNameInclusion (U := U) (subset_definableClosure U R))
  · intro h
    exact h.restrictObjects (CompleteTypeSpace.subsetNameInclusion (U := U)
      (A := X) (D := ContinuousLogic.definableClosure U (fun r => A r ∪ X r))
      (fun r _ hb => subset_definableClosure U (fun r => A r ∪ X r) r (Or.inr hb)))

end ContinuousLogic
