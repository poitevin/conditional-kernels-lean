import NakanoLattices.MetricImaginaries.RepresentativeDistances
import NakanoLattices.MetricImaginaries.StationarySelections
import ConditionalKernelsNondividing.ClosureCardinalBounds

/-! Lemma 11.11. One type for all rows, including when the completion
point has no representative in the small model. -/

namespace NakanoLattices.MetricImaginaries.Approximate

open ContinuousLogic ContinuousLogic.CompleteTypeSpace Filter Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates isPseudometric expansion)
open ContinuousLogic.CountableDefinableMetricQuotient
  (Tuple ProfileSpace profileCode truncate mapTuple prefixEvaluation)
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open scoped Topology

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w

variable {L : Signature.{0,0,0}} {U : Structure.{0,0,0,v} L}
local notation "P" => U.toPrestructure
local notation "F" => family P
local notation "V" => expandStructure F U (distances P) (approximates P)
local notation "W" => expansion P

variable {M : Prestructure.{0,0,0,w} L} (f : ElementaryEmbedding M U.toPrestructure)
  (i : QuotientData M) (e : ProfileSpace M i.distance)

local notation "idx" => liftIndex f i
local notation "pt" => liftPoint f i e
local notation "E" => pointParameterFamily V (s := .inr idx) pt
local notation "A" => acl idx pt
local notation "base" => liftedSubsetParameter V A

def Invariant (k : QuotientData P) (R : Global k) (a : ProfileSpace P k.distance) : Prop :=
  ∀ n indices, IsInvariantOver (liftedSubsetParameter V (acl k a)) (R.finiteType n indices)

/-- One simultaneous realization in an elementary extension of the
expanded structure, for the full array of real coordinates. -/
def Realizable (k : QuotientData P) (R : Global k) : Prop :=
  ∃ N : Structure.{v,v,v,v} (signature F), ∃ g : ElementaryEmbedding W N.toPrestructure,
    ∃ a : ∀ j, N.Carrier (.inl (sorts k j)), ∀ n indices,
      typeOfElementaryExtension (parameter := fun _ x => x) g (fun j => a (indices j)) =
        R.finiteType n indices

variable {κ : Cardinal.{v}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) (hstable : HasStableFormulas U.toPrestructure)

include hsat hκ in
theorem acl_small (hbound : closureParameterBound V E < κ) :
    Cardinal.mk (Σ s, LiftedSubsetNames V A s) < κ := by
  letI : ∀ s, CompleteSpace ((V).Carrier s) :=
    (CountableImaginaryFamily.isSaturated_expansion hsat hκ).completeSpace_carrier
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  exact (cardinal_liftedNames_algebraicClosure_le_parameterBound V E).trans_lt hbound

include hsat hhom hκ hstable in
/-- Retain the approximating tuples in M and their entire type over acl(e).
Only the size of this closure matters for the stationarity argument. -/
theorem joint_type (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V A s) < κ) :
    ∃ b : ℕ+ → Tuple i.context M, (∀ j, dist (profileCode M i.distance (b j)) e ≤ tolerance j) ∧
    ∃ R : Global idx, Realizable idx R ∧
      Extends idx R pt (fun j => mapTuple f.toEmbedding (b j)) ∧
      Invariant idx R pt ∧ (∀ j, Within idx R pt j) := by
  obtain ⟨b, hb⟩ := choose_rows i e
  let c := fun j => mapTuple f.toEmbedding (b j)
  letI : Nonempty L.SortType := ⟨i.context 0⟩
  obtain ⟨R, hr, hreal⟩ := Stationary.assemble hsat hhom hκ hstable E hsmall
    (Sum.inl ∘ sorts idx) (rows idx c)
  have hext : Extends idx R pt c := fun n indices => (hr n indices).2
  refine ⟨b, hb, R, hreal, hext, fun n indices => (hr n indices).1.2, fun j => ?_⟩
  exact (within_iff idx hext j).mpr ((lift_distance f i e (b j)).le.trans (hb j))

include hsat hhom hκ hstable in
theorem global_type (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V A s) < κ) :
    ∃ R : Global idx, Invariant idx R pt ∧ ∀ j, Within idx R pt j := by
  obtain ⟨_, _, R, _, _, hi, hw⟩ := joint_type f i e hsat hhom hκ hstable hsmall
  exact ⟨R, hi, hw⟩

end
end NakanoLattices.MetricImaginaries.Approximate
