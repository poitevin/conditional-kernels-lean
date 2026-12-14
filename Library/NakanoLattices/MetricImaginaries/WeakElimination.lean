import NakanoLattices.MetricImaginaries.SliceWeakCode
import NakanoLattices.MetricImaginaries.WeakCodeRestriction
import NakanoLattices.Reconstruction.OriginalBooleanPresentation
import ConditionalKernelsNondividing.IsomorphismHomogeneity
import ConditionalKernelsNondividing.IsomorphismInvariantExtensions
import ContinuousLogic.Elementary.TransfiniteZigzag

/-! Theorem 11.14. A countable real weak code in the given model.
We choose the monster large enough for both the model and the imaginary
language, then work on its intrinsic Boolean principal bands. -/

namespace NakanoLattices.MetricImaginaries

open BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  ContinuousLogic.CountableDefinableMetricQuotientFamily GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open ContinuousLogic.CountableImaginaryFamily (QuotientData family distances approximates expansion)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v

private theorem size_of_image {L : Signature.{0,0,0}} {M N : Structure.{0,0,0,v} L}
    (j : ElementaryEmbedding M.toPrestructure N.toPrestructure) :
    Cardinal.mk (Σ r, LiftedSubsetNames N (elementaryModelBase j) r) ≤
      Cardinal.mk (Σ r, M.Carrier r) := by
  let send : (Σ r, M.Carrier r) → (Σ r, LiftedSubsetNames N (elementaryModelBase j) r) :=
    fun ⟨r,x⟩ => ⟨r, ULift.up ⟨j r x, x, rfl⟩⟩
  apply Cardinal.mk_le_of_surjective (f := send)
  rintro ⟨r, ⟨⟨_, x, rfl⟩⟩⟩
  exact ⟨⟨r,x⟩,rfl⟩

variable {K : CompactNakanoRange} {L : LanguageParameters}
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    {M : Structure.{0,0,0,v} (nakanoSignature L)} [∀ r, CompleteSpace (M.Carrier r)]
    (hM : (atomlessCompactRangeTheory L K).Models M.toPrestructure)
local notation "F" => family M.toPrestructure
local notation "δ" => distances M.toPrestructure
local notation "ha" => approximates M.toPrestructure
local notation "W" => expansion M.toPrestructure

include hK hM in
/-- Theorem 11.14 for any completed quotient point, including points
outside the image of the tuples of M. -/
theorem countable_weak_code (i : QuotientData M.toPrestructure) (e : (W).Carrier (.inr i)) :
    ∃ C : ∀ r, Set (M.Carrier r), Countable (Σ r, LiftedSubsetNames M C r) ∧
      IsWeakRealCode F δ ha (U := M) (s := .inr i) e C := by
  let bound := Approximate.languageBound.{v} (nakanoSignature L) ^ Cardinal.aleph0
  let size := Cardinal.mk (Σ r, M.Carrier r)
  let κ := Order.succ (max Cardinal.aleph0 (max size bound))
  have hκ : Cardinal.aleph0 < κ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hsize : size < κ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  have hbound : bound < κ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ _)
  let T := atomlessCompactRangeTheory L K
  let U := HomogeneousChainConstruction.universalDomain M T hM κ hκ.le
  let inclusion := HomogeneousChainConstruction.universalDomainEmbedding M T hM κ hκ.le
  letI := U.saturated.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  obtain ⟨D, inst, μ, p, hp, _, hfull, _, _, _, ⟨iso⟩⟩ := exists_originalBooleanPresentation U.models hK
  letI := inst
  let Y := originalBallStructure (m := μ) L hp
  let j : ElementaryEmbedding M.toPrestructure Y.toPrestructure :=
    (ElementaryEmbedding.ofIsomorphism iso).comp inclusion
  have hY : T.Models Y.toPrestructure := (j.models_iff T).mp hM
  have hs : IsSaturated Y.toPrestructure κ := U.saturated.of_isomorphism iso
  have hh : IsStronglyHomogeneous Y κ := U.stronglyHomogeneous.of_isomorphism iso
  obtain ⟨C, hC, _, hc⟩ := slice_weak_code hp hK hY hfull hs hh hκ j
    ((size_of_image j).trans_lt hsize) hbound i e
  exact Descent.to_model j i hs hh hκ e C hC hc

include hK hM in
/-- The statement for all sorts of the expansion. For a real element
the singleton consisting of the element itself suffices. -/
theorem countable_weak_code_all_sorts (s : (signature F).SortType) (e : (W).Carrier s) :
    ∃ C : ∀ r, Set (M.Carrier r), Countable (Σ r, LiftedSubsetNames M C r) ∧
      IsWeakRealCode F δ ha (U := M) (s := s) e C := by
  cases s with
  | inl r => exact exists_countable_weakRealCode_realPoint F δ ha r e
  | inr i => exact countable_weak_code hK hM i e

include hK in
theorem weak_elimination :
    Theory.HasWeakEliminationOfMetricImaginaries.{0,0,0,v} (atomlessCompactRangeTheory L K) := by
  intro N hcomplete hN i e
  obtain ⟨C, _, hC⟩ := countable_weak_code hK hN i e
  exact ⟨C, hC⟩

end
end NakanoLattices.MetricImaginaries
