import NakanoLattices.MetricImaginaries.PairSum
import NakanoLattices.MetricImaginaries.ImaginaryClosure
import ConditionalKernelsNondividing.ImaginaryAlgebraicBaseDescent

/-! Lemma 11.5. Compactness over the ordered entries is inherited from
compactness over the unordered pair. The exchange is needed for the second equality. -/

namespace NakanoLattices.MetricImaginaries.Unordered

open ContinuousLogic ContinuousLogic.UnorderedPairImaginary
open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableImaginaryFamily (family distances approximates)
open Nakano.ContinuousLogic
open scoped ENNReal

noncomputable section
set_option autoImplicit false
universe v

variable {K : CompactNakanoRange} {L : LanguageParameters}
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    {A : Structure.{0,0,0,v} (nakanoSignature L)}
    (hA : (atomlessCompactRangeTheory L K).Models A.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated A.toPrestructure κ)
    (hhom : IsStronglyHomogeneous A κ) (hκ : Cardinal.aleph0 < κ)

local notation "M" => A.toPrestructure
local notation "V" => expanded A
local notation "r" => (1 : BallRadius)
local notation "T" => A.Assignment (pairContext r)
local notation "F" => family M
local notation "δ" => distances M
local notation "ha" => approximates M
local notation "hδ" => CountableImaginaryFamily.isPseudometric M
local notation "ordered(" p ")" => realBase F δ ha (entries A r p)
local notation "overPair(" p ")" => parameter A r p

include hsat hhom hκ

/-- A realization over the two real names is conjugate over those names.
The same automorphism must then fix their quotient image. -/
theorem realizations_subset (p : T) (t : BallRadius) (x : A.Carrier t) :
    pointTypeRealizations V ordered(p) (.inl t) x ⊆
      pointTypeRealizations V overPair(p) (.inl t) x := by
  have ho : Cardinal.mk (Σ j, LiftedSubsetNames V ordered(p) j) < κ := by
    rw [mk_realBaseNames, Cardinal.lift_id]
    exact (entries_small A r p).trans hκ
  have he := (parameter_small A r p).trans hκ
  have hh := homogeneous A hsat hhom hκ
  rw [← automorphismOrbit_eq_pointTypeRealizations hh hκ.le _ _ _ ho,
    ← automorphismOrbit_eq_pointTypeRealizations hh hκ.le _ _ _ he]
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g, ?_, rfl⟩
  have hfix := g.fixed_of_mem_definableClosure hg (image_definable A r hsat hhom hκ p)
  intro j y hy
  change (⟨j, y⟩ : Σ j, (V).Carrier j) = ⟨.inr (index A r), image A r p⟩ at hy
  cases hy
  exact hfix

/-- The complete type over the ordered pair imposes closed conditions
inside the compact realization set over the unordered pair. -/
theorem compact_over_entries (p : T) (t : BallRadius) (x : A.Carrier t)
    (hx : x ∈ algebraicClosure V overPair(p) (.inl t)) :
    IsCompact (pointTypeRealizations V ordered(p) (.inl t) x) := by
  have hc := (mem_algebraicClosure_iff_isCompact_pointTypeRealizations
    (saturated A hsat hκ) (homogeneous A hsat hhom hκ)
    (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ) overPair(p)
    ((parameter_small A r p).trans hκ)).mp hx
  exact hc.of_isClosed_subset (isClosed_pointTypeRealizations V _ _ _)
    (realizations_subset hsat hhom hκ p t x)

include hK hA

/-- First equality of Lemma 11.5. It holds even for repeated entries and
does not require an automorphism interchanging them. -/
theorem algebraic_real (p : T) (t : BallRadius) :
    algebraicClosure V overPair(p) (.inl t) = definableClosure A (entries A r p) t := by
  have hω := Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ
  have ho := (entries_small A r p).trans hκ
  apply Set.Subset.antisymm
  · intro x hx
    rw [← imaginary_algebraicClosure_realBase hK hA hsat hκ hhom ho F δ ha hδ t]
    have hsmall : Cardinal.mk (Σ j, LiftedSubsetNames V ordered(p) j) < κ := by
      rw [mk_realBaseNames, Cardinal.lift_id]
      exact ho
    exact (mem_algebraicClosure_iff_isCompact_pointTypeRealizations
      (saturated A hsat hκ) (homogeneous A hsat hhom hκ) hω _ hsmall).mpr
        (compact_over_entries hsat hhom hκ p t x hx)
  · have hc := (unit_pair hA hsat hhom hκ p).1.2
    letI := (saturated A hsat hκ).completeSpace_carrier hω
    rw [← definableClosure_realBase F δ ha hδ hsat hhom hκ _ ho t]
    have hsub := definableClosure_mono V hc (.inl t)
    rw [definableClosure_algebraicClosure_eq] at hsub
    exact hsub

omit hK hA hsat hhom hκ in
/-- When both maps exchange the entries, applying τ and then σ⁻¹
fixes each of the two real names. -/
theorem inverse_exchange (p : T) (σ τ : Isomorphism M M)
    (hσ : σ.toEmbedding.mapAssignment p = swap M r p)
    (hτ : τ.toEmbedding.mapAssignment p = swap M r p) :
    (σ.symm.comp τ).Fixes (entries A r p) := by
  apply (fixes_entries_iff A r _ p).mpr
  funext i
  have he : τ r (p i) = σ r (p i) := congrFun (hτ.trans hσ.symm) i
  change (σ.toEquiv r).symm (τ r (p i)) = p i
  rw [he]
  exact (σ.toEquiv r).symm_apply_apply (p i)

/-- Second equality of Lemma 11.5, tested on each real ball. -/
theorem definable_real (p : T) (σ : Isomorphism M M)
    (hσ : σ.toEmbedding.mapAssignment p = swap M r p) (t : BallRadius) :
    definableClosure V overPair(p) (.inl t) =
      {x ∈ definableClosure A (entries A r p) t | σ t x = x} := by
  ext x
  constructor
  · intro hx
    have hmem := definableClosure_subset_algebraicClosure V overPair(p) (.inl t) hx
    rw [algebraic_real hK hA hsat hhom hκ] at hmem
    have hf := (lift_fixes_iff A r σ p).mpr (Or.inr hσ)
    exact ⟨hmem, (lift_real A σ t x).symm.trans ((lift A σ).fixed_of_mem_definableClosure hf hx)⟩
  · rintro ⟨hx, hfix⟩
    rw [definableClosure_eq_automorphismFixedPoints (saturated A hsat hκ)
      (homogeneous A hsat hhom hκ) hκ.le _ _ ((parameter_small A r p).trans hκ)]
    intro g hg
    let τ := restrict A g
    change τ t x = x
    rcases (fixes_iff A r g p).mp hg with he | he
    · exact τ.fixed_of_mem_definableClosure ((fixes_entries_iff A r τ p).mpr he) hx
    · have hh := (σ.symm.comp τ).fixed_of_mem_definableClosure
        (inverse_exchange p σ τ hσ he) hx
      change (σ.toEquiv t).symm (τ t x) = x at hh
      exact ((σ.toEquiv t).symm_apply_eq.mp hh).trans hfix

/-- Lemma 11.5 with the two real parts in the manuscript's order.
The individual equalities above also cover the diagonal. -/
theorem real_closures (p : T) (_hne : p 0 ≠ p 1) (σ : Isomorphism M M)
    (hσ : σ.toEmbedding.mapAssignment p = swap M r p) (t : BallRadius) :
    algebraicClosure V overPair(p) (.inl t) = definableClosure A (entries A r p) t ∧
    definableClosure V overPair(p) (.inl t) =
      {x ∈ definableClosure A (entries A r p) t | σ t x = x} :=
  ⟨algebraic_real hK hA hsat hhom hκ p t, definable_real hK hA hsat hhom hκ p σ hσ t⟩

end
end NakanoLattices.MetricImaginaries.Unordered
