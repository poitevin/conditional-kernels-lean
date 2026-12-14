import NakanoLattices.MetricImaginaries.BinaryProductNoCode
import NakanoLattices.Reconstruction.OriginalBooleanPresentation
import ContinuousLogic.Elementary.TransfiniteZigzag

/-! Proposition 11.9 for every nonempty compact range, including
the failure of full elimination in the sense of Definition 11.1. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "massData" => coordinateModelMeasureData (μ K)

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open ContinuousLogic Nakano.ContinuousLogic

variable {D : Type} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {d : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hp : (2 : ℝ≥0∞) ^ d.upper ≤ L.k₀)
    (e : ElementaryEmbedding (originalBallStructure (m := coordinateModelMeasureData (μ K))
      (p := exponent K) L hK).toPrestructure (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

local notation "M" => originalBallStructure (m := massData) (p := exponent K) L hK
local notation "N" => originalBallStructure (m := ν) (p := d) L hp
open ContinuousLogic.UnorderedPairImaginary MetricImaginaries.Unordered

local notation "ι" => imageIsometry K hK hp e
local notation "r₁" => (1 : BallRadius)

local notation "ord" => ordered K hK hp e
local notation "anchor" => e r₁ (unitBall K)
local notation "V" => expanded N

open ContinuousLogic.CountableDefinableMetricQuotientFamily
open ContinuousLogic.CountableImaginaryFamily (family distances approximates)

local notation "F" => family (N).toPrestructure
local notation "δ" => distances (N).toPrestructure
local notation "ha" => approximates (N).toPrestructure
local notation "qsort" => Sum.inr (index N r₁)

theorem image_components :
    0 < (ord 0).1 ∧ 0 < (ord 1).1 ∧ LatticeDisjoint (ord 0).1 (ord 1).1 ∧
    (ord 0).1 + (ord 1).1 = (anchor).1 := by
  have hpos (x : Space K) (hx : 0 < x) : 0 < ι x := by
    refine lt_of_le_of_ne ((ι).map_zero.symm.le.trans ((ι).toLatticeLinearMap.monotone hx.le)) ?_
    intro hz
    exact hx.ne ((ι).toLinearIsometry.injective ((ι).map_zero.trans hz))
  have hu : (ord 0).1 = ι (u K) := (image_ball K hK hp e r₁ (ball K false true)).symm
  have hv : (ord 1).1 = ι (v K) := (image_ball K hK hp e r₁ (ball K false false)).symm
  have ha' : (anchor).1 = ι (a K) := (image_ball K hK hp e r₁ (unitBall K)).symm
  rw [hu, hv, ha']
  obtain ⟨hu', hv', hd, hs, _⟩ := components K
  refine ⟨hpos _ hu', hpos _ hv', ?_, ?_⟩
  · unfold LatticeDisjoint at hd ⊢
    rw [← (ι).map_latticeAbs, ← (ι).map_latticeAbs, ← (ι).map_inf, hd, (ι).map_zero]
  · rw [← (ι).map_add, hs]

/-- A single pair and a single unit-ball name for its sum witness
all clauses. Real families may name points in arbitrarily many balls. -/
def Witness (p : (N).Assignment (pairContext r₁)) (b : (N).Carrier r₁) : Prop :=
  let A := pointParameterFamily N («s» := r₁) b
  let B := realBase F δ ha A
  let z := Unordered.image N r₁ p
  let Z := parameter N r₁ p
  0 < (p 0).1 ∧ 0 < (p 1).1 ∧ LatticeDisjoint (p 0).1 (p 1).1 ∧
  (p 0).1 + (p 1).1 = b.1 ∧
  (∀ t, definableClosure V Z (.inl t) = definableClosure N A t) ∧
  z ∉ definableClosure V B qsort ∧
  (¬ ∃ C, IsRealCode F δ ha (U := N) (s := qsort) z C) ∧
  (¬ ∃ C : ∀ t, Set ((N).Carrier t),
    z ∈ definableClosure V (fun t => B t ∪ realBase F δ ha C t) qsort ∧
    ∀ t, realBase F δ ha C t ⊆ definableClosure V (fun j => B j ∪ Z j) t) ∧
  ∀ i : Fin 2, (automorphismOrbit V Z (.inl r₁) (p i)).ncard = 2

variable (hfull : (booleanScalarEvaluation (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)
    d.scalar).value K.values K.compact.measurableSet = ⊤)
variable {κ : Cardinal.{0}}
    (hsat : IsSaturated (originalBallStructure (m := ν) (p := d) L hp).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (originalBallStructure (m := ν) (p := d) L hp) κ)
    (hκ : Cardinal.aleph0 < κ)
    (hN : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

include hfull hsat hhom hκ hN in
theorem witness : Witness hp ord anchor := by
  obtain ⟨hu, hv, hd, hsum⟩ := image_components K hK hp e
  exact ⟨hu, hv, hd, hsum, unordered_closure K hK hp e hfull hsat hhom hκ hN,
    not_definable_over_sum K hK hp e hhom hκ,
    no_real_code K hK hp e hfull hsat hhom hκ hN,
    no_real_code_over_sum K hK hp e hfull hsat hhom hκ hN,
    conjugates K hK hp e hhom hκ⟩

include hK hfull hsat hhom hκ hN in
theorem exists_witness :
    ∃ p : (N).Assignment (pairContext r₁), ∃ b : (N).Carrier r₁, Witness hp p b := by
  letI := hsat.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  obtain ⟨j⟩ := exists_embedding K hK hN hsat hκ
  exact ⟨_, _, witness K hK hp j hfull hsat hhom hκ hN⟩

include hK in
/-- Construct a monster from the product model, use its intrinsic
Boolean presentation, and test full elimination in that model. -/
theorem not_full_elimination :
    ¬ ContinuousLogic.Theory.HasFullEliminationOfMetricImaginaries.{0,0,0,0}
      (atomlessCompactRangeTheory L K) := by
  intro h
  let κ₀ : Cardinal.{0} := Order.succ Cardinal.aleph0
  have hω : Cardinal.aleph0 < κ₀ := Order.lt_succ _
  let U := HomogeneousChainConstruction.universalDomain M (atomlessCompactRangeTheory L K)
    (models K hK) κ₀ hω.le
  letI := U.saturated.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hω)
  obtain ⟨C, inst, m, p, hL, _, hval, _, _, _, ⟨iso⟩⟩ :=
    exists_originalBooleanPresentation U.models hK
  letI := inst
  let Y := originalBallStructure (m := m) (p := p) L hL
  have hy : (atomlessCompactRangeTheory L K).Models Y.toPrestructure :=
    ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mp U.models
  have hs : IsSaturated Y.toPrestructure κ₀ := U.saturated.of_isomorphism iso
  have hh : IsStronglyHomogeneous Y κ₀ := U.stronglyHomogeneous.of_isomorphism iso
  letI : ∀ t, CompleteSpace (Y.Carrier t) :=
    hs.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hω)
  obtain ⟨z, b, hz⟩ := exists_witness K hK hL hval hs hh hω hy
  exact hz.2.2.2.2.2.2.1 (h Y hy (index Y r₁) (Unordered.image Y r₁ z))

end
end NakanoLattices.MetricImaginaries.BinaryProduct
