import NakanoLattices.CanonicalBases.ConditionalSlices
import NakanoLattices.ParameterBands.DefinableClosureProducts

/-! Definability of conditional slices via bounded ratio truncations. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} {K : CompactNakanoRange} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => fun v : X => booleanScalarSupport joins joinLUB v.scalar
local notation "S" => realBallParameters A
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A

local instance definableSlicesIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

set_option maxHeartbeats 1200000 in
/-- Truncate the quantile, return the bounded products to the lattice and
use norm convergence to obtain definability. -/
theorem conditionalSliceAtAnchor_mem_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a u : X)
    (ha : a ∈ ClosedBanachSublattice.generated S) (ha₀ : 0 ≤ a)
    (hu : σ u ≤ σ a) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor S a u hu t ht₀ ht₁ ∈ dcl := by
  let v := conditionalSliceAtAnchor S a u hu t ht₀ ht₁
  have hv : v ∈ principalBand a := (mem_principalBand_iff_support_le a v).mpr
    (conditionalSliceAtAnchor_support_le S a u hu t ht₀ ht₁)
  have htrace := (parameterRatioAlgebra_restrictions S K.compact.measurableSet hfull a ha ha₀).1
  have hratio (q : ℚ) : (supportRatio a v).cut q ∈
      restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) H := by
    rw [htrace, show v = conditionalSliceAtAnchor S a u hu t ht₀ ht₁ from rfl,
      conditionalSliceAtAnchor_ratio]
    exact booleanConditionalLowerQuantile_measurable _ _ _ _ _ t ht₀ ht₁ q
  obtain ⟨ψ, hψ, hcuts, hlim⟩ := exists_boundedParameterProducts_tendsto_of_measurable_ratio
    S K.compact.measurableSet hfull a v ha hv hratio
  change v ∈ dcl
  rw [realDefinableClosure_eq_closure_boundedParameterProductSums hp A hK hM hfull hsat hhom hκ hA]
  apply mem_closure_of_tendsto hlim
  filter_upwards with n
  refine ⟨1, fun _ => a, fun _ => ψ n, fun _ => (n : ℝ≥0), fun _ => hψ n,
    fun _ => ha, fun _ => hcuts n, ?_⟩
  simp

set_option maxHeartbeats 800000 in
theorem conditionalSlice_mem_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (f : X) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice S f t ht₀ ht₁ ∈ dcl := by
  obtain ⟨a, ha, ha₀, hu, _, he⟩ := conditionalSlice_exists_generatedAnchor S f t ht₀ ht₁
  rw [he]
  exact conditionalSliceAtAnchor_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
    a _ ha ha₀ hu t ht₀ ht₁

end
end NakanoLattices.BooleanNakanoSpace
