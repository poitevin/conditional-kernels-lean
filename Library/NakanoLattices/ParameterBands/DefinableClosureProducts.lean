import NakanoLattices.ParameterBands.DefinableClosureCriterion
import NakanoLattices.ParameterBands.ParameterProductApproximation

/-! The norm-closure description by bounded parameter products (Theorem 7.15). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p

local instance boundedProductSumsIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- Finite sums of products of generated vectors with bounded measurable
scalars on the original parameter support. -/
def boundedParameterProductSums {K : Set ℝ} (S : Set X) (hK : MeasurableSet K) : Set X :=
  {f | ∃ (n : ℕ) (u : Fin n → X)
      (ψ : Fin n → IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤)
      (bound : Fin n → ℝ≥0) (hbound : ∀ i, BooleanScalarBoundedBy (bound i) (ψ i)),
        (∀ i, u i ∈ ClosedBanachSublattice.generated S) ∧
        (∀ i r, (ψ i).cut r ∈ parameterRatioAlgebra S hK) ∧
        f = ∑ i, boundedParameterProduct S (u i) (ψ i) (bound i) (hbound i)}

variable {L : LanguageParameters} {K : CompactNakanoRange} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S" => realBallParameters A
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A

/-- The real definable closure is the norm closure of the finite bounded-product sums. -/
theorem realDefinableClosure_eq_closure_boundedParameterProductSums
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation (fun f : ℕ → _ => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    dcl = closure (boundedParameterProductSums S K.compact.measurableSet) := by
  let D := fixedRealSublattice («Θ» := Θ) (hbound := hb) (hdiff := hd) A
  have hD : dcl = (D : Set X) := realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA
  apply le_antisymm
  · intro f hf
    by_cases hf₀ : f = 0
    · subst f
      apply subset_closure
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      simp
    · obtain ⟨_, a, ha, _, hcover, hcuts⟩ :=
        (mem_realDefinableClosure_iff_exists_coveringAnchor hp A hK hM hfull hsat hhom hκ hA f hf₀).mp hf
      obtain ⟨ψ, hψ, hmeas, hlim⟩ := exists_boundedParameterProducts_tendsto_of_measurable_ratio
        S K.compact.measurableSet hfull a f ha hcover hcuts
      apply mem_closure_of_tendsto hlim
      filter_upwards with n
      refine ⟨1, fun _ => a, fun _ => ψ n, fun _ => (n : ℝ≥0), fun _ => hψ n,
        fun _ => ha, fun _ => hmeas n, ?_⟩
      simp
  · rw [hD]
    apply closure_minimal _ D.toClosedSubmodule.isClosed
    rintro _ ⟨n, u, ψ, bound, hbound, hu, hcuts, rfl⟩
    apply D.toClosedSubmodule.toSubmodule.sum_mem
    intro i _
    change boundedParameterProduct S (u i) (ψ i) (bound i) (hbound i) ∈ (D : Set X)
    rw [← hD]
    exact realDefinableClosure_boundedParameterProduct hp hsat hhom hκ.le A hA
      K.compact.measurableSet hfull (u i) (hu i) (ψ i) (bound i) (hbound i) (hcuts i)

end
end NakanoLattices.BooleanNakanoSpace
