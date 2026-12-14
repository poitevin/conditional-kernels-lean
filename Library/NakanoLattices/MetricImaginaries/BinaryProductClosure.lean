import NakanoLattices.MetricImaginaries.BinaryProductNames
import NakanoLattices.MetricImaginaries.BinaryProductFlip
import NakanoLattices.MetricImaginaries.PairRealClosures

/-! Proposition 11.9. The real part of definable closure over the
unordered pair, in every ball of the monster. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open ContinuousLogic Nakano.ContinuousLogic

variable {D : Type} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {d : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hp : (2 : ℝ≥0∞) ^ d.upper ≤ L.k₀)
    (e : ElementaryEmbedding (originalBallStructure (m := coordinateModelMeasureData (μ K))
      (p := exponent K) L hK).toPrestructure (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

local notation "X" => BooleanNakanoSpace ν d
local notation "N" => originalBallStructure (m := ν) (p := d) L hp
local notation "Θ" => cutModular (m := ν) (p := d)
local notation "bN" => cutModular_toReal_le_modularBound (m := ν) (p := d) L hp
local notation "dN" => abs_cutModular_toReal_sub_le_on_ball (m := ν) (p := d) L hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := bN) (hdiff := dN)
open ContinuousLogic.UnorderedPairImaginary MetricImaginaries.Unordered

local notation "ι" => imageIsometry K hK hp e
local notation "r₁" => (1 : BallRadius)
local notation "r₂" => (r₁ + r₁)

local notation "ord" => ordered K hK hp e
local notation "entries₂" => entries N r₁ ord
local notation "anchor" => e r₁ (unitBall K)
local notation "named" => pointParameterFamily N («s» := r₁) anchor
local notation "V" => expanded N
local notation "P" => parameter N r₁ ord
local notation "AutEq" => Isomorphism (V).toPrestructure (V).toPrestructure

variable (hfull : (booleanScalarEvaluation (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)
    d.scalar).value K.values K.compact.measurableSet = ⊤)
variable {κ : Cardinal.{0}}
    (hsat : IsSaturated (originalBallStructure (m := ν) (p := d) L hp).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (originalBallStructure (m := ν) (p := d) L hp) κ)
    (hκ : Cardinal.aleph0 < κ)
    (hN : (atomlessCompactRangeTheory L K).Models
      (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

include hsat hhom hκ hN

/-- Lemma 11.4 fixes the sum in B₂. The real automorphism acts by
the same lattice map in B₂ and B₁, so it also fixes the unit name. -/
theorem fixes_sum (g : AutEq) (hg : g.Fixes P) :
    (Unordered.restrict N g).Fixes named := by
  have he : Unordered.restrict N g r₂ (total N ord) = total N ord :=
    g.fixed_of_mem_definableClosure hg (total_definable hN hsat hhom hκ ord)
  apply (fixes_iff_fixes_realBallParameters («Θ» := Θ) (hbound := bN) (hdiff := dN)
    (Unordered.restrict N g) named).mpr
  rw [real_anchor]
  intro x hx
  rw [mem_singleton_iff.mp hx, ← total_val, latticeIsometryOfModularBallEmbedding_apply_ball, he]

theorem over_sum (t : BallRadius) :
    definableClosure N named t ⊆ definableClosure V P (.inl t) := by
  intro x hx
  rw [definableClosure_eq_automorphismFixedPoints (saturated N hsat hκ)
    (homogeneous N hsat hhom hκ) hκ.le _ _ ((parameter_small N r₁ ord).trans hκ)]
  intro g hg
  exact (Unordered.restrict N g).fixed_of_mem_definableClosure
    (fixes_sum K hK hp e hsat hhom hκ hN g hg) hx

include hfull

set_option maxHeartbeats 1000000 in
/-- The first equality in Proposition 11.9. The forward inclusion uses
the independence of the first bit from the exponent. For the converse
we only need definability of the sum. -/
theorem unordered_closure (t : BallRadius) :
    definableClosure V P (.inl t) = definableClosure N named t := by
  refine Set.Subset.antisymm ?_ (over_sum K hK hp e hsat hhom hκ hN t)
  obtain ⟨g, hg, hact⟩ := exchange K hK hp e hhom hκ
  rw [definable_real hK hN hsat hhom hκ ord g hg t]
  rintro y ⟨hy, hfix⟩
  have hm : y.1 ∈ dcl entries₂ := ⟨⟨t, y, hy⟩, rfl⟩
  rw [ordered_closure K hK hp e hfull hsat hhom hκ hN entries₂
    ((entries_small N r₁ ord).trans hκ) (real_entries K hK hp e)] at hm
  obtain ⟨x, hx, he⟩ := hm
  have hflip : pullback K false x = x := by
    apply (ι).toLinearIsometry.injective
    change ι (pullback K false x) = ι x
    rw [← hact, he, latticeIsometryOfModularBallEmbedding_apply_ball, hfix]
  have hs := (anchor_small K hK hp e).trans hκ
  apply (ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ.le named hs
    (r := t) y).mpr
  change y.1 ∈ (fixedRealSublattice («Θ» := Θ) (hbound := bN) (hdiff := dN) named : Set X)
  rw [← realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le named hs,
    anchor_closure K hK hp e hfull hsat hhom hκ hN named hs (real_anchor K hK hp e)]
  exact ⟨x, fixed_mem_anchor K x hx hflip, he⟩

theorem real_closure :
    realBallParameters (E := X) (fun t => definableClosure V P (.inl t)) = dcl named :=
  congrArg (realBallParameters (E := X))
    (funext (unordered_closure K hK hp e hfull hsat hhom hκ hN))

end
end NakanoLattices.MetricImaginaries.BinaryProduct
