import NakanoLattices.MetricImaginaries.BallSymmetries
import NakanoLattices.MetricImaginaries.BinaryProductComponents
import NakanoLattices.MetricImaginaries.BinaryProductPermutations
import NakanoLattices.MeasureAlgebras.BooleanNakanoAutomorphism
import NakanoLattices.MeasureAlgebras.InducedAutomorphisms

/-! Proposition 11.9. The flip and transposition act by pullback on
the original Boolean algebra, the lattice and all the ball sorts. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

local notation "χ" => booleanScalarIndicator joins hj
local notation "σ" => booleanScalarSupport joins hj

def action (b : Bool) : MeasurePreservingAEEquiv (μ K) :=
  MeasurePreservingAEEquiv.ofMeasurableEquiv (symmetry K b) (preserving K b)

theorem fixes_exponent (b : Bool) :
    (action K b).rationalScalarPullback (exponent K).scalar = (exponent K).scalar := by
  change (action K b).rationalScalarPullback
    (coordinateModelScalar (μ K) (p K) (measurable_p K)).toRational =
    (coordinateModelScalar (μ K) (p K) (measurable_p K)).toRational
  rw [MeasurePreservingAEEquiv.rationalScalarPullback_coordinateModelScalar]
  have he : p K ∘ (action K b).forward = p K := preserves_exponent K b
  simp only [he]

def pullback (b : Bool) : LatticeLinearIsometry (Space K) (Space K) :=
  booleanAutomorphismIsometry (action K b).eventPullback (action K b).eventPullback_mass
    (fixes_exponent K b)

theorem onto (b : Bool) : Function.Surjective (pullback K b) :=
  booleanAutomorphismIsometry_surjective (action K b).eventPullback (action K b).eventPullback_mass
    (fixes_exponent K b)

theorem modular (b : Bool) (x : Space K) : cutModular (pullback K b x) = cutModular x :=
  booleanAutomorphismIsometry_modular (action K b).eventPullback (action K b).eventPullback_mass
    (fixes_exponent K b) x

theorem pullback_ind (b : Bool) (d : Events K) :
    pullback K b (ind K d) = ind K ((action K b).eventPullback d) := by
  apply BooleanNakanoSpace.ext
  apply IntrinsicRationalScalar.ext
  intro r
  rw [pullback, booleanAutomorphismIsometry_cut]
  change (action K b).eventPullback ((χ d).cut r) = (χ ((action K b).eventPullback d)).cut r
  rw [booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  split_ifs <;> simp

theorem fixes_unit (b : Bool) : pullback K b (a K) = a K := by
  rw [a, pullback_ind, map_top]

theorem on_parts (b i k j : Bool)
    (h : permute K b ⁻¹' bitSet K false i = bitSet K k j) :
    pullback K b (part K false i) = part K k j := by
  rw [part, part, pullback_ind]
  congr 1
  change (action K b).eventPullback (MeasureAlgebra.ofSet (μ K) _ (measurable_bitSet K false i)) =
    MeasureAlgebra.ofSet (μ K) _ (measurable_bitSet K k j)
  rw [MeasurePreservingAEEquiv.eventPullback_ofSet]
  congr 1

theorem flip_part (i : Bool) : pullback K false (part K false i) = part K false (!i) :=
  on_parts K _ _ _ _ (flip_preimage K i)

theorem swap_part (i : Bool) : pullback K true (part K false i) = part K true i :=
  on_parts K _ _ _ _ (swap_preimage K i)

theorem actions :
    pullback K false (u K) = v K ∧ pullback K false (v K) = u K ∧
    pullback K true (u K) = w K ∧ pullback K true (v K) = a K - w K ∧
    pullback K false (a K) = a K ∧ pullback K true (a K) = a K :=
  ⟨flip_part K true, flip_part K false, swap_part K true,
    (swap_part K false).trans (other_part K true true).symm, fixes_unit K _, fixes_unit K _⟩

open ContinuousLogic Nakano.ContinuousLogic

variable {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := massData) (p := exponent K) L hK
local notation "Θ" => cutModular (m := massData) (p := exponent K)
local notation "bound" => cutModular_toReal_le_modularBound (m := massData) (p := exponent K) L hK
local notation "diff" => abs_cutModular_toReal_sub_le_on_ball (m := massData) (p := exponent K) L hK

def ballMap (b : Bool) : Isomorphism (M).toPrestructure (M).toPrestructure :=
  ballAutomorphism Θ bound diff (pullback K b) (onto K b) (modular K b)

theorem ballMap_val (b : Bool) (r : BallRadius) (x : (M).Carrier r) :
    (ballMap K hK b r x).1 = pullback K b x.1 := rfl

/-- Extend either action along the specified elementary inclusion into
the monster. The equality holds on every original ball. -/
theorem extend (b : Bool) {N : Structure.{0,0,0,0} (nakanoSignature L)} {κ : Cardinal.{0}}
    (hhom : IsStronglyHomogeneous N κ) (hκ : Cardinal.aleph0 < κ)
    (e : ElementaryEmbedding (M).toPrestructure N.toPrestructure) :
    ∃ g : Isomorphism N.toPrestructure N.toPrestructure,
      ∀ r x, g r (e r x) = e r (ballMap K hK b r x) :=
  extend_ballAutomorphism hhom hκ e (ballMap K hK b) (denseBalls K hK) (dense_balls K hK)

end
end NakanoLattices.MetricImaginaries.BinaryProduct
