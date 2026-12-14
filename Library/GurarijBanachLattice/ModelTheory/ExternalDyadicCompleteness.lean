import GurarijBanachLattice.ModelTheory.ExternalDyadicAdditiveGroup
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of the dyadic hull

Every norm-bounded hull point can be represented at one prescribed sufficiently
large dyadic scale.  Consequently a Cauchy sequence can be moved into a single
copy of the complete external carrier.  This file develops that common-scale
description and uses it to prove completeness of the dyadic hull.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

open Filter
open scoped Topology

attribute [local instance] metricSpace completeSpace

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Insert an external carrier point at a prescribed dyadic scale. -/
def atScale (exponent : ℕ) (point : model.Carrier) :
    DyadicBalancedHull model modelTheory :=
  Quotient.mk'' (DyadicScalePoint.mk exponent point)

/-- The hull norm at one prescribed scale. -/
@[simp]
theorem norm_atScale (exponent : ℕ) (point : model.Carrier) :
    ‖atScale modelTheory exponent point‖ =
      (2 : ℝ) ^ exponent * (model.normPredicate point : ℝ) :=
  rfl

/-- The hull metric at a fixed scale is the external metric multiplied by
`2^(exponent+1)`. -/
theorem dist_atScale (exponent : ℕ) (first second : model.Carrier) :
    dist (atScale modelTheory exponent first)
        (atScale modelTheory exponent second) =
      (2 : ℝ) ^ (exponent + 1) * dist first second := by
  rw [dist_eq_norm, sub_eq_add_neg]
  change
    norm modelTheory
        (add modelTheory
          (Quotient.mk'' (DyadicScalePoint.mk exponent first))
          (neg modelTheory
            (Quotient.mk'' (DyadicScalePoint.mk exponent second)))) =
      (2 : ℝ) ^ (exponent + 1) * dist first second
  rw [neg_mk, add_mk, norm_mk]
  unfold DyadicScalePoint.scaledNorm DyadicScalePoint.add
    DyadicScalePoint.neg
  dsimp only
  rw [radialContractionPow_neg modelTheory,
    ← model.dist_eq_normPredicate_midpoint_neg,
    dist_radialContractionPow modelTheory]
  have powerCancel :
      (2 : ℝ) ^ exponent * (1 / 2 : ℝ) ^ exponent = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (2 : ℝ) ^ (exponent + exponent + 1) *
          ((1 / 2 : ℝ) ^ exponent * dist first second) =
        ((2 : ℝ) ^ exponent * (1 / 2 : ℝ) ^ exponent) *
          ((2 : ℝ) ^ (exponent + 1) * dist first second) := by
      rw [show exponent + exponent + 1 = exponent + (exponent + 1) by
        omega, pow_add]
      ring
    _ = (2 : ℝ) ^ (exponent + 1) * dist first second := by
      rw [powerCancel, one_mul]

/-- Each fixed-scale insertion map is injective. -/
theorem atScale_injective (exponent : ℕ) :
    Function.Injective (atScale modelTheory exponent) := by
  intro first second equality
  have distanceEquality := congrArg
    (fun point => dist point (atScale modelTheory exponent second)) equality
  change
    dist (atScale modelTheory exponent first)
        (atScale modelTheory exponent second) =
      dist (atScale modelTheory exponent second)
        (atScale modelTheory exponent second) at distanceEquality
  rw [dist_atScale, dist_self] at distanceEquality
  apply dist_eq_zero.mp
  have scalePositive : 0 < (2 : ℝ) ^ (exponent + 1) := by positivity
  nlinarith [show 0 ≤ dist first second from dist_nonneg]

/-- Any point whose norm is at most `2^exponent` has a representative at
exactly that scale. -/
theorem exists_atScale_of_norm_le
    (exponent : ℕ) (point : DyadicBalancedHull model modelTheory)
    (pointBound : ‖point‖ ≤ (2 : ℝ) ^ exponent) :
    ∃ carrierPoint, atScale modelTheory exponent carrierPoint = point := by
  refine Quotient.ind' ?_ point pointBound
  intro representative representativeBound
  change DyadicScalePoint.scaledNorm representative ≤
    (2 : ℝ) ^ exponent at representativeBound
  by_cases scaleOrder : representative.exponent ≤ exponent
  · let shift := exponent - representative.exponent
    refine ⟨radialContractionPow model shift representative.point, ?_⟩
    apply Quotient.sound'
    change DyadicScalePoint.Equivalent
      (DyadicScalePoint.mk exponent
        (radialContractionPow model shift representative.point))
      representative
    unfold DyadicScalePoint.Equivalent
    dsimp only
    rw [← radialContractionPow_add]
    congr 2
    omega
  · let shift := representative.exponent - exponent
    have representativeSmall :
        (model.normPredicate representative.point : ℝ) ≤
          (1 / 2 : ℝ) ^ shift := by
      have exponentIdentity :
          representative.exponent = exponent + shift := by
        dsimp only [shift]
        omega
      unfold DyadicScalePoint.scaledNorm at representativeBound
      rw [exponentIdentity, pow_add] at representativeBound
      have firstFactorPositive : 0 < (2 : ℝ) ^ exponent := by positivity
      have productBound :
          (2 : ℝ) ^ shift *
              (model.normPredicate representative.point : ℝ) ≤ 1 := by
        nlinarith
      calc
        (model.normPredicate representative.point : ℝ) ≤
            1 / (2 : ℝ) ^ shift :=
          (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ shift)).2
            (by simpa only [mul_comm] using productBound)
        _ = (1 / 2 : ℝ) ^ shift := by
          rw [div_pow]
          norm_num
    refine ⟨radialExpansionPow modelTheory shift representative.point
      representativeSmall, ?_⟩
    apply Quotient.sound'
    change DyadicScalePoint.Equivalent
      (DyadicScalePoint.mk exponent
        (radialExpansionPow modelTheory shift representative.point
          representativeSmall))
      representative
    unfold DyadicScalePoint.Equivalent
    dsimp only
    have exponentIdentity :
        representative.exponent = exponent + shift := by
      dsimp only [shift]
      omega
    rw [exponentIdentity, radialContractionPow_add,
      radialContractionPow_radialExpansionPow]

/-- The image of one fixed external scale is exactly the corresponding
closed norm ball in the dyadic hull. -/
theorem range_atScale (exponent : ℕ) :
    Set.range (atScale modelTheory exponent) =
      {point | ‖point‖ ≤ (2 : ℝ) ^ exponent} := by
  ext point
  constructor
  · rintro ⟨carrierPoint, rfl⟩
    change ‖atScale modelTheory exponent carrierPoint‖ ≤
      (2 : ℝ) ^ exponent
    rw [norm_atScale]
    exact mul_le_of_le_one_right (by positivity)
      (model.normPredicate carrierPoint).2.2
  · intro pointBound
    exact exists_atScale_of_norm_le modelTheory exponent point pointBound

/-- Each fixed-scale copy of the complete external carrier is a closed norm
ball in the hull. -/
theorem isClosed_range_atScale (exponent : ℕ) :
    IsClosed (Set.range (atScale modelTheory exponent)) := by
  rw [range_atScale modelTheory]
  exact isClosed_le continuous_norm continuous_const

/-- Every Cauchy sequence in the dyadic hull converges.  A uniform norm bound
puts the whole sequence in one fixed-scale copy of the complete external
carrier. -/
theorem cauchySeq_tendsto
    (sequence : ℕ → DyadicBalancedHull model modelTheory)
    (sequenceCauchy : CauchySeq sequence) :
    ∃ limit, Tendsto sequence atTop (𝓝 limit) := by
  obtain ⟨distanceBound, distanceLe⟩ :=
    Metric.isBounded_range_iff.mp sequenceCauchy.isBounded_range
  obtain ⟨exponent, exponentLarge⟩ :=
    exists_nat_gt (distanceBound + ‖sequence 0‖)
  have natCastLePowerAll : ∀ index : ℕ,
      (index : ℝ) ≤ (2 : ℝ) ^ index := by
    intro index
    induction index with
    | zero => norm_num
    | succ index induction =>
        rw [Nat.cast_succ, pow_succ]
        have powerNonnegative : 0 ≤ (2 : ℝ) ^ index := by positivity
        have oneLePower : 1 ≤ (2 : ℝ) ^ index := by
          exact one_le_pow₀ (by norm_num)
        nlinarith
  have natCastLePower := natCastLePowerAll exponent
  have sequenceBound (index : ℕ) :
      ‖sequence index‖ ≤ (2 : ℝ) ^ exponent := by
    calc
      ‖sequence index‖ = dist (sequence index) 0 :=
        (dist_zero_right (sequence index)).symm
      _ ≤ dist (sequence index) (sequence 0) + dist (sequence 0) 0 :=
        dist_triangle _ _ _
      _ ≤ distanceBound + ‖sequence 0‖ := by
        exact add_le_add (distanceLe index 0) (dist_zero_right _).le
      _ ≤ (exponent : ℝ) := exponentLarge.le
      _ ≤ (2 : ℝ) ^ exponent := natCastLePower
  choose carrierSequence carrierRepresentation using fun index =>
    exists_atScale_of_norm_le modelTheory exponent (sequence index)
      (sequenceBound index)
  have carrierCauchy : CauchySeq carrierSequence := by
    rw [Metric.cauchySeq_iff] at sequenceCauchy ⊢
    intro epsilon epsilonPositive
    have scalePositive : 0 < (2 : ℝ) ^ (exponent + 1) := by positivity
    obtain ⟨threshold, close⟩ :=
      sequenceCauchy ((2 : ℝ) ^ (exponent + 1) * epsilon)
        (mul_pos scalePositive epsilonPositive)
    refine ⟨threshold, fun first firstLarge second secondLarge => ?_⟩
    have hullClose := close first firstLarge second secondLarge
    rw [← carrierRepresentation first, ← carrierRepresentation second,
      dist_atScale modelTheory] at hullClose
    nlinarith [show 0 ≤ dist (carrierSequence first)
      (carrierSequence second) from dist_nonneg]
  obtain ⟨carrierLimit, carrierTendsto⟩ :=
    cauchySeq_tendsto_of_complete carrierCauchy
  refine ⟨atScale modelTheory exponent carrierLimit, ?_⟩
  rw [Metric.tendsto_atTop] at carrierTendsto ⊢
  intro epsilon epsilonPositive
  have scalePositive : 0 < (2 : ℝ) ^ (exponent + 1) := by positivity
  obtain ⟨threshold, close⟩ := carrierTendsto
    (epsilon / (2 : ℝ) ^ (exponent + 1))
    (div_pos epsilonPositive scalePositive)
  refine ⟨threshold, fun index indexLarge => ?_⟩
  rw [← carrierRepresentation index, dist_atScale modelTheory]
  have carrierClose := close index indexLarge
  have scaledClose := (lt_div_iff₀ scalePositive).1 carrierClose
  simpa only [mul_comm] using scaledClose

/-- The algebraic dyadic hull is already complete: every Cauchy sequence is
eventually controlled inside, in fact globally representable in, one closed
dyadic scale. -/
noncomputable instance instCompleteSpace :
    CompleteSpace (DyadicBalancedHull model modelTheory) :=
  Metric.complete_of_cauchySeq_tendsto (cauchySeq_tendsto modelTheory)

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
