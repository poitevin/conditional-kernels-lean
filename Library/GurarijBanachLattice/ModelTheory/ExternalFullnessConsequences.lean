import GurarijBanachLattice.ModelTheory.ExternalBanachSpaceAxioms
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Exact radial consequences of fullness

The fullness sentence only asserts arbitrarily good approximate doubles.
This file combines its infimum semantics with completeness and the exact
half-distance law to obtain an actual double for every point of norm at most
one half.  This is the first constructive step in the Banach-space
reconstruction theorem.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace BoundedUnitBall.ExternalStructure

open Filter
open scoped Topology

attribute [local instance] metricSpace completeSpace

/-- A half-similarity from a complete metric space has closed range in any
metric target.  The sequential proof is the completeness mechanism needed
to turn approximate fullness witnesses into exact ones. -/
private theorem exists_preimage_of_half_similarity
    {Source : Type u} {Target : Type v}
    [MetricSpace Source] [CompleteSpace Source] [MetricSpace Target]
    (map : Source → Target)
    (distance : ∀ first second,
      dist (map first) (map second) =
        (1 / 2 : ℝ) * dist first second)
    (point : Target)
    (approximate : ∀ ε : ℝ, 0 < ε →
      ∃ preimage : Source, dist (map preimage) point < ε) :
    ∃ preimage : Source, map preimage = point := by
  choose preimages preimagesClose using fun index : ℕ =>
    approximate (((index : ℝ) + 1)⁻¹) (by positivity)
  have radiiTendsto :
      Tendsto (fun index : ℕ => (((index : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have imagesTendsto : Tendsto (fun index => map (preimages index)) atTop
      (𝓝 point) := by
    rw [Metric.tendsto_atTop]
    intro ε εPositive
    obtain ⟨index, radiusSmall⟩ := Filter.eventually_atTop.1
      (radiiTendsto.eventually (Iio_mem_nhds εPositive))
    exact ⟨index, fun later laterLarge =>
      (preimagesClose later).trans (radiusSmall later laterLarge)⟩
  have preimagesCauchy : CauchySeq preimages := by
    have imagesCauchy : CauchySeq (fun index => map (preimages index)) :=
      imagesTendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at imagesCauchy ⊢
    intro ε εPositive
    obtain ⟨index, eventuallyClose⟩ :=
      imagesCauchy (ε / 2) (half_pos εPositive)
    refine ⟨index, ?_⟩
    intro first firstLarge second secondLarge
    have imageDistance :=
      eventuallyClose first firstLarge second secondLarge
    rw [distance] at imageDistance
    linarith [show 0 ≤ dist (preimages first) (preimages second) from
      dist_nonneg]
  obtain ⟨preimage, preimagesTendsto⟩ :=
    cauchySeq_tendsto_of_complete preimagesCauchy
  have mapLipschitz : LipschitzWith 1 map := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    rw [distance]
    simp only [NNReal.coe_one, one_mul]
    linarith [show 0 ≤ dist first second from dist_nonneg]
  have mappedPreimagesTendsto :
      Tendsto (fun index => map (preimages index)) atTop (𝓝 (map preimage)) :=
    (mapLipschitz.continuous.tendsto preimage).comp preimagesTendsto
  exact ⟨preimage,
    tendsto_nhds_unique mappedPreimagesTendsto imagesTendsto⟩

/-- The displayed `(ID)`, `(PRM)`, and `(HOM)` conditions imply symmetry of
the primitive midpoint; it need not be added as a separate axiom. -/
theorem midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (left right : model.Carrier) :
    model.midpoint left right = model.midpoint right left := by
  have outerEquality :
      model.midpoint (model.midpoint left right) right =
        model.midpoint (model.midpoint right left) right := by
    calc
      model.midpoint (model.midpoint left right) right =
          model.midpoint (model.midpoint left right)
            (model.midpoint right right) := by
        rw [midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory]
      _ = model.midpoint (model.midpoint right left)
            (model.midpoint right right) :=
        midpoint_medial_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory left right right right
      _ = model.midpoint (model.midpoint right left) right := by
        rw [midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory]
  apply dist_eq_zero.mp
  have scaledDistance :=
    dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.midpoint left right) (model.midpoint right left) right
  rw [outerEquality, dist_self] at scaledDistance
  linarith [dist_nonneg (x := model.midpoint left right)
    (y := model.midpoint right left)]

/-- `(NORM)` forces the distinguished zero to have norm-predicate value
zero. -/
theorem normPredicate_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :
    (model.normPredicate model.zero : ℝ) = 0 := by
  have normLaw :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory model.zero
  rw [dist_self] at normLaw
  linarith [(model.normPredicate model.zero).2.1]

/-- The signature modulus and `(ID)`, `(NORM)` give convexity of the norm
predicate along primitive midpoints. -/
theorem normPredicate_midpoint_le_average_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (left right : model.Carrier) :
    (model.normPredicate (model.midpoint left right) : ℝ) ≤
      ((model.normPredicate left : ℝ) +
        (model.normPredicate right : ℝ)) / 2 := by
  have midpointDistance := model.midpoint_dist_le left right model.zero model.zero
  rw [midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory] at midpointDistance
  have midpointNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.midpoint left right)
  have leftNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory left
  have rightNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory right
  rw [midpointNorm, leftNorm, rightNorm] at midpointDistance
  linarith

/-- Repeatedly averaging a point with the current iterate, starting at zero,
converges to that point in every model of the concrete axioms. -/
theorem tendsto_iterate_midpoint_left
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    Tendsto
      (fun index =>
        (fun current => model.midpoint point current)^[index] model.zero)
      atTop (𝓝 point) := by
  letI : Nonempty model.Carrier := ⟨model.zero⟩
  let half : NNReal := ⟨1 / 2, by norm_num⟩
  let map : model.Carrier → model.Carrier :=
    fun current => model.midpoint point current
  have contraction : ContractingWith half map := by
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < 1
      norm_num
    apply LipschitzWith.of_dist_le_mul
    intro first second
    dsimp only [map, half]
    rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory point first,
      midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory point second,
      dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory]
    rfl
  have pointFixed : Function.IsFixedPt map point := by
    exact midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory point
  have fixedPointEq : ContractingWith.fixedPoint map contraction = point :=
    (contraction.fixedPoint_unique pointFixed).symm
  simpa only [map, fixedPointEq] using
    (contraction.tendsto_iterate_fixedPoint model.zero)

/-- At each fixed universal point, a model of the concrete theory assigns
infimum zero to the possible fullness witnesses. -/
theorem iInf_fullnessBody_eq_zero
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    (⨅ existentialBlock : Fin 1 → model.Carrier,
        model.evalQF fullnessBody
          (RationalFormula.blockAssignment 1 existentialBlock
            (fun _ => point))) = clampTruthValue 0 := by
  have sentenceZero :=
    sentenceValue_fullnessSentence_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory
  unfold fullnessSentence at sentenceZero
  rw [sentenceValue_inductiveQF] at sentenceZero
  apply le_antisymm
  · rw [← sentenceZero]
    exact le_iSup
      (fun universalAssignment : Fin 1 → model.Carrier =>
        ⨅ existentialBlock : Fin 1 → model.Carrier,
          model.evalQF fullnessBody
            (RationalFormula.blockAssignment 1 existentialBlock
              universalAssignment))
      (fun _ => point)
  · have clampZero_eq_bot : clampTruthValue 0 = (⊥ : TruthValue) := by
      apply Subtype.ext
      simp [clampTruthValue]
    rw [clampZero_eq_bot]
    exact bot_le

/-- If a point lies strictly inside the norm-one-half ball, fullness supplies
midpoint-with-zero witnesses at every positive metric accuracy. -/
theorem exists_approximate_double_of_normPredicate_lt_half
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) < 1 / 2)
    (ε : ℝ) (εPositive : 0 < ε) :
    ∃ preimage : model.Carrier,
      dist (model.midpoint preimage model.zero) point < ε := by
  let shortfall : ℝ := (1 / 2 : ℝ) - (model.normPredicate point : ℝ)
  have shortfallPositive : 0 < shortfall := by
    dsimp [shortfall]
    linarith
  let accuracy : ℝ := min (shortfall / 2) ε
  have accuracyPositive : 0 < accuracy := by
    exact lt_min (half_pos shortfallPositive) εPositive
  have accuracyLeShortfall : accuracy < shortfall := by
    calc
      accuracy ≤ shortfall / 2 := min_le_left _ _
      _ < shortfall := by linarith
  have accuracyLeOne : accuracy ≤ 1 := by
    have predicateNonnegative :
        0 ≤ (model.normPredicate point : ℝ) :=
      (model.normPredicate point).2.1
    calc
      accuracy ≤ shortfall / 2 := min_le_left _ _
      _ ≤ 1 := by
        dsimp [shortfall]
        linarith
  have infLt :
      (⨅ existentialBlock : Fin 1 → model.Carrier,
          model.evalQF fullnessBody
            (RationalFormula.blockAssignment 1 existentialBlock
              (fun _ => point))) < clampTruthValue accuracy := by
    rw [iInf_fullnessBody_eq_zero modelTheory point]
    change max 0 (min 1 (0 : ℝ)) < max 0 (min 1 accuracy)
    rw [min_eq_right accuracyLeOne, max_eq_right accuracyPositive.le]
    norm_num
    exact accuracyPositive
  obtain ⟨existentialBlock, blockClose⟩ := iInf_lt_iff.mp infLt
  let preimage := existentialBlock 0
  refine ⟨preimage, ?_⟩
  have assignment_eq :
      RationalFormula.blockAssignment 1 existentialBlock (fun _ => point) =
        ![preimage, point] := by
    funext coordinate
    fin_cases coordinate <;>
      rfl
  rw [assignment_eq] at blockClose
  change
    (model.evalQF fullnessBody ![preimage, point] : ℝ) <
      (clampTruthValue accuracy : ℝ) at blockClose
  rw [evalQF_fullnessBody_val] at blockClose
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at blockClose
  rw [clampTruthValue_val, min_eq_right accuracyLeOne,
    max_eq_right accuracyPositive.le] at blockClose
  rw [max_eq_right shortfallPositive.le] at blockClose
  have distanceLtAccuracy :
      dist (model.midpoint preimage model.zero) point < accuracy := by
    rcases (min_lt_iff.mp blockClose) with shortfallLt | distanceLt
    · exact False.elim ((not_le_of_gt accuracyLeShortfall) shortfallLt.le)
    · exact distanceLt
  exact distanceLtAccuracy.trans_le (min_le_right _ _)

/-- Every point strictly inside the norm-one-half ball has an exact double.
Completeness upgrades the approximate witnesses supplied by fullness. -/
theorem exists_double_of_normPredicate_lt_half
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) < 1 / 2) :
    ∃ preimage : model.Carrier,
      model.midpoint preimage model.zero = point := by
  apply exists_preimage_of_half_similarity
    (map := fun preimage => model.midpoint preimage model.zero)
    (point := point)
  · intro first second
    exact
      dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory first second model.zero
  · exact exists_approximate_double_of_normPredicate_lt_half
      modelTheory point pointSmall

/-- Every inward midpoint iterate has norm strictly below one half when its
fixed endpoint has norm at most one half. -/
theorem normPredicate_iterate_midpoint_left_lt_half
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2)
    (index : ℕ) :
    (model.normPredicate
        ((fun current => model.midpoint point current)^[index] model.zero) :
      ℝ) < 1 / 2 := by
  induction index with
  | zero =>
      simp only [Function.iterate_zero_apply]
      rw [normPredicate_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory]
      norm_num
  | succ index induction =>
      rw [Function.iterate_succ_apply']
      have midpointBound :=
        normPredicate_midpoint_le_average_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory point
            ((fun current => model.midpoint point current)^[index] model.zero)
      calc
        (model.normPredicate
            (model.midpoint point
              ((fun current => model.midpoint point current)^[index]
                model.zero)) : ℝ) ≤
            ((model.normPredicate point : ℝ) +
              (model.normPredicate
                ((fun current => model.midpoint point current)^[index]
                  model.zero) : ℝ)) / 2 := midpointBound
        _ < 1 / 2 := by linarith

/-- Fullness gives arbitrarily accurate doubles even on the boundary of the
norm-one-half ball.  Inward midpoint iterates reduce the boundary case to
the strict case. -/
theorem exists_approximate_double_of_normPredicate_le_half
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2)
    (ε : ℝ) (εPositive : 0 < ε) :
    ∃ preimage : model.Carrier,
      dist (model.midpoint preimage model.zero) point < ε := by
  obtain ⟨index, iteratesClose⟩ := Metric.tendsto_atTop.mp
    (tendsto_iterate_midpoint_left modelTheory point) ε εPositive
  let inwardPoint : model.Carrier :=
    (fun current => model.midpoint point current)^[index] model.zero
  have inwardPointSmall :
      (model.normPredicate inwardPoint : ℝ) < 1 / 2 :=
    normPredicate_iterate_midpoint_left_lt_half modelTheory point pointSmall
      index
  obtain ⟨preimage, preimageLaw⟩ :=
    exists_double_of_normPredicate_lt_half modelTheory inwardPoint
      inwardPointSmall
  refine ⟨preimage, ?_⟩
  rw [preimageLaw]
  exact iteratesClose index le_rfl

/-- Every point of norm at most one half has an exact double.  Thus the
fullness sentence really supplies the closed radial range condition intended
in the manuscript, including its boundary case. -/
theorem exists_double_of_normPredicate_le_half
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2) :
    ∃ preimage : model.Carrier,
      model.midpoint preimage model.zero = point := by
  apply exists_preimage_of_half_similarity
    (map := fun preimage => model.midpoint preimage model.zero)
    (point := point)
  · intro first second
    exact
      dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory first second model.zero
  · exact exists_approximate_double_of_normPredicate_le_half
      modelTheory point pointSmall

/-- Halving toward zero is injective; `(HOM)` therefore makes the fullness
double unique. -/
theorem midpoint_zero_injective_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :
    Function.Injective (fun point => model.midpoint point model.zero) := by
  intro first second midpointEquality
  apply dist_eq_zero.mp
  have scaledDistance :=
    dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory first second model.zero
  change model.midpoint first model.zero =
    model.midpoint second model.zero at midpointEquality
  rw [midpointEquality, dist_self] at scaledDistance
  linarith [show 0 ≤ dist first second from dist_nonneg]

/-- Halving toward zero divides the norm predicate exactly by two in a model
of the concrete theory. -/
theorem normPredicate_midpoint_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    (model.normPredicate (model.midpoint point model.zero) : ℝ) =
      (1 / 2 : ℝ) * (model.normPredicate point : ℝ) := by
  have zeroIdempotent :=
    midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory model.zero
  have distanceLaw :=
    dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory point model.zero model.zero
  rw [zeroIdempotent] at distanceLaw
  have midpointNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.midpoint point model.zero)
  have pointNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory point
  rw [midpointNorm, pointNorm] at distanceLaw
  linarith

/-- The canonical double of a point whose norm predicate is at most one
half.  Existence comes from fullness and uniqueness from `(HOM)`. -/
def radialDouble
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2) :
    model.Carrier :=
  Classical.choose
    (exists_double_of_normPredicate_le_half modelTheory point pointSmall)

/-- The canonical radial double contracts back to its source point. -/
@[simp]
theorem midpoint_radialDouble_zero
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2) :
    model.midpoint (radialDouble modelTheory point pointSmall) model.zero =
      point :=
  Classical.choose_spec
    (exists_double_of_normPredicate_le_half modelTheory point pointSmall)

/-- Any exact double agrees with the canonical radial double. -/
theorem eq_radialDouble_of_midpoint_zero_eq
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point preimage : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2)
    (preimageLaw : model.midpoint preimage model.zero = point) :
    preimage = radialDouble modelTheory point pointSmall := by
  apply
    midpoint_zero_injective_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory
  change model.midpoint preimage model.zero =
    model.midpoint (radialDouble modelTheory point pointSmall) model.zero
  rw [preimageLaw, midpoint_radialDouble_zero]

/-- The canonical radial double doubles the norm predicate exactly. -/
theorem normPredicate_radialDouble
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier)
    (pointSmall : (model.normPredicate point : ℝ) ≤ 1 / 2) :
    (model.normPredicate (radialDouble modelTheory point pointSmall) : ℝ) =
      2 * (model.normPredicate point : ℝ) := by
  have halfNorm :=
    normPredicate_midpoint_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (radialDouble modelTheory point pointSmall)
  rw [midpoint_radialDouble_zero] at halfNorm
  linarith

/-- Radial doubling expands distances by the exact factor two on its natural
domain. -/
theorem dist_radialDouble
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (first second : model.Carrier)
    (firstSmall : (model.normPredicate first : ℝ) ≤ 1 / 2)
    (secondSmall : (model.normPredicate second : ℝ) ≤ 1 / 2) :
    dist (radialDouble modelTheory first firstSmall)
        (radialDouble modelTheory second secondSmall) =
      2 * dist first second := by
  have halfDistance :=
    dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory
      (radialDouble modelTheory first firstSmall)
      (radialDouble modelTheory second secondSmall) model.zero
  rw [midpoint_radialDouble_zero, midpoint_radialDouble_zero] at halfDistance
  linarith

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
