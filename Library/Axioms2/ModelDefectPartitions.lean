import Axioms2.ModelPartitionWitnesses
import Axioms2.ModelIndicatorMeasures
import Axioms2.PartitionCorrection
import Axioms2.IndicatorDefect

/-! The compiled partition axiom gives exact indicator partitions with
arbitrarily small weighted defect in the represented principal bands. -/

namespace Axioms2

open Set MeasureTheory GurarijBanachLattice ContinuousLogic
open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped Function BigOperators

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => modelReduct hM
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hM)

local instance defectPartitionBanachLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance defectPartitionOrder : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

/-- Uniform continuity transfers the compiled defect bounds to corrected
pieces on the original source ball. The correction supplies the desired
exact partition property. -/
theorem model_exists_small_weightedDefect_of_correction
    (f : E) (hf₀ : 0 ≤ f)
    {n N : BallRadius} {count : ℕ} (scales : PartitionDefect.ScaleFamily n N count)
    (ε : PositiveRational) {η : ℝ} (hε : (ε.value : ℝ) < η)
    (hN : BanachLatticeTerm.sumRadius (partitionPieceTail parameters interval scales ε) n ≤ N)
    (hball : ‖f‖ ≤ ((n : ℕ) : ℝ))
    {Cell : Type*} (indicator : Cell → E) :
    let m := partitionPieceTail parameters interval scales ε + 1
    ∀ (valid : (Fin m → Cell) → Prop),
      (∀ (e : Fin m → E) (d : ℝ), ‖f - ∑ i, e i‖ ≤ d →
        (∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ f)‖ ≤ d) →
        (∀ i, ‖e i ⊓ (f - e i)‖ ≤ d) →
        ∃ p, valid p ∧ ∀ i, ‖e i - indicator (p i)‖ ≤ (4 * (m : ℝ) + 6) * d ∧
          ‖indicator (p i)‖ ≤ ‖f‖) →
      ∃ p, valid p ∧ ∀ j, (∑ i, modelWeightedDefect hM (scales.scale j) (scales.positive j)
        (indicator (p i))) < η := by
  classical
  letI : CompleteSpace ((A).model.Carrier n) := hcomplete n
  let k := partitionPieceTail parameters interval scales ε
  let m := k + 1
  let B := Metric.closedBall (0 : E) ((n : ℕ) : ℝ)
  dsimp only
  intro valid correct
  have hf : f ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hball
  have hx' := hf
  rw [show B = Metric.closedBall (0 : E) ((n : ℕ) : ℝ) from rfl,
    ← (A).range_ballToCompletedSeparatedDirectedPoint_eq_closedBall n] at hx'
  obtain ⟨x, hx⟩ := hx'
  have hx₀ : 0 ≤ embed n x := hx ▸ hf₀
  let w (y : E) (j : Fin count) := modelWeightedDefect hM (scales.scale j) (scales.positive j) y
  have hw : UniformContinuousOn w B := by
    rw [uniformContinuousOn_iff_restrict]
    exact uniformContinuous_pi.mpr fun j => uniformContinuousOn_iff_restrict.mp
      (uniformContinuousOn_modelWeightedDefect hM scales j)
  let θ := (η - (ε.value : ℝ)) / 3
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp hw (θ / m) (div_pos hθ hm)
  let C : ℝ := 4 * m + 6
  have hC : 0 < C := by unfold C; positivity
  let τ := min (δ / (2 * C)) θ
  have hτ : 0 < τ := lt_min (div_pos hδ₀ (by positivity)) hθ
  have hτθ : τ ≤ θ := min_le_right _ _
  have hτδ : C * (2 * τ) ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_left (δ / (2 * C)) θ)
    nlinarith only [h]
  obtain ⟨ξ, hdrop, hξ⟩ := model_exists_partition_target hM scales ε hN x hx₀ hτ
  let d := rawPartitionDecompositionValue parameters hN M.toPrestructure ξ
  let target := rawExactPartitionDefectValue parameters interval scales
    (partitionPieceTerm parameters n k) M.toPrestructure ξ
  let e (i : Fin m) := embed n ((partitionPieceTerm parameters n k i).realize M.toPrestructure ξ)
  let dom := partitionPieceContext parameters n k
  let outer := partitionOuterContext parameters n
  have hwhole : (partitionWholeTerm parameters n k).realize M.toPrestructure ξ = x := by
    have he : Context.prependSortsAssignment M.toPrestructure dom
        (Context.takeSortsPrepend M.toPrestructure dom ξ) outer (fun _ => x) = ξ := by
      rw [← hdrop]
      exact Context.prependSortsAssignment_take_drop M.toPrestructure dom outer ξ
    rw [← he, partitionWholeTerm, Term.realize_variable]
    exact Context.Variable.lookup_prependSuffix_prependSortsAssignment
      M.toPrestructure dom _ outer (fun _ => x) (Context.Variable.ofIndex 0)
  have hdec := model_partitionDecomposition_bounds hM ξ hN
  change ‖embed n ((partitionWholeTerm parameters n k).realize M.toPrestructure ξ) - ∑ i, e i‖ ≤ d ∧
    (∀ i, ‖|e i| - e i‖ + ‖e i - (e i ⊓ embed n ((partitionWholeTerm parameters n k).realize
      M.toPrestructure ξ))‖ ≤ 2 * d) ∧
    (∀ i, ‖e i ⊓ (embed n ((partitionWholeTerm parameters n k).realize M.toPrestructure ξ) - e i)‖ ≤ d)
    at hdec
  rw [hwhole, hx] at hdec
  have hd₀ : 0 ≤ d := (norm_nonneg _).trans hdec.1
  change d + max (target - (ε.value : ℝ)) 0 < τ at hξ
  have hd : d < τ := hξ.trans_le' (le_add_of_nonneg_right (le_max_right _ _))
  have ht : target < (ε.value : ℝ) + τ := by
    linarith [le_max_left (target - (ε.value : ℝ)) 0]
  have hd' : d ≤ 2 * d := by linarith
  obtain ⟨p, hp, hcorr⟩ := correct e (2 * d) (hdec.1.trans hd') hdec.2.1
    (fun i => (hdec.2.2 i).trans hd')
  refine ⟨p, hp, fun j => ?_⟩
  let z (i : Fin m) := indicator (p i)
  have heB (i : Fin m) : e i ∈ B := by
    change e i ∈ Metric.closedBall (0 : E) ((n : ℕ) : ℝ)
    rw [← (A).range_ballToCompletedSeparatedDirectedPoint_eq_closedBall n]
    exact ⟨_, rfl⟩
  have hzB (i : Fin m) : z i ∈ B := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using (hcorr i).2.trans hball
  have hclose (i : Fin m) : dist (z i) (e i) < δ := by
    rw [dist_comm, dist_eq_norm]
    have hc : ‖e i - z i‖ ≤ C * (2 * d) := (hcorr i).1
    exact hc.trans_lt ((mul_lt_mul_of_pos_left (by linarith : 2 * d < 2 * τ) hC).trans_le hτδ)
  have hterm (i : Fin m) : w (z i) j ≤ w (e i) j + θ / m := by
    have hq := (dist_le_pi_dist (w (z i)) (w (e i)) j).trans_lt
      (hδ _ (hzB i) _ (heB i) (hclose i))
    rw [Real.dist_eq] at hq
    linarith [(abs_lt.mp hq).2]
  have hsum : (∑ i, w (z i) j) ≤ (∑ i, w (e i) j) + θ := by
    calc
      _ ≤ ∑ i, (w (e i) j + θ / m) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp [Finset.sum_add_distrib, mul_div_cancel₀, hm.ne']
  have htarget : (∑ i, w (e i) j) ≤ target := by
    unfold target rawExactPartitionDefectValue
    simp only [w, e, ← model_rawWeightedValue hM]
    exact Finset.le_sup' (f := fun j => ∑ i,
      PartitionDefect.rawWeightedValue parameters interval scales j M.toPrestructure
        (partitionPieceTerm parameters n k i) ξ) (Finset.mem_univ j)
  change (∑ i, w (z i) j) < η
  linarith [show (ε.value : ℝ) + 3 * θ = η by dsimp [θ]; ring]

/-- With the source and ambient sorts fixed, the scheduled axiom's
approximate witnesses can be replaced by an exact measurable partition.
The replacement has small weighted defect for every test scale. -/
theorem model_exists_small_weightedDefect_partition
    (u : E) (hu : 0 ≤ u)
    (R : BandRepresentation (principalBandSublattice u hu).Space (principalBandUnit u hu))
    {a : Set R.carrier} (ha : @MeasurableSet _ R.measurable a)
    {n N : BallRadius} {count : ℕ} (scales : PartitionDefect.ScaleFamily n N count)
    (ε : PositiveRational) {η : ℝ} (hε : (ε.value : ℝ) < η)
    (hN : BanachLatticeTerm.sumRadius (partitionPieceTail parameters interval scales ε) n ≤ N)
    (hball : ‖(R.indicator ha).1‖ ≤ ((n : ℕ) : ℝ)) :
    let m := partitionPieceTail parameters interval scales ε + 1
    ∃ (p : Fin m → Set R.carrier) (hp : ∀ i, @MeasurableSet _ R.measurable (p i)),
      Pairwise (Disjoint on p) ∧ (⋃ i, p i) = a ∧
      ∀ j, (∑ i, modelWeightedDefect hM (scales.scale j) (scales.positive j)
        (R.indicator (hp i)).1) < η := by
  letI := (principalBandSublattice u hu).spaceRealBanachLattice
  let Cell := {s : Set R.carrier // @MeasurableSet _ R.measurable s}
  let m := partitionPieceTail parameters interval scales ε + 1
  let valid (p : Fin m → Cell) := Pairwise (Disjoint on fun i => (p i).1) ∧
    (⋃ i, (p i).1) = a
  have h := model_exists_small_weightedDefect_of_correction hM (R.indicator ha).1
    (R.indicator_nonneg ha) scales ε hε hN hball
    (fun b : Cell => (R.indicator b.2).1) valid
  obtain ⟨p, hp, hsmall⟩ := h (by
    intro e d hsum hclip hcomp
    obtain ⟨b, hb, hd, hcover, hcorr⟩ :=
      exists_principalBand_indicator_partition_of_decomposition hu R (Nat.succ_pos _)
        ha e hsum hclip hcomp
    exact ⟨fun i => ⟨b i, hb i⟩, ⟨hd, hcover⟩, hcorr⟩)
  exact ⟨fun i => (p i).1, fun i => (p i).2, hp.1, hp.2, hsmall⟩

theorem exists_partitionScaleFamily (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) (n : BallRadius) {count : ℕ}
    [Nonempty (Fin count)] (q : Fin count → ℚ) (hq : ∀ j, 0 < q j)
    (hinv : ∀ j, ∃ i, q i = (q j)⁻¹) (ε : PositiveRational) :
    ∃ (N : BallRadius) (scales : PartitionDefect.ScaleFamily n N count),
      scales.scale = q ∧
      BanachLatticeTerm.sumRadius (partitionPieceTail parameters interval scales ε) n ≤ N := by
  let radius (i : Fin count) :=
    max (ClosedBallModel.scalarRadius (q i) n) (ClosedBallModel.scalarRadius (q i)⁻¹ n)
  let N₀ := Finset.univ.sup' Finset.univ_nonempty radius
  have hb (p : ℚ) {N : BallRadius} (hN : ClosedBallModel.scalarRadius p n ≤ N) :
      p.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0) :=
    (ClosedBallModel.scalarRadius_bound p n).trans (by exact_mod_cast hN)
  have hr (i : Fin count) : radius i ≤ N₀ := Finset.le_sup' radius (Finset.mem_univ i)
  let scales (N : BallRadius) (hN : N₀ ≤ N) : PartitionDefect.ScaleFamily n N count :=
    { scale := q
      positive := hq
      forwardBound := fun i => hb (q i) ((le_max_left _ _).trans ((hr i).trans hN))
      backwardBound := fun i => hb (q i)⁻¹ ((le_max_right _ _).trans ((hr i).trans hN))
      nonempty := inferInstance
      inverseClosed := hinv }
  let bound := BanachLatticeTerm.sumRadius
    (partitionPieceTail parameters interval (scales N₀ le_rfl) ε) n
  exact ⟨max N₀ bound, scales _ (le_max_left _ _), rfl, le_max_right _ _⟩

/-- In the principal-band coordinates of a complete model, every measurable
set has an exact finite partition with arbitrarily small total logarithmic
defect at each requested scale. Null cells have zero weight. -/
theorem model_exists_small_indicatorDefect_partition
    (u : E) (hu : 0 ≤ u)
    {a : Set (modelPrincipalBandRepresentation hM u hu).carrier}
    (ha : @MeasurableSet _ (modelPrincipalBandRepresentation hM u hu).measurable a)
    {count : ℕ} [Nonempty (Fin count)] (q : Fin count → ℚ) (hq : ∀ j, 0 < q j)
    (hinv : ∀ j, ∃ i, q i = (q j)⁻¹) {η : ℝ} (hη : 0 < η) :
    let R := modelPrincipalBandRepresentation hM u hu
    let Θ := modelPrincipalBandScalingModular hM u hu
    ∃ (m : ℕ) (p : Fin m → Set R.carrier) (hp : ∀ i, @MeasurableSet _ R.measurable (p i)),
      Pairwise (Disjoint on p) ∧ (⋃ i, p i) = a ∧
      ∀ j, (∑ i, indicatorWeightedDefect R Θ (hp i) (Real.log (q j : ℝ))) < η := by
  let R := modelPrincipalBandRepresentation hM u hu
  let Θ := modelPrincipalBandScalingModular hM u hu
  obtain ⟨ε₀, hε₀, hε₁⟩ := exists_rat_btwn hη
  let ε : PositiveRational := ⟨ε₀, by exact_mod_cast hε₀⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖(R.indicator ha).1‖
  let n : BallRadius := ⟨k + 1, Nat.succ_pos _⟩
  have hn : ‖(R.indicator ha).1‖ ≤ ((n : ℕ) : ℝ) := hk.le.trans (by
    change (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ k)
  obtain ⟨N, scales, hscales, hN⟩ := exists_partitionScaleFamily parameters interval n q hq hinv ε
  obtain ⟨p, hp, hd, hcover, hsmall⟩ :=
    model_exists_small_weightedDefect_partition hM u hu R ha scales ε hε₁ hN hn
  refine ⟨_, p, hp, hd, hcover, fun j => ?_⟩
  apply lt_of_le_of_lt _ (hsmall j)
  apply Finset.sum_le_sum
  intro i _
  have hqj : scales.scale j = q j := congrFun hscales j
  rw [← hqj]
  exact indicatorWeightedDefect_le_semanticRaw R interval Θ (hp i) (scales.scale j) (scales.positive j)

end
end Axioms2
