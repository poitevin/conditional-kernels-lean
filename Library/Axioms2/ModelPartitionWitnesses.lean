import Axioms2.OrderContinuityModel

/-! Extract approximate lattice decompositions from the compiled partition
axiom and identify their norm and modular data in the reconstructed model. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory
open scoped BigOperators

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => modelReduct hM
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hM)

omit hcomplete in
include hM in
private theorem model_partitionTheory :
    Theory.Models (partitionTheory parameters interval (standardPartitionGuardSchedule parameters interval))
      M.toPrestructure :=
  (models_reconstructionTheory_iff.mp hM).2.2

theorem model_positivity_guard_zero (n : BallRadius) (a : M.Carrier n)
    (ha : 0 ≤ embed n a) :
    rawNormValue parameters M.toPrestructure (n + n)
      ((fragmentationPositivityGuardTerm parameters n).realize M.toPrestructure (fun _ => a)) = 0 := by
  rw [modelRawNorm_eq hM, fragmentationPositivityGuardTerm, BanachLatticeTerm.realize_toNakano]
  letI : ∀ j, CompleteSpace ((A).model.Carrier j) := hcomplete
  let f := (A).reconstructionIsomorphism.toEmbedding
  let t : Term banachLatticeSignature (unaryContext n) (n + n) :=
    BanachLatticeTerm.positivityDifference (.variable (.ofIndex 0))
  change ‖(f _ (t.realize (A).model.toPrestructure (fun _ => a))).1‖ = 0
  rw [f.realize_term]
  have hval : (t.realize _ (f.mapAssignment (fun _ => a))).1 = |embed n a| - embed n a := by
    dsimp only [t]
    simp [BanachLatticeTerm.positivityDifference]
    rfl
  rw [hval, abs_of_nonneg ha, sub_self, norm_zero]

/-- For any real error tolerance the scheduled partition clause yields a
target assignment with the same whole and literal target below that tolerance. -/
theorem model_exists_partition_target {n N : BallRadius} {scaleCount : ℕ}
    (scales : PartitionDefect.ScaleFamily n N scaleCount) (epsilon : PositiveRational)
    (sumBound : BanachLatticeTerm.sumRadius (partitionPieceTail parameters interval scales epsilon) n ≤ N)
    (a : M.Carrier n) (ha : 0 ≤ embed n a) {η : ℝ} (hη : 0 < η) :
    ∃ ξ : M.toPrestructure.Assignment
        (partitionTargetContext parameters n (partitionPieceTail parameters interval scales epsilon)),
      Context.dropPrepend M.toPrestructure
          (partitionWitnessSorts parameters n (partitionPieceTail parameters interval scales epsilon)) ξ =
        (fun _ => a) ∧
      rawPartitionTargetValue parameters interval scales sumBound epsilon M.toPrestructure ξ < η := by
  obtain ⟨q, hq₀, hqη⟩ := exists_rat_btwn (half_pos hη)
  let ρ : PositiveRational := ⟨q, by exact_mod_cast hq₀⟩
  let schedule := standardPartitionGuardSchedule parameters interval
  have hs := (PartitionAxiom.condition_satisfiedBy_iff parameters interval schedule n N scaleCount
    scales epsilon ρ sumBound M.toPrestructure).mp
    (model_partitionTheory hM _ ⟨.atTolerance n N scaleCount scales epsilon ρ sumBound, rfl⟩)
    (fun _ => a)
  have hres := hs (by rw [model_positivity_guard_zero hM n a ha]; exact PositiveRational.realValue_pos _)
  obtain ⟨ξ, hdrop, hξ⟩ := exists_partitionTarget_lt_add_of_residual
    parameters interval scales sumBound epsilon ρ M.toPrestructure (fun _ => a) hres (η / 2) (half_pos hη)
  exact ⟨ξ, hdrop, hξ.trans (by change (q : ℝ) + η / 2 < η; linarith)⟩

private def partitionTermValue {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
    (ξ : M.toPrestructure.Assignment domain) {n : BallRadius}
    (t : Term (nakanoSignature parameters) domain n) : E :=
  embed n (t.realize M.toPrestructure ξ)

section TermValues

variable {arity : ℕ} {domain : Context (nakanoSignature parameters) arity}
  (ξ : M.toPrestructure.Assignment domain)

local notation "value" => partitionTermValue hM ξ

omit hcomplete in
private theorem value_partitionInclusion {n N : BallRadius} (h : n ≤ N)
    (t : Term (nakanoSignature parameters) domain n) :
    value (partitionInclusionTerm h t) = value t :=
  (A).ballToCompleted_inclusion h _

omit hcomplete in
private theorem value_partitionNeg {n : BallRadius} (t : Term (nakanoSignature parameters) domain n) :
    value (partitionNegTerm t) = -value t := by
  unfold partitionNegTerm
  change embed n ((A).ballSmul (-1) n n _ (t.realize M.toPrestructure ξ)) = _
  have hcast : (((-1 : ℚ) : ℝ)) = -1 := by norm_num
  rw [ClosedBallModel.ballToCompleted_ballSmul, hcast]
  exact neg_one_smul ℝ (embed n (t.realize M.toPrestructure ξ))

omit hcomplete in
private theorem value_partitionAdd {n : BallRadius}
    (t v : Term (nakanoSignature parameters) domain n) :
    value (partitionAddTerm t v) = value t + value v := by
  have h : (partitionAddTerm t v).realize M.toPrestructure ξ =
      (A).ballAdd n (t.realize M.toPrestructure ξ) (v.realize M.toPrestructure ξ) := by
    change M.functionInterpretation (.add n) _ = M.functionInterpretation (.add n) _
    apply congrArg (M.functionInterpretation (.add n))
    funext i
    fin_cases i <;> rfl
  unfold partitionTermValue
  rw [h, ClosedBallModel.ballToCompleted_ballAdd]

omit hcomplete in
private theorem value_partitionSub {n : BallRadius}
    (t v : Term (nakanoSignature parameters) domain n) :
    value (partitionSubTerm t v) = value t - value v := by
  rw [partitionSubTerm, value_partitionAdd hM ξ, value_partitionNeg hM ξ, sub_eq_add_neg]

omit hcomplete in
private theorem value_partitionInf {n : BallRadius}
    (t v : Term (nakanoSignature parameters) domain n) :
    value (partitionInfTerm t v) = value t ⊓ value v := by
  have h : (partitionInfTerm t v).realize M.toPrestructure ξ =
      (A).ballInf n (t.realize M.toPrestructure ξ) (v.realize M.toPrestructure ξ) := by
    change M.functionInterpretation (.inf n) _ = M.functionInterpretation (.inf n) _
    apply congrArg (M.functionInterpretation (.inf n))
    funext i
    fin_cases i <;> rfl
  unfold partitionTermValue
  rw [h, ClosedBallModel.ballToCompleted_ballInf]

omit hcomplete in
private theorem value_partitionAbs {n : BallRadius} (t : Term (nakanoSignature parameters) domain n) :
    value (partitionAbsTerm t) = |value t| :=
  (A).ballToCompleted_ballAbs n _

omit hcomplete in
private theorem value_partitionIteratedSum {n : BallRadius} (k : ℕ)
    (t : Fin (k + 1) → Term (nakanoSignature parameters) domain n) :
    value (partitionIteratedSumTerm k t) = ∑ i, value (t i) := by
  induction k with
  | zero => simp [partitionIteratedSumTerm]
  | succ k ih =>
    let t' := partitionIteratedSumTerm k (fun i => t i.castSucc)
    let v := partitionInclusionTerm (BanachLatticeTerm.le_sumRadius k n) (t (Fin.last (k + 1)))
    calc
      value (partitionIteratedSumTerm (k + 1) t) = value (partitionAddTerm t' v) := rfl
      _ = value t' + value v := value_partitionAdd hM ξ t' v
      _ = ∑ i, value (t i) := by
        dsimp only [t', v]
        rw [value_partitionInclusion hM ξ, ih]
        exact (Fin.sum_univ_castSucc (fun i : Fin (k + 2) => value (t i))).symm

end TermValues

section DefectBounds

variable {n N : BallRadius} {k : ℕ}
  (ξ : M.toPrestructure.Assignment (partitionTargetContext parameters n k))

local notation "value" => partitionTermValue hM ξ
local notation "whole" => value (partitionWholeTerm parameters n k)
local notation "piece" => fun i => value (partitionPieceTerm parameters n k i)

omit hcomplete in
/-- The literal norm sum bounds all the reconstruction and component errors
needed by indicator correction. The two clipping terms are bounded together. -/
theorem model_partitionDecomposition_bounds (h : BanachLatticeTerm.sumRadius k n ≤ N) :
    let d := rawPartitionDecompositionValue parameters h M.toPrestructure ξ
    ‖whole - ∑ i, piece i‖ ≤ d ∧
      (∀ i, ‖|piece i| - piece i‖ + ‖piece i - (piece i ⊓ whole)‖ ≤ 2 * d) ∧
      (∀ i, ‖piece i ⊓ (whole - piece i)‖ ≤ d) := by
  dsimp only
  let e := partitionDecompositionIndexEquivFin k
  let g (j : Fin (Fintype.card (PartitionDecompositionIndex k))) : ℝ :=
    ‖value (partitionDecompositionNormTerm parameters h j).2‖
  have hg (i : PartitionDecompositionIndex k) :
      g (e.symm i) ≤ rawPartitionDecompositionValue parameters h M.toPrestructure ξ := by
    unfold rawPartitionDecompositionValue
    simp only [modelRawNorm_eq hM]
    exact Finset.single_le_sum (f := g) (fun j _ => norm_nonneg _) (Finset.mem_univ _)
  have hval (i : PartitionDecompositionIndex k) :
      partitionDecompositionIndexEquivFin k (e.symm i) = i := e.apply_symm_apply i
  constructor
  · have hh := hg (Sum.inl ())
    unfold g partitionDecompositionNormTerm at hh
    rw [hval (Sum.inl ())] at hh
    simp only [partitionReconstructionDifferenceTerm, value_partitionSub hM ξ,
      value_partitionInclusion hM ξ, value_partitionIteratedSum hM ξ] at hh
    exact hh
  · constructor
    · intro i
      have h₁ := hg (Sum.inr (Sum.inl (i, (1 : Fin 4))))
      have h₂ := hg (Sum.inr (Sum.inl (i, (2 : Fin 4))))
      unfold g partitionDecompositionNormTerm at h₁ h₂
      rw [hval (Sum.inr (Sum.inl (i, (1 : Fin 4))))] at h₁
      rw [hval (Sum.inr (Sum.inl (i, (2 : Fin 4))))] at h₂
      change ‖value (partitionPositivityDifferenceTerm (partitionPieceTerm parameters n k i))‖ ≤ _ at h₁
      change ‖value (partitionComponentOrderDifferenceTerm
        (partitionPieceTerm parameters n k i) (partitionWholeTerm parameters n k))‖ ≤ _ at h₂
      simp only [partitionPositivityDifferenceTerm, value_partitionSub hM ξ, value_partitionAbs hM ξ] at h₁
      simp only [partitionComponentOrderDifferenceTerm, value_partitionSub hM ξ,
        value_partitionInclusion hM ξ, value_partitionInf hM ξ] at h₂
      linarith
    · intro i
      have hh := hg (Sum.inr (Sum.inl (i, (3 : Fin 4))))
      unfold g partitionDecompositionNormTerm at hh
      rw [hval (Sum.inr (Sum.inl (i, (3 : Fin 4))))] at hh
      change ‖value (partitionComponentDisjointnessTerm
        (partitionPieceTerm parameters n k i) (partitionWholeTerm parameters n k))‖ ≤ _ at hh
      simp only [partitionComponentDisjointnessTerm, value_partitionSub hM ξ, value_partitionInf hM ξ,
        value_partitionInclusion hM ξ] at hh
      exact hh

end DefectBounds

/-- The decoded weighted defect of a lattice vector at a chosen rational
scale. -/
def modelWeightedDefect (q : ℚ) (hq : 0 < q) (x : E) : ℝ :=
  WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale interval q hq)
    (modelModular hM x) (modelModular hM ((q : ℝ) • x)) (modelModular hM (((q⁻¹ : ℚ) : ℝ) • x))

/-- The typed weighted-defect expression agrees with the decoded expression
on the reconstructed model. -/
theorem model_rawWeightedValue {n N : BallRadius} {count arity : ℕ}
    (scales : PartitionDefect.ScaleFamily n N count) (i : Fin count)
    {domain : Context (nakanoSignature parameters) arity}
    (t : Term (nakanoSignature parameters) domain n) (ξ : M.toPrestructure.Assignment domain) :
    PartitionDefect.rawWeightedValue parameters interval scales i M.toPrestructure t ξ =
      modelWeightedDefect hM (scales.scale i) (scales.positive i)
        (embed n (t.realize M.toPrestructure ξ)) := by
  unfold PartitionDefect.rawWeightedValue modelWeightedDefect
  let x := t.realize M.toPrestructure ξ
  let q := scales.scale i
  change WeightedDefect.semanticRaw _ (rawModularValue parameters M.toPrestructure n x)
    (rawModularValue parameters M.toPrestructure N ((A).ballSmul q n N (scales.forwardBound i) x))
    (rawModularValue parameters M.toPrestructure N ((A).ballSmul q⁻¹ n N (scales.backwardBound i) x)) = _
  simp only [← modelModular_ball hM, ClosedBallModel.ballToCompleted_ballSmul]
  rfl

/-- The decoded weighted defect has a uniform modulus on its source
ball, inherited from the normalized predicates and connective. -/
theorem uniformContinuousOn_modelWeightedDefect {n N : BallRadius} {count : ℕ}
    (scales : PartitionDefect.ScaleFamily n N count) (i : Fin count) :
    UniformContinuousOn (modelWeightedDefect hM (scales.scale i) (scales.positive i))
      (Metric.closedBall (0 : E) ((n : ℕ) : ℝ)) := by
  let q := scales.scale i
  let window := WeightedDefect.Window.ofScale interval q (scales.positive i)
  let base (j : BallRadius) (x : M.Carrier j) := M.predicateInterpretation (.modular j) (fun _ => x)
  have hbase (j : BallRadius) : UniformContinuous (base j) :=
    ((M.toPrestructure.predicate_controls (.modular j)).uniformContinuous).comp
      (uniformContinuous_pi.mpr fun _ => uniformContinuous_id)
  have hsmul (p : ℚ) (hp : p.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0)) :
      UniformContinuous ((A).ballSmul p n N hp) :=
    ((M.toPrestructure.function_controls (.smul p n N hp)).uniformContinuous).comp
      (uniformContinuous_pi.mpr fun _ => uniformContinuous_id)
  let vals (x : M.Carrier n) : Fin 3 → TruthValue :=
    ![base n x, base N ((A).ballSmul q n N (scales.forwardBound i) x),
      base N ((A).ballSmul q⁻¹ n N (scales.backwardBound i) x)]
  have hvals : UniformContinuous vals := by
    apply uniformContinuous_pi.mpr
    intro j
    fin_cases j
    · exact hbase n
    · exact (hbase N).comp (hsmul q (scales.forwardBound i))
    · exact (hbase N).comp (hsmul q⁻¹ (scales.backwardBound i))
  let raw (v : Fin 3 → TruthValue) :=
    (modularBound parameters n : ℝ) *
      WeightedDefect.raw window ((modularBound parameters N : ℝ) / (modularBound parameters n : ℝ)) v
  have hraw : UniformContinuous raw :=
    CompactSpace.uniformContinuous_of_continuous
      (continuous_const.mul (WeightedDefect.continuous_raw _ _))
  have hvalue (a : M.Carrier n) :
      modelWeightedDefect hM q (scales.positive i) (embed n a) = raw (vals a) := by
    unfold raw
    rw [WeightedDefect.normalize_raw _ _ _ (by exact_mod_cast modularBound_pos parameters n)]
    unfold modelWeightedDefect
    rw [modelModular_ball,
      ← (A).ballToCompleted_ballSmul q n N (scales.forwardBound i) a, modelModular_ball,
      ← (A).ballToCompleted_ballSmul q⁻¹ n N (scales.backwardBound i) a, modelModular_ball]
    rfl
  letI : CompleteSpace ((A).model.Carrier n) := hcomplete n
  let e := (A).ballIsometryEquivCompletedClosedBall n
  rw [uniformContinuousOn_iff_restrict]
  have heq : (fun z : Metric.closedBall (0 : E) ((n : ℕ) : ℝ) =>
      modelWeightedDefect hM q (scales.positive i) z.val) = raw ∘ vals ∘ e.symm := by
    funext z
    have hz : embed n (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    exact hz ▸ hvalue (e.symm z)
  change UniformContinuous (fun z : Metric.closedBall (0 : E) ((n : ℕ) : ℝ) =>
    modelWeightedDefect hM q (scales.positive i) z.val)
  rw [heq]
  exact hraw.comp (hvals.comp e.symm.isometry.uniformContinuous)

end
end Axioms2
