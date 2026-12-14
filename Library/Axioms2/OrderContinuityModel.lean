import Axioms2.OrderContinuity
import Axioms2.OrderContinuityCriterion
import Axioms2.PrincipalBand
import Axioms2.ModelScaling
import Mathlib.Analysis.Convex.Function

/-! Recover the order-continuity hypotheses from the compiled Nakano model. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory Filter
open scoped Topology NNReal

noncomputable section

universe u

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, u} (nakanoSignature parameters)}

theorem model_models_sigmaBL
    (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure) :
    Theory.Models (sigmaBL parameters) M.toPrestructure := by
  have hOL := (models_reconstructionTheory_iff.mp hM).1
  intro condition hcondition
  apply hOL
  unfold sigmaNakanoScheduledOrliczCore sigmaNakanoScheduledAdditivityCore
    sigmaNakanoScheduledMonotonicityCore sigmaNakanoNonanalyticCore
  simp [hcondition]

/-- The closed-ball reduct of a model of the scheduled Nakano theory. -/
def modelReduct (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure) :
    ClosedBallModel.{u} :=
  ScalingModel.reduct (model_models_sigmaBL hM)

private theorem orderedClauses
    (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure) :
    Theory.Models (modularZeroTheory parameters) M.toPrestructure ∧
    Theory.Models (faithfulnessTheory parameters interval) M.toPrestructure ∧
    Theory.Models (scalingWindowTheory parameters interval) M.toPrestructure ∧
    Theory.Models (monotonicityTheory parameters (standardMonotonicityGuardSchedule parameters))
      M.toPrestructure ∧
    Theory.Models (disjointAdditivityTheory parameters (standardDisjointAdditivityGuardSchedule parameters))
      M.toPrestructure := by
  have hOL := (models_reconstructionTheory_iff.mp hM).1
  simp only [models_sigmaNakanoScheduledOrliczCore_iff,
    models_sigmaNakanoScheduledMonotonicityCore_iff,
    models_sigmaNakanoNonanalyticCore_iff] at hOL
  tauto

theorem model_models_scalingWindow
    (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure) :
    Theory.Models (scalingWindowTheory parameters interval) M.toPrestructure :=
  (orderedClauses hM).2.2.1

variable (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => modelReduct hM
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hM)

theorem model_exists_common_ball (x y : E) :
    ∃ n : BallRadius, ∃ a b : M.Carrier n, embed n a = x ∧ embed n b = y :=
  ScalingModel.exists_common_ball (model_models_sigmaBL hM) x y

/-- The raw modular on the reconstructed Banach lattice. -/
def modelModular (x : E) : ℝ :=
  ScalingModel.modular (model_models_sigmaBL hM) x

theorem modelModular_ball (n : BallRadius) (a : M.Carrier n) :
    modelModular hM (embed n a) = rawModularValue parameters M.toPrestructure n a :=
  ScalingModel.modular_ball (model_models_sigmaBL hM) (model_models_scalingWindow hM) n a

theorem continuous_modelModular : Continuous (modelModular hM) :=
  ScalingModel.continuous_modular (model_models_sigmaBL hM) (model_models_scalingWindow hM)

omit hcomplete in
theorem modelRawNorm_eq (n : BallRadius) (a : M.Carrier n) :
    rawNormValue parameters M.toPrestructure n a = ‖embed n a‖ :=
  ScalingModel.rawNorm_eq (model_models_sigmaBL hM) n a

/-- The reconstructed modular vanishes at zero by OL1. -/
theorem modelModular_zero : modelModular hM 0 = 0 := by
  let n : BallRadius := 1
  rw [← (A).ballToCompleted_ballZero n, modelModular_ball]
  have h := (ModularZeroAxiom.condition_satisfiedBy_iff parameters n M.toPrestructure).mp
    ((orderedClauses hM).1 _ ⟨.atRadius n, rfl⟩)
  convert h using 2
  unfold ClosedBallModel.ballZero BanachLatticeTerm.zero
  simp only [Term.realize, modelReduct]
  congr 1
  funext i
  exact Fin.elim0 i

/-- The reconstructed modular is nonnegative. -/
theorem modelModular_nonneg (x : E) : 0 ≤ modelModular hM x := by
  obtain ⟨n, a, _, rfl, _⟩ := model_exists_common_ball hM x x
  rw [modelModular_ball]
  exact mul_nonneg (by positivity) (M.predicateInterpretation (.modular n) (fun _ => a)).2.1

/-- The rational OL1 scheme gives the lower bound at every closed real threshold. -/
theorem modelModular_threshold (ε : ℝ) (hε : 0 < ε) (x : E) (hx : ε ≤ ‖x‖) :
    min (ε ^ interval.lower) (ε ^ interval.upper) ≤ modelModular hM x := by
  obtain ⟨n, a, _, ha, _⟩ := model_exists_common_ball hM x x
  let b (t : ℝ) := min (t ^ interval.lower) (t ^ interval.upper)
  change b ε ≤ modelModular hM x
  by_contra! hlt
  have hcont : Continuous b :=
    (Real.continuous_rpow_const (by linarith [interval.one_le_lower])).min
      (Real.continuous_rpow_const (by linarith [interval.one_le_lower, interval.lower_le_upper]))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt))
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn
    (show max 0 (ε - δ) < ε from max_lt hε (sub_lt_self ε hδ))
  let qpos : PositiveRational := ⟨q, by exact_mod_cast ((le_max_left 0 (ε - δ)).trans_lt hqlo)⟩
  have hqmem : (q : ℝ) ∈ Metric.ball ε δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (ε - δ)).trans_lt hqlo], by linarith⟩
  have hqbound : modelModular hM x < b q := hball hqmem
  have hcond := (FaithfulnessAxiom.condition_satisfiedBy_iff parameters interval qpos n
    M.toPrestructure).mp ((orderedClauses hM).2.1 _ ⟨.atThreshold qpos n, rfl⟩)
      (fun _ => a)
  rw [modelRawNorm_eq hM, ha, ← modelModular_ball hM, ha] at hcond
  exact (hcond.resolve_left (hqhi.trans_le hx).not_ge).not_gt hqbound

theorem modelModular_eq_zero_iff (x : E) : modelModular hM x = 0 ↔ x = 0 := by
  constructor
  · intro hm
    by_contra hx
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := modelModular_threshold hM ‖x‖ hnorm x le_rfl
    rw [hm] at h
    exact (not_lt_of_ge h) (lt_min (Real.rpow_pos_of_pos hnorm _) (Real.rpow_pos_of_pos hnorm _))
  · rintro rfl
    exact modelModular_zero hM

theorem le_of_rational_tolerances {a b : ℝ}
    (h : ∀ ρ : PositiveRational, a ≤ b + (ρ.value : ℝ)) : a ≤ b := by
  by_contra! hlt
  obtain ⟨q, hqpos, hq⟩ := exists_rat_btwn (sub_pos.mpr hlt)
  have hbound := h ⟨q, by exact_mod_cast hqpos⟩
  change a ≤ b + (q : ℝ) at hbound
  linarith

/-- Exact lattice monotonicity from the scheduled OL2 clauses. -/
theorem modelModular_mono_abs {x y : E} (hxy : |x| ≤ |y|) :
    modelModular hM x ≤ modelModular hM y := by
  obtain ⟨n, a, b, ha, hb⟩ := model_exists_common_ball hM x y
  have hguard : rawNormValue parameters M.toPrestructure ((n + n) + (n + n))
      ((monotonicityGuardTerm parameters n).realize M.toPrestructure ![a, b]) = 0 := by
    rw [modelRawNorm_eq hM, monotonicityGuardTerm, BanachLatticeTerm.realize_toNakano]
    letI : ∀ j, CompleteSpace ((A).model.Carrier j) := hcomplete
    let f := (A).reconstructionIsomorphism.toEmbedding
    let term : Term banachLatticeSignature (binaryContext n) ((n + n) + (n + n)) :=
      BanachLatticeTerm.sup
        (BanachLatticeTerm.sub (BanachLatticeTerm.abs (.variable (.ofIndex 0)))
          (BanachLatticeTerm.abs (.variable (.ofIndex 1)))) (.func (.zero _) nofun)
    change ‖(f _ (term.realize (A).model.toPrestructure ![a, b])).1‖ = 0
    rw [f.realize_term]
    have hval : (term.realize _ (f.mapAssignment ![a, b])).1 = (|x| - |y|) ⊔ 0 := by
      dsimp only [term]
      simp
      change (|embed n a| - |embed n b|) ⊔ 0 = (|x| - |y|) ⊔ 0
      rw [ha, hb]
    rw [hval, sup_eq_right.mpr (sub_nonpos.mpr hxy), norm_zero]
  apply le_of_rational_tolerances
  intro ρ
  have hcond := (MonotonicityAxiom.condition_satisfiedBy_iff parameters
    (standardMonotonicityGuardSchedule parameters) n ρ M.toPrestructure).mp
    ((orderedClauses hM).2.2.2.1 _ ⟨.atTolerance n ρ, rfl⟩) ![a, b]
  have h := hcond (by rw [hguard]; exact PositiveRational.realValue_pos _)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, ← modelModular_ball hM, ha, hb] using h

/-- Exact disjoint additivity from the scheduled OL4 clauses. -/
theorem modelModular_disjoint_add {x y : E} (hxy : |x| ⊓ |y| = 0) :
    modelModular hM (x + y) = modelModular hM x + modelModular hM y := by
  obtain ⟨n, a, b, ha, hb⟩ := model_exists_common_ball hM x y
  have hguard : rawNormValue parameters M.toPrestructure (n + n)
      ((disjointnessGuardTerm parameters n).realize M.toPrestructure ![a, b]) = 0 := by
    rw [modelRawNorm_eq hM, disjointnessGuardTerm, BanachLatticeTerm.realize_toNakano]
    letI : ∀ j, CompleteSpace ((A).model.Carrier j) := hcomplete
    let f := (A).reconstructionIsomorphism.toEmbedding
    let term : Term banachLatticeSignature (binaryContext n) (n + n) :=
      BanachLatticeTerm.inf (BanachLatticeTerm.abs (.variable (.ofIndex 0)))
        (BanachLatticeTerm.abs (.variable (.ofIndex 1)))
    change ‖(f _ (term.realize (A).model.toPrestructure ![a, b])).1‖ = 0
    rw [f.realize_term]
    have hval : (term.realize _ (f.mapAssignment ![a, b])).1 = |x| ⊓ |y| := by
      dsimp only [term]
      simp
      change |embed n a| ⊓ |embed n b| = |x| ⊓ |y|
      rw [ha, hb]
    rw [hval, hxy, norm_zero]
  have hsum : embed (n + n)
      ((disjointAdditivitySumTerm parameters (le_refl (n + n))).realize
        M.toPrestructure ![a, b]) = x + y := by
    rw [disjointAdditivitySumTerm, BanachLatticeTerm.realize_toNakano]
    change embed (n + n) ((A).inclusion (le_refl (n + n)) ((A).ballAdd n a b)) = _
    simp [ha, hb]
  have hbound : |modelModular hM (x + y) - modelModular hM x - modelModular hM y| ≤ 0 := by
    apply le_of_rational_tolerances
    intro ρ
    have hcond := (DisjointAdditivityAxiom.condition_satisfiedBy_iff parameters
      (standardDisjointAdditivityGuardSchedule parameters) n (n + n) le_rfl ρ M.toPrestructure).mp
      ((orderedClauses hM).2.2.2.2 _ ⟨.atTolerance n (n + n) le_rfl ρ, rfl⟩) ![a, b]
    have h := hcond (by rw [hguard]; exact PositiveRational.realValue_pos _)
    simpa only [zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← modelModular_ball hM, ha, hb, hsum] using h
  linarith [abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))]

/-- Order-bounded disjoint positive sequences in any complete model are norm null. -/
theorem model_disjointSequences_normNull : DisjointSequencesAreNormNull E := by
  intro x u hx hu hdisjoint
  exact tendsto_norm_zero_of_disjoint (modelModular hM) interval.lower interval.upper
    (modelModular_zero hM) (modelModular_nonneg hM) (modelModular_threshold hM)
    (fun _ _ hy hyz => modelModular_mono_abs hM (by
      simpa only [abs_of_nonneg hy, abs_of_nonneg (hy.trans hyz)] using hyz))
    (fun _ _ hy hz hyz => modelModular_disjoint_add hM (by
      simpa only [abs_of_nonneg hy, abs_of_nonneg hz] using hyz)) hx hu hdisjoint

/-- The norm of the Banach lattice reconstructed from any complete model is
order continuous, in the net sense of `lem:direct-order-continuity`. -/
theorem model_orderContinuous {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {x : ι → E} (hx : Antitone x) (hglb : IsGLB (Set.range x) 0) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_antitone_of_disjointSequences (model_disjointSequences_normNull hM) hx hglb

/-- The ambient lattice of a complete model is Dedekind complete. -/
@[implicit_reducible]
def modelConditionallyCompleteLattice : ConditionallyCompleteLattice E :=
  conditionallyCompleteLatticeOfDisjointSequences (model_disjointSequences_normNull hM)

/-- The principal-band projection on the Banach lattice of a complete model. -/
def modelPrincipalBandProjection (u : E) (hu : 0 ≤ u) : E →L[ℝ] E :=
  letI := modelConditionallyCompleteLattice hM
  principalBandProjection u hu

/-- The projection obtained from the compiled theory has range the double
disjoint complement of its generator. -/
theorem modelPrincipalBandProjection_range (u : E) (hu : 0 ≤ u) :
    Set.range (modelPrincipalBandProjection hM u hu) = GurarijBanachLattice.principalBand u := by
  letI := modelConditionallyCompleteLattice hM
  exact principalBandProjection_range hu

omit hcomplete in
include hM in
private theorem model_convexityTheory :
    Theory.Models (convexityTheory parameters) M.toPrestructure := by
  have hOL := (models_reconstructionTheory_iff.mp hM).1
  simp only [models_sigmaNakanoScheduledOrliczCore_iff,
    models_sigmaNakanoScheduledMonotonicityCore_iff, models_sigmaNakanoNonanalyticCore_iff] at hOL
  tauto

private theorem unitScale_fits_ball (n : BallRadius) {q : ℚ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    q.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((n : ℕ) : ℚ≥0) := by
  have habs : q.nnabs ≤ 1 := by
    change (q.nnabs : ℚ) ≤ 1
    rwa [Rat.coe_nnabs, abs_of_nonneg hq]
  exact mul_le_of_le_one_left (zero_le _) habs

private theorem modelModular_dyadic_convex (w : DyadicWeight) (x y : E) :
    modelModular hM ((1 - (w.value : ℝ)) • x + (w.value : ℝ) • y) ≤
      (1 - (w.value : ℝ)) * modelModular hM x + (w.value : ℝ) * modelModular hM y := by
  obtain ⟨n, a, b, ha, hb⟩ := model_exists_common_ball hM x y
  have hl := unitScale_fits_ball n (sub_nonneg.mpr w.value_le_one) (sub_le_self _ w.value_nonneg)
  have hr := unitScale_fits_ball n w.value_nonneg w.value_le_one
  have hc := (ConvexityAxiom.condition_satisfiedBy_iff parameters w n n hl hr M.toPrestructure).mp
    (model_convexityTheory hM _ ⟨.atWeight w n n hl hr, rfl⟩) ![a, b]
  let c := (A).ballAdd n ((A).ballSmul (1 - w.value) n n hl a) ((A).ballSmul w.value n n hr b)
  let t : Term (nakanoSignature parameters) (binaryContext n) (n + n) :=
    NakanoTerm.add (NakanoTerm.smul (1 - w.value) n n hl (.variable (.ofIndex 0)))
      (NakanoTerm.smul w.value n n hr (.variable (.ofIndex 1)))
  have heval : t.realize M.toPrestructure ![a, b] = c := by
    change M.functionInterpretation (.add n) _ = M.functionInterpretation (.add n) _
    apply congrArg (M.functionInterpretation (.add n))
    funext i
    fin_cases i <;> rfl
  have hc' : rawModularValue parameters M.toPrestructure (n + n) (t.realize M.toPrestructure ![a, b]) ≤
      (1 - (w.value : ℝ)) * rawModularValue parameters M.toPrestructure n a +
        (w.value : ℝ) * rawModularValue parameters M.toPrestructure n b := hc
  rw [heval] at hc'
  have hcval : embed (n + n) c = (1 - (w.value : ℝ)) • x + (w.value : ℝ) • y := by
    dsimp only [c]
    rw [(A).ballToCompleted_ballAdd, (A).ballToCompleted_ballSmul,
      (A).ballToCompleted_ballSmul, ha, hb]
    push_cast
    rfl
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, ← modelModular_ball hM,
    ha, hb, hcval] using hc'

def dyadicWeightFloor (t : ℝ) (ht : t ≤ 1) (n : ℕ) : DyadicWeight where
  numerator := ⌊t * (2 : ℝ) ^ n⌋₊
  exponent := n
  numerator_le := Nat.floor_le_of_le (by
    push_cast
    exact mul_le_of_le_one_left (by positivity) ht)

theorem tendsto_dyadic_weight {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun n => ((dyadicWeightFloor t ht' n).value : ℝ)) atTop (𝓝 t) := by
  have hl := (tendsto_nat_floor_mul_div_atTop ht).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ)))
  simpa [Function.comp_def, dyadicWeightFloor, DyadicWeight.value] using hl

/-- OL3 and continuity give ordinary real convexity of the ambient modular. -/
theorem modelModular_convex : ConvexOn ℝ Set.univ (modelModular hM) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb' : b ≤ 1 := by linarith
  let w (n : ℕ) := dyadicWeightFloor b hb' n
  have hwt := tendsto_dyadic_weight hb hb'
  have hleft : Continuous (fun t : ℝ => modelModular hM ((1 - t) • x + t • y)) :=
    (continuous_modelModular hM).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hright : Continuous (fun t : ℝ => (1 - t) * modelModular hM x + t * modelModular hM y) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hbound := le_of_tendsto_of_tendsto'
    (hleft.continuousAt.tendsto.comp hwt) (hright.continuousAt.tendsto.comp hwt)
    (fun n => modelModular_dyadic_convex hM (w n) x y)
  change modelModular hM ((1 - b) • x + b • y) ≤
    (1 - b) * modelModular hM x + b * modelModular hM y at hbound
  simpa only [show 1 - b = a by linarith, smul_eq_mul] using hbound

/-- The dyadic scaling window extends to every positive real scale. -/
theorem modelModular_scale (t : ℝ) (ht : 0 < t) (x : E) :
    min (t ^ interval.lower) (t ^ interval.upper) * modelModular hM x ≤ modelModular hM (t • x) ∧
      modelModular hM (t • x) ≤ max (t ^ interval.lower) (t ^ interval.upper) * modelModular hM x :=
  ScalingModel.modular_scale (model_models_sigmaBL hM) (model_models_scalingWindow hM) t ht x

end
end Axioms2
