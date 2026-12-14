import Axioms2.OrderContinuityModel

/-! Decode the upper power bounds supplied by the window-pinning clauses. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory

noncomputable section

universe v

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

variable (hCore : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)

local notation "A" => modelReduct hCore
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hCore)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hCore)

omit hcomplete in
theorem model_windowPinningTheory
    (hM : Theory.Models (theory parameters interval) M.toPrestructure) :
    Theory.Models (windowPinningTheory parameters interval) M.toPrestructure := by
  simp only [theory, models_sigmaNakanoScheduledCore_iff,
    models_sigmaNakanoScheduledLogConvexityCore_iff, models_sigmaNakanoScheduledWindowPinningCore_iff]
    at hM
  tauto

/-- The tests at a power of two and its reciprocal fit in a common target ball. -/
theorem exists_reciprocalWindowTests (j : ℕ) :
    ∃ (N : BallRadius) (tests : WindowTestFamily N 1),
      ((tests.scale 0).value : ℝ) = (2 : ℝ) ^ j ∧
      ((tests.scale 1).value : ℝ) = ((2 : ℝ) ^ j)⁻¹ := by
  let scales : Fin 2 → PositiveDyadic := ![⟨⟨2 ^ j, by positivity⟩, 0⟩, ⟨1, j⟩]
  let bound (i : Fin 2) := max (scales i).value.nnabs (scales i).value⁻¹.nnabs
  obtain ⟨n, hn⟩ := exists_nat_gt (max (bound 0) (bound 1))
  let N : BallRadius := ⟨n + 1, Nat.succ_pos n⟩
  have hbound : ∀ i, bound i ≤ ((N : ℕ) : ℚ≥0) := by
    rw [Fin.forall_fin_two]
    have hN : (n : ℚ≥0) ≤ ((N : ℕ) : ℚ≥0) := by exact_mod_cast Nat.le_succ n
    exact ⟨(le_max_left _ _).trans (hn.le.trans hN), (le_max_right _ _).trans (hn.le.trans hN)⟩
  let tests : WindowTestFamily N 1 :=
    { scale := scales
      forwardBound := fun i => by simpa using (le_max_left _ _).trans (hbound i)
      inverseBound := fun i => by simpa using (le_max_right _ _).trans (hbound i) }
  refine ⟨N, tests, ?_, ?_⟩
  · change ((PositiveDyadic.value ⟨⟨2 ^ j, _⟩, 0⟩ : ℚ) : ℝ) = _
    simp [PositiveDyadic.value]
  · change ((PositiveDyadic.value ⟨1, j⟩ : ℚ) : ℝ) = _
    simp [PositiveDyadic.value, one_div]

/-- At any positive tolerance the pinning clause gives a vector near norm one
whose tested modulars satisfy the upper power bounds up to that tolerance. -/
theorem model_exists_windowPinning_point_of_satisfied (window : PinningInterval interval)
    {N : BallRadius} {extraCount : ℕ} (tests : WindowTestFamily N extraCount)
    (hwindow : (pinningCondition parameters window tests).SatisfiedBy M.toPrestructure)
    {η : ℝ} (hη : 0 < η) :
    ∃ x : E, |‖x‖ - 1| < η ∧ ∀ i,
      modelModular hCore (((tests.scale i).value : ℝ) • x) <
        pinningUpper window (tests.scale i) * modelModular hCore x + η := by
  obtain ⟨ξ, hξ⟩ :=
    (pinningCondition_satisfiedBy_iff parameters window tests M.toPrestructure).mp hwindow η hη
  let x := embed 1 (ξ 0)
  let w := rawPinningWindowValue parameters window tests M.toPrestructure ξ
  have hscale (i : Fin (extraCount + 1)) :
      rawPinningScaleDefectValue parameters window tests i M.toPrestructure ξ ≤ w :=
    Finset.le_sup' (f := fun j =>
      rawPinningScaleDefectValue parameters window tests j M.toPrestructure ξ) (Finset.mem_univ i)
  have hw : 0 ≤ w := (add_nonneg (le_max_right _ _) (le_max_right _ _)).trans (hscale 0)
  let d := rawNormValue parameters M.toPrestructure 2
    ((fragmentationPositivityGuardTerm parameters 1).realize M.toPrestructure ξ)
  have hd : 0 ≤ d := by dsimp [d]; rw [modelRawNorm_eq hCore]; exact norm_nonneg _
  change d + |rawNormValue parameters M.toPrestructure 1 (ξ 0) - 1| + w < η at hξ
  rw [modelRawNorm_eq hCore] at hξ
  change d + |‖x‖ - 1| + w < η at hξ
  refine ⟨x, by linarith, fun i => ?_⟩
  have hi := (hscale i).trans_lt (show w < η by linarith [abs_nonneg (‖x‖ - 1)])
  unfold rawPinningScaleDefectValue at hi
  let c := (tests.scale i).value
  change max (pinningLower window (tests.scale i) *
      rawModularValue parameters M.toPrestructure 1 (ξ 0) -
        rawModularValue parameters M.toPrestructure N ((A).ballSmul c 1 N (tests.forwardBound i) (ξ 0))) 0 +
    max (rawModularValue parameters M.toPrestructure N ((A).ballSmul c 1 N (tests.forwardBound i) (ξ 0)) -
      pinningUpper window (tests.scale i) * rawModularValue parameters M.toPrestructure 1 (ξ 0)) 0 < η at hi
  simp only [← modelModular_ball hCore, ClosedBallModel.ballToCompleted_ballSmul] at hi
  change max (pinningLower window (tests.scale i) * modelModular hCore x -
    modelModular hCore ((c : ℝ) • x)) 0 +
      max (modelModular hCore ((c : ℝ) • x) -
        pinningUpper window (tests.scale i) * modelModular hCore x) 0 < η at hi
  linarith only [hi,
    le_max_right (pinningLower window (tests.scale i) * modelModular hCore x -
      modelModular hCore ((c : ℝ) • x)) 0,
    le_max_left (modelModular hCore ((c : ℝ) • x) -
      pinningUpper window (tests.scale i) * modelModular hCore x) 0]

/-- The seven-family theory supplies the window witness on every interval window. -/
theorem model_exists_windowPinning_point
    (hM : Theory.Models (theory parameters interval) M.toPrestructure)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) {η : ℝ} (hη : 0 < η) :
    ∃ x : ClosedBallModel.CompletedSeparatedDirectedPoint
        (modelReduct (models_reconstructionTheory_of_models hM)),
      |‖x‖ - 1| < η ∧ ∀ i,
        modelModular (models_reconstructionTheory_of_models hM) (((tests.scale i).value : ℝ) • x) <
          pinningUpper window (tests.scale i) * modelModular (models_reconstructionTheory_of_models hM) x + η :=
  model_exists_windowPinning_point_of_satisfied (models_reconstructionTheory_of_models hM)
    window tests (model_windowPinningTheory hM _ ⟨.atWindow window N extraCount tests, rfl⟩) hη

end
end Axioms2
