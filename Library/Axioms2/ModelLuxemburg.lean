import Axioms2.OrderContinuityModel

/-! The real-scale Luxemburg gauge from the closed-ball, scaling, and OL5 clauses. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory

noncomputable section

universe v

namespace ScalingModel

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hBL : Theory.Models (sigmaBL parameters) M.toPrestructure)
  (hsc : Theory.Models (scalingWindowTheory parameters interval) M.toPrestructure)
  {schedule : LuxemburgGuardSchedule}
  (hOL5 : Theory.Models (luxemburgGaugeTheory parameters schedule) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => reduct hBL
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (reduct hBL)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (reduct hBL)

include hsc hOL5 in
/-- At scale one the two scheduled OL5 clauses give equality of the
closed norm unit ball and the closed modular unit ball. -/
theorem norm_le_one_iff_modular_le_one (x : E) : ‖x‖ ≤ 1 ↔ modular hBL x ≤ 1 := by
  obtain ⟨n, a, _, ha, _⟩ := exists_common_ball hBL x x
  let scale := PositiveDyadic.one
  have hscale : scale.value⁻¹.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((n : ℕ) : ℚ≥0) := by
    have h : (1 : ℚ).nnabs = 1 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    simp [scale, PositiveDyadic.value_one, h]
  have hscale_val : (scale.value : ℝ) = 1 := by simp [scale, PositiveDyadic.value_one]
  have hmod : rawModularValue parameters M.toPrestructure n
      ((luxemburgScaledTerm parameters scale hscale).realize M.toPrestructure (fun _ => a)) =
      modular hBL x := by
    change rawModularValue parameters M.toPrestructure n
      ((A).ballSmul scale.value⁻¹ n n hscale a) = _
    rw [← modular_ball hBL hsc, (A).ballToCompleted_ballSmul, ha]
    simp [scale, PositiveDyadic.value_one]
  have hnorm : rawNormValue parameters M.toPrestructure n a = ‖x‖ := by
    rw [rawNorm_eq hBL, ha]
  constructor
  · intro hx
    apply le_of_rational_tolerances
    intro ρ
    have h := (LuxemburgGaugeAxiom.forward_condition_satisfiedBy_iff
      parameters schedule scale n n hscale ρ M.toPrestructure).mp
      (hOL5 _ ⟨.atTolerance .forward scale n n hscale ρ, rfl⟩) (fun _ => a)
    rw [hnorm, hscale_val, hmod] at h
    exact h (hx.trans_lt (lt_add_of_pos_right _ (schedule .forward scale n n ρ).realValue_pos))
  · intro hx
    apply le_of_rational_tolerances
    intro ρ
    have h := (LuxemburgGaugeAxiom.reverse_condition_satisfiedBy_iff
      parameters schedule scale n n hscale ρ M.toPrestructure).mp
      (hOL5 _ ⟨.atTolerance .reverse scale n n hscale ρ, rfl⟩) (fun _ => a)
    rw [hnorm, hscale_val, hmod] at h
    exact h (hx.trans_lt (lt_add_of_pos_right _ (schedule .reverse scale n n ρ).realValue_pos))

include hsc hOL5 in
/-- The Luxemburg gauge at every positive real scale, using only the
Banach-lattice axioms, the dyadic scaling window, and OL5. -/
theorem norm_le_iff_modular_inv_smul_le_one (x : E) {t : ℝ} (ht : 0 < t) :
    ‖x‖ ≤ t ↔ modular hBL (t⁻¹ • x) ≤ 1 := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_le_one₀ ht]
    using norm_le_one_iff_modular_le_one hBL hsc hOL5 (t⁻¹ • x)

end ScalingModel

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

/-- The closed unit-ball equivalence in the five-family reconstruction. -/
theorem model_norm_le_one_iff_modular_le_one (x : E) : ‖x‖ ≤ 1 ↔ modelModular hM x ≤ 1 := by
  have hOL5 : Theory.Models
      (luxemburgGaugeTheory parameters (standardLuxemburgGuardSchedule parameters))
      M.toPrestructure := by
    have hOL := (models_reconstructionTheory_iff.mp hM).1
    exact ((models_sigmaNakanoScheduledOrliczCore_iff _ _ _ _ _ _).mp hOL).2.2
  exact ScalingModel.norm_le_one_iff_modular_le_one
    (model_models_sigmaBL hM) (model_models_scalingWindow hM) hOL5 x

end
end Axioms2
