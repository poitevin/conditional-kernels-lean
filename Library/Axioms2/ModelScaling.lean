import Axioms2.Theory
import Nakano.ContinuousLogic.BanachLatticeCompletion

/-! Reconstruction of the coherent modular and real power bounds from the
closed-ball axioms and the dyadic scaling-window scheme. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open BanachLatticeTheory Filter
open scoped Topology NNReal

noncomputable section

def positiveDyadicCeiling (t : ℝ) (n : ℕ) : PositiveDyadic where
  numerator := ⟨⌊t * (2 : ℝ) ^ n⌋₊ + 1, Nat.succ_pos _⟩
  exponent := n

theorem tendsto_positiveDyadicCeiling {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ((positiveDyadicCeiling t n).value : ℝ)) atTop (𝓝 t) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))
  have hfloor := (tendsto_nat_floor_mul_div_atTop ht).comp hpow
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hpow
  simpa [Function.comp_def, positiveDyadicCeiling, PositiveDyadic.value, add_div] using hfloor.add hinv

namespace ScalingModel

universe u

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, u} (nakanoSignature parameters)}

/-- The reduct needs only the closed-ball Banach-lattice theory. -/
def reduct (hBL : Theory.Models (sigmaBL parameters) M.toPrestructure) :
    ClosedBallModel.{u} where
  model :=
    { toPrestructure := banachLatticeReduct parameters M.toPrestructure
      eq_of_nndist_eq_zero := M.eq_of_nndist_eq_zero }
  models := (models_sigmaBL_iff parameters M.toPrestructure).mp hBL

variable (hBL : Theory.Models (sigmaBL parameters) M.toPrestructure)
  (hsc : Theory.Models (scalingWindowTheory parameters interval) M.toPrestructure)
  [hcomplete : ∀ n, CompleteSpace (M.Carrier n)]

local notation "A" => reduct hBL
local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (reduct hBL)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (reduct hBL)

private theorem exists_ball_representative (n : BallRadius) (x : E) (hx : ‖x‖ ≤ (n : ℕ)) :
    ∃ y : M.Carrier n, embed n y = x := by
  have hmem : x ∈ Metric.closedBall (0 : E) ((n : ℕ) : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  letI : CompleteSpace ((A).model.Carrier n) := hcomplete n
  rw [← (A).range_ballToCompletedSeparatedDirectedPoint_eq_closedBall n] at hmem
  exact hmem

theorem exists_common_ball (x y : E) :
    ∃ n : BallRadius, ∃ a b : M.Carrier n, embed n a = x ∧ embed n b = y := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  let n : BallRadius := ⟨k + 1, Nat.succ_pos _⟩
  have hn : max ‖x‖ ‖y‖ ≤ ((n : ℕ) : ℝ) := hk.le.trans (by
    change (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ k)
  obtain ⟨a, ha⟩ := exists_ball_representative hBL n x ((le_max_left _ _).trans hn)
  obtain ⟨b, hb⟩ := exists_ball_representative hBL n y ((le_max_right _ _).trans hn)
  exact ⟨n, a, b, ha, hb⟩

omit hcomplete in
include hsc in
private theorem rawModular_inclusion {n m : BallRadius} (hnm : n ≤ m) (a : M.Carrier n) :
    rawModularValue parameters M.toPrestructure m ((A).inclusion hnm a) =
      rawModularValue parameters M.toPrestructure n a := by
  have hscale : PositiveDyadic.one.value.nnabs * ((n : ℕ) : ℚ≥0) ≤ ((m : ℕ) : ℚ≥0) := by
    have hone : (1 : ℚ).nnabs = 1 := by
      apply Subtype.ext
      norm_num [Rat.coe_nnabs]
    rw [PositiveDyadic.value_one, hone, one_mul]
    exact_mod_cast hnm
  have h := rawModular_smulOne_eq_of_models_scalingWindowTheory parameters interval
    M.toPrestructure hsc hnm a
  change rawModularValue parameters M.toPrestructure m
    ((A).ballSmul PositiveDyadic.one.value n m hscale a) = _ at h
  have heq : (A).ballSmul PositiveDyadic.one.value n m hscale a = (A).inclusion hnm a := by
    apply (A).model.eq_of_nndist_eq_zero
    rw [← ((A).ballToCompletedSeparatedDirectedPoint_isometry m).nndist_eq]
    simp [PositiveDyadic.value_one]
  rwa [heq] at h

/-- The raw modular on the reconstructed Banach lattice, defined on any named
ball containing the vector. -/
def modular (x : E) : ℝ :=
  let n := (exists_common_ball hBL x x).choose
  let a := (exists_common_ball hBL x x).choose_spec.choose
  rawModularValue parameters M.toPrestructure n a

include hsc in
theorem modular_ball (n : BallRadius) (a : M.Carrier n) :
    modular hBL (embed n a) = rawModularValue parameters M.toPrestructure n a := by
  let h := exists_common_ball hBL (embed n a) (embed n a)
  let m := h.choose
  let b := h.choose_spec.choose
  have hb : embed m b = embed n a := h.choose_spec.choose_spec.choose_spec.1
  let k := n ⊔ m
  have hn : n ≤ k := le_sup_left
  have hm : m ≤ k := le_sup_right
  have heq : (A).inclusion hm b = (A).inclusion hn a := by
    apply (A).model.eq_of_nndist_eq_zero
    rw [← ((A).ballToCompletedSeparatedDirectedPoint_isometry k).nndist_eq,
      (A).ballToCompleted_inclusion, (A).ballToCompleted_inclusion, hb, nndist_self]
  change rawModularValue parameters M.toPrestructure m b = _
  rw [← rawModular_inclusion hBL hsc hm b, ← rawModular_inclusion hBL hsc hn a, heq]

omit hcomplete in
private theorem continuous_rawModularValue (n : BallRadius) :
    Continuous (rawModularValue parameters M.toPrestructure n) := by
  have hpred := ((M.toPrestructure.predicate_controls (.modular n)).uniformContinuous).continuous
  have htuple : Continuous (fun a : M.Carrier n => fun _ : Fin 1 => a) :=
    continuous_pi fun _ => continuous_id
  exact continuous_const.mul (continuous_subtype_val.comp (hpred.comp htuple))

include hsc in
/-- The coherent modular is continuous in the ambient norm, since every
point has a neighborhood in a named ball. -/
theorem continuous_modular : Continuous (modular hBL) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  let n : BallRadius := ⟨k + 1, Nat.succ_pos _⟩
  have hx : ‖x‖ < ((n : ℕ) : ℝ) := hk.trans_le (by
    change (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.le_succ k)
  letI : CompleteSpace ((A).model.Carrier n) := hcomplete n
  let e := (A).ballIsometryEquivCompletedClosedBall n
  have hc : ContinuousOn (modular hBL) (Metric.closedBall (0 : E) ((n : ℕ) : ℝ)) := by
    rw [continuousOn_iff_continuous_restrict]
    have he : (fun z : Metric.closedBall (0 : E) ((n : ℕ) : ℝ) => modular hBL z.val) =
        rawModularValue parameters M.toPrestructure n ∘ e.symm := by
      funext z
      have hz : embed n (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
      rw [← hz, modular_ball hBL hsc]
      rfl
    change Continuous (fun z : Metric.closedBall (0 : E) ((n : ℕ) : ℝ) => modular hBL z.val)
    rw [he]
    exact (continuous_rawModularValue n).comp e.symm.isometry.continuous
  apply hc.continuousAt
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by
    simpa only [Metric.mem_ball, dist_zero_right] using hx)) Metric.ball_subset_closedBall

omit hcomplete in
theorem rawNorm_eq (n : BallRadius) (a : M.Carrier n) :
    rawNormValue parameters M.toPrestructure n a = ‖embed n a‖ := by
  change ((n : ℕ) : ℝ) * ((A).normalizedNorm n a : ℝ) = _
  rw [(A).normalizedNorm_eq_completed_norm_div, mul_comm, div_mul_cancel₀]
  exact_mod_cast n.ne_zero

include hsc in
private theorem modular_scale_dyadic (q : PositiveDyadic) (x : E) :
    min ((q.value : ℝ) ^ interval.lower) ((q.value : ℝ) ^ interval.upper) *
        modular hBL x ≤ modular hBL ((q.value : ℝ) • x) ∧
      modular hBL ((q.value : ℝ) • x) ≤
        max ((q.value : ℝ) ^ interval.lower) ((q.value : ℝ) ^ interval.upper) *
          modular hBL x := by
  obtain ⟨n, a, _, ha, _⟩ := exists_common_ball hBL x x
  let m := ClosedBallModel.scalarRadius q.value n
  have hb := ClosedBallModel.scalarRadius_bound q.value n
  have hc := (ScalingWindowAxiom.condition_satisfiedBy_iff parameters interval q n m hb M.toPrestructure).mp
    (hsc _ ⟨.atScale q n m hb, rfl⟩) (fun _ => a)
  have he : embed m ((A).ballSmul q.value n m hb a) = (q.value : ℝ) • x := by
    rw [(A).ballToCompleted_ballSmul, ha]
  change _ ≤ rawModularValue parameters M.toPrestructure m ((A).ballSmul q.value n m hb a) ∧
    rawModularValue parameters M.toPrestructure m ((A).ballSmul q.value n m hb a) ≤ _ at hc
  simpa only [← modular_ball hBL hsc, ha, he] using hc

include hsc in
/-- The dyadic scaling window extends to every positive real scale. -/
theorem modular_scale (t : ℝ) (ht : 0 < t) (x : E) :
    min (t ^ interval.lower) (t ^ interval.upper) * modular hBL x ≤ modular hBL (t • x) ∧
      modular hBL (t • x) ≤ max (t ^ interval.lower) (t ^ interval.upper) * modular hBL x := by
  have hb := tendsto_positiveDyadicCeiling ht.le
  have hcont₁ := Real.continuous_rpow_const (by linarith [interval.one_le_lower] : 0 ≤ interval.lower)
  have hcont₂ := Real.continuous_rpow_const
    (by linarith [interval.one_le_lower, interval.lower_le_upper] : 0 ≤ interval.upper)
  have hleft := ((hcont₁.min hcont₂).mul (continuous_const (y := modular hBL x))).continuousAt.tendsto.comp hb
  have hright := ((hcont₁.max hcont₂).mul (continuous_const (y := modular hBL x))).continuousAt.tendsto.comp hb
  have hmid := ((continuous_modular hBL hsc).comp
    (continuous_id.smul (continuous_const (y := x)))).continuousAt.tendsto.comp hb
  exact ⟨le_of_tendsto_of_tendsto' hleft hmid
    (fun n => (modular_scale_dyadic hBL hsc (positiveDyadicCeiling t n) x).1),
    le_of_tendsto_of_tendsto' hmid hright
    (fun n => (modular_scale_dyadic hBL hsc (positiveDyadicCeiling t n) x).2)⟩

end ScalingModel
end
end Axioms2
