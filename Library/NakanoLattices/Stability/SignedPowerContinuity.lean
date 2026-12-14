import NakanoFoundations.SignedPower
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The uniform scalar estimate on the compact domain in §5.3. -/

namespace NakanoLattices

open Set

noncomputable section

variable {n : ℕ}

/-- The difference of the two power integrands, extended to real coordinates
by clamping the two exponent inputs at one. -/
def signedPowerDelta (U : (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) × ℝ × ℝ × ℝ) : ℝ :=
  let (z, a, b, t) := v
  abs (|t * U z| ^ max 1 a -
    |t * U (fun i => signedExponentPower (max 1 a / max 1 b) (z i))| ^ max 1 b)

theorem continuous_signedPowerDelta {U : (Fin n → ℝ) → ℝ} (hU : Continuous U) :
    Continuous (signedPowerDelta U) := by
  let V := (Fin n → ℝ) × ℝ × ℝ × ℝ
  let a : V → ℝ := fun v => max 1 v.2.1
  let b : V → ℝ := fun v => max 1 v.2.2.1
  have ha : Continuous a := continuous_const.max continuous_snd.fst
  have hb : Continuous b := continuous_const.max continuous_snd.snd.fst
  have ha₀ (v : V) : 0 < a v := zero_lt_one.trans_le (le_max_left _ _)
  have hb₀ (v : V) : 0 < b v := zero_lt_one.trans_le (le_max_left _ _)
  have ht : Continuous (fun v : V => v.2.2.2) := continuous_snd.snd.snd
  have hratio : Continuous (fun v => a v / b v) := ha.div hb (fun v => (hb₀ v).ne')
  have hchange : Continuous (fun (v : V) i => signedExponentPower (a v / b v) (v.1 i)) := by
    apply continuous_pi
    intro i
    apply continuousOn_univ.mp
    exact continuousOn_signedExponentPower.comp
      (hratio.prodMk ((continuous_apply i).comp continuous_fst)).continuousOn
      (fun v _ => div_pos (ha₀ v) (hb₀ v))
  exact (((ht.mul (hU.comp continuous_fst)).abs.rpow ha (fun v => Or.inr (ha₀ v))).sub
    ((ht.mul (hU.comp hchange)).abs.rpow hb (fun v => Or.inr (hb₀ v)))).abs

theorem signedPowerDelta_diagonal (U : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (a t : ℝ) :
    signedPowerDelta U (z, a, a, t) = 0 := by
  simp [signedPowerDelta, div_self (zero_lt_one.trans_le (le_max_left (1 : ℝ) a)).ne',
    signedExponentPower_one]

/-- One tolerance works for all ratios in the unit cube and all scales in `[0,L]`. -/
theorem exists_uniform_signedPowerDelta {U : (Fin n → ℝ) → ℝ} (hU : Continuous U)
    (s L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (z : Fin n → ℝ) (a b t : ℝ),
      (∀ i, |z i| ≤ 1) → a ∈ Icc 1 s → b ∈ Icc 1 s → t ∈ Icc 0 L → |a-b| ≤ η →
        signedPowerDelta U (z, a, b, t) < ε := by
  let D : Set ((Fin n → ℝ) × ℝ × ℝ × ℝ) :=
    (pi univ fun _ => Icc (-1 : ℝ) 1) ×ˢ Icc 1 s ×ˢ Icc 1 s ×ˢ Icc 0 L
  have hD : IsCompact D := (isCompact_univ_pi fun _ => isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous (continuous_signedPowerDelta hU).continuousOn) ε hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro z a b t hz ha hb ht hab
  have hzD : z ∈ pi univ (fun _ : Fin n => Icc (-1 : ℝ) 1) :=
    mem_pi.mpr fun i _ => abs_le.mp (hz i)
  have hdist : dist (z, a, b, t) (z, a, a, t) < δ := by
    have hd : |b - a| < δ := (by rwa [abs_sub_comm b a] : |b - a| ≤ δ / 2).trans_lt (half_lt_self hδ)
    simpa only [Prod.dist_eq, Real.dist_eq, dist_self, sub_self, abs_zero, max_lt_iff] using
      And.intro hδ (And.intro hδ (And.intro hd hδ))
  have h := hclose (z, a, b, t) ⟨hzD, ha, hb, ht⟩ (z, a, a, t) ⟨hzD, ha, ha, ht⟩ hdist
  have hnonneg : 0 ≤ signedPowerDelta U (z, a, b, t) := abs_nonneg _
  simpa only [Real.dist_eq, signedPowerDelta_diagonal, sub_zero, abs_of_nonneg hnonneg] using h

end
end NakanoLattices
