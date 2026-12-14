import NakanoLattices.MeasureAlgebras.BooleanHahn
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The finite measure metric and continuity on the original Boolean algebra. -/

namespace NakanoLattices

open Filter
open scoped ENNReal Topology symmDiff

noncomputable section

set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]
  (m : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hfin : m.mass ⊤ ≠ ∞)

include hfin in
private theorem booleanMass_toReal_sup_le (a b : C) :
    (m.mass (a ⊔ b)).toReal ≤ (m.mass a).toReal + (m.mass b).toReal := by
  conv_lhs => rw [← sup_sdiff_self_right a b]
  rw [booleanMass_toReal_sup m hfin disjoint_sdiff_self_right]
  exact add_le_add_right (booleanMass_toReal_mono m hfin sdiff_le) _

/-- The distance between original events is the mass of their symmetric difference. -/
@[implicit_reducible] def intrinsicMeasureMetric : MetricSpace C where
  dist a b := (m.mass (a ∆ b)).toReal
  dist_self a := by rw [symmDiff_self, (m.mass_eq_zero_iff ⊥).mpr rfl, ENNReal.toReal_zero]
  dist_comm a b := by rw [symmDiff_comm]
  dist_triangle a b c :=
    (booleanMass_toReal_mono m hfin (symmDiff_triangle (a := a) (b := b) (c := c))).trans
      (booleanMass_toReal_sup_le m hfin _ _)
  eq_of_dist_eq_zero h := symmDiff_eq_bot.mp ((booleanMass_toReal_eq_zero_iff m hfin _).mp h)

theorem intrinsicMeasureMetric_dist (a b : C) :
    letI := intrinsicMeasureMetric m hfin
    dist a b = (m.mass (a ∆ b)).toReal := rfl

theorem intrinsicMeasureMetric_lipschitz_mass :
    letI := intrinsicMeasureMetric m hfin
    LipschitzWith 1 (fun a => (m.mass a).toReal) := by
  letI := intrinsicMeasureMetric m hfin
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change |(m.mass a).toReal - (m.mass b).toReal| ≤ 1 * (m.mass (a ∆ b)).toReal
  rw [one_mul, abs_le]
  constructor
  · have h :=
      (booleanMass_toReal_mono m hfin (le_symmDiff_sup_left a b)).trans
        (booleanMass_toReal_sup_le m hfin (a ∆ b) a)
    linarith
  · have h :=
      (booleanMass_toReal_mono m hfin (le_symmDiff_sup_left b a)).trans
        (booleanMass_toReal_sup_le m hfin (b ∆ a) b)
    rw [symmDiff_comm b a] at h
    linarith

theorem intrinsicMeasureMetric_continuous_mass :
    letI := intrinsicMeasureMetric m hfin
    Continuous m.mass := by
  letI := intrinsicMeasureMetric m hfin
  have h := ENNReal.continuous_ofReal.comp (intrinsicMeasureMetric_lipschitz_mass m hfin).continuous
  exact h.congr fun a => ENNReal.ofReal_toReal (booleanMass_ne_top m hfin a)

theorem intrinsicMeasureMetric_isometry_compl :
    letI := intrinsicMeasureMetric m hfin
    Isometry (fun a : C => aᶜ) := by
  letI := intrinsicMeasureMetric m hfin
  apply Isometry.of_dist_eq
  intro a b
  rw [intrinsicMeasureMetric_dist m hfin, intrinsicMeasureMetric_dist m hfin, compl_symmDiff_compl]

theorem intrinsicMeasureMetric_dist_inf_le (a b a' b' : C) :
    letI := intrinsicMeasureMetric m hfin
    dist (a ⊓ b) (a' ⊓ b') ≤ dist a a' + dist b b' := by
  letI := intrinsicMeasureMetric m hfin
  have hright (x y z : C) : dist (x ⊓ z) (y ⊓ z) ≤ dist x y := by
    rw [intrinsicMeasureMetric_dist m hfin, intrinsicMeasureMetric_dist m hfin, ← inf_symmDiff_distrib_right]
    exact booleanMass_toReal_mono m hfin inf_le_left
  have hleft : dist (a' ⊓ b) (a' ⊓ b') ≤ dist b b' := by
    simpa only [inf_comm a'] using hright b b' a'
  exact (dist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b')).trans (add_le_add (hright a a' b) hleft)

/-- Boolean lattice operations are continuous for the intrinsic measure metric. -/
@[reducible] def intrinsicMeasureMetric_topologicalLattice :
    letI := intrinsicMeasureMetric m hfin
    TopologicalLattice C := by
  letI := intrinsicMeasureMetric m hfin
  have hi : Continuous (fun p : C × C => p.1 ⊓ p.2) := by
    have h : LipschitzWith 2 (fun p : C × C => p.1 ⊓ p.2) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [Prod.dist_eq]
      exact (intrinsicMeasureMetric_dist_inf_le m hfin _ _ _ _).trans (by
        push_cast
        linarith [le_max_left (dist a.1 b.1) (dist a.2 b.2), le_max_right (dist a.1 b.1) (dist a.2 b.2)])
    exact h.continuous
  have hc := (intrinsicMeasureMetric_isometry_compl m hfin).continuous
  exact {
    continuous_inf := hi
    continuous_sup := by
      have h := hc.comp (hi.comp ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)))
      refine h.congr fun p => ?_
      change (p.1ᶜ ⊓ p.2ᶜ)ᶜ = p.1 ⊔ p.2
      rw [compl_inf, compl_compl, compl_compl] }

theorem intrinsicMeasureMetric_tendsto_iSup (a : ℕ → C) (ha : Monotone a) :
    letI := intrinsicMeasureMetric m hfin
    Tendsto a atTop (𝓝 (⨆ n, a n)) := by
  letI := intrinsicMeasureMetric m hfin
  let b := ⨆ n, a n
  have h (n : ℕ) : dist (a n) b = (m.mass b).toReal - (m.mass (a n)).toReal := by
    rw [intrinsicMeasureMetric_dist m hfin, symmDiff_of_le (le_iSup a n)]
    have hs := booleanMass_toReal_sup m hfin (disjoint_sdiff_self_right : Disjoint (a n) (b \ a n))
    rw [sup_sdiff_self_right, sup_eq_right.mpr (le_iSup a n)] at hs
    linarith
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hconst : Tendsto (fun _ : ℕ => (m.mass b).toReal) atTop (𝓝 ((m.mass b).toReal)) :=
    tendsto_const_nhds
  have hlim := hconst.sub (tendsto_booleanMass_toReal_iSup m hfin a ha)
  have hzero : Tendsto (fun n => (m.mass b).toReal - (m.mass (a n)).toReal) atTop (𝓝 0) := by
    simpa only [b, sub_self] using hlim
  exact hzero.congr (fun n => (h n).symm)

end
end NakanoLattices
