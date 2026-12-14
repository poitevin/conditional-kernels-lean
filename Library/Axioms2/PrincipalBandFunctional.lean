import Axioms2.PrincipalBand
import GurarijBanachLattice.Foundations.OrderedBidual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A strictly positive continuous functional on a principal band. -/

namespace Axioms2

open Filter GurarijBanachLattice
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

private theorem monotone_of_positive {φ : StrongDual ℝ E}
    (hφ : IsPositiveContinuousLinearFunctional φ) : Monotone φ := by
  intro x y hxy
  have h := hφ (y - x) (sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at h

private theorem exists_positive_norming (x : E) (hx : 0 ≤ x) :
    ∃ φ : StrongDual ℝ E, IsPositiveContinuousLinearFunctional φ ∧ ‖φ‖ ≤ 1 ∧ φ x = ‖x‖ := by
  obtain ⟨f, hnorm, hval⟩ := exists_dual_vector'' ℝ x
  let g : OrderedStrongDual E := ⟨f⟩
  refine ⟨(|g|).toStrongDual, OrderedStrongDual.zero_le_iff.mp (abs_nonneg g), ?_, ?_⟩
  · rw [← OrderedStrongDual.norm_eq, norm_abs_eq_norm, OrderedStrongDual.norm_eq]
    exact hnorm
  · apply le_antisymm
    · exact (g.latticeAbs_apply_le_norm_mul_norm hx).trans (by
        change ‖f‖ * ‖x‖ ≤ ‖x‖
        exact mul_le_of_le_one_left (norm_nonneg _) hnorm)
    · have h := g.abs_apply_le_latticeAbs_apply_latticeAbs x
      change |f x| ≤ (|g|).toStrongDual |x| at h
      have hval' : f x = ‖x‖ := by simpa using hval
      simpa only [hval', abs_of_nonneg (norm_nonneg x), abs_of_nonneg hx] using h

-- The null part of [0,u] has a greatest element. This uses convergence in
-- the ambient norm, so the supremum still belongs to the zero set of φ.
private theorem exists_greatest_null_below (h : DisjointSequencesAreNormNull E)
    (u : E) (hu : 0 ≤ u) (φ : StrongDual ℝ E)
    (hφ : IsPositiveContinuousLinearFunctional φ) :
    ∃ a, 0 ≤ a ∧ a ≤ u ∧ φ a = 0 ∧
      ∀ b, 0 ≤ b → b ≤ u → φ b = 0 → b ≤ a := by
  let s : Set E := {b | 0 ≤ b ∧ b ≤ u ∧ φ b = 0}
  have h0 : (0 : E) ∈ s := ⟨le_rfl, hu, map_zero φ⟩
  letI : Nonempty s := ⟨⟨0, h0⟩⟩
  have hm := monotone_of_positive hφ
  have hsup : SupClosed s := by
    intro a ha b hb
    refine ⟨ha.1.trans le_sup_left, sup_le ha.2.1 hb.2.1, ?_⟩
    apply le_antisymm _ (hφ _ (ha.1.trans le_sup_left))
    have hle : a ⊔ b ≤ a + b :=
      sup_le (le_add_of_nonneg_right hb.1) (le_add_of_nonneg_left ha.1)
    simpa only [map_add, ha.2.2, hb.2.2, add_zero] using hm hle
  letI : IsDirectedOrder s := hsup.directedOn.isDirectedOrder
  have hmono : Monotone (fun b : s => b.val) := fun _ _ hab => hab
  obtain ⟨a, ha⟩ := tendsto_of_monotone_bddAbove h hmono ⟨u, fun b => b.property.2.1⟩
  have hlub := isLUB_of_tendsto_atTop hmono ha
  have ht : Tendsto (fun b : s => φ b.val) atTop (𝓝 (φ a)) :=
    φ.continuous.continuousAt.tendsto.comp ha
  have hz : φ a = 0 := tendsto_nhds_unique ht (by
    simpa only [show ∀ b : s, φ b.val = 0 from fun b => b.property.2.2] using
      (tendsto_const_nhds : Tendsto (fun _ : s => (0 : ℝ)) atTop (𝓝 0)))
  exact ⟨a, hlub.1 ⟨⟨0, h0⟩, rfl⟩, hlub.2 (by
    rintro _ ⟨b, rfl⟩
    exact b.property.2.1), hz, fun b hb hbu hbφ => hlub.1 ⟨⟨b, hb, hbu, hbφ⟩, rfl⟩⟩

/-- There is a positive continuous functional on the ambient lattice that
is faithful on the positive cone of the principal band of `u`. -/
theorem exists_faithful_principalBand_functional (h : DisjointSequencesAreNormNull E)
    {u : E} (hu : 0 ≤ u) :
    ∃ φ : StrongDual ℝ E, IsPositiveContinuousLinearFunctional φ ∧
      ∀ x, 0 ≤ x → x ∈ principalBand u → φ x = 0 → x = 0 := by
  classical
  let P := {x : E // 0 ≤ x}
  choose f hfpos hfnorm hfvalue using fun x : P => exists_positive_norming x.val x.property
  choose r hrpos hrle hrval hrmax using
    fun x : P => exists_greatest_null_below h x.val x.property (f x) (hfpos x)
  let v : ℕ → P := Nat.rec ⟨u, hu⟩ (fun _ x => ⟨r x, hrpos x⟩)
  have hvstep (n : ℕ) : (v (n + 1)).val ≤ (v n).val := hrle (v n)
  let w (n : ℕ) : ℝ := (1 / 2) ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  let g (n : ℕ) : StrongDual ℝ E := w n • f (v n)
  have hg : Summable g := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (f := w) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n).le]
      exact mul_le_of_le_one_right (hw n).le (hfnorm (v n))
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let φ : StrongDual ℝ E := ∑' n, g n
  have hsum (x : E) : HasSum (fun n => g n x) (φ x) := by
    let ev : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
    exact hg.hasSum.map ev ev.continuous
  have hgpos (x : E) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ g n x :=
    mul_nonneg (hw n).le (hfpos (v n) x hx)
  have hvanish (x : E) (hx : 0 ≤ x) (hxφ : φ x = 0) (n : ℕ) : f (v n) x = 0 := by
    have hle := (hsum x).summable.le_tsum n (fun j _ => hgpos x hx j)
    rw [(hsum x).tsum_eq, hxφ] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (hgpos x hx n))).resolve_left (hw n).ne'
  have hnorm_rem (n : ℕ) : ‖(v n).val‖ ≤ ‖(v n).val - (v (n + 1)).val‖ := by
    have hle := (f (v n)).le_opNorm ((v n).val - (v (n + 1)).val)
    rw [Real.norm_eq_abs, map_sub, hfvalue, show f (v n) (v (n + 1)).val = 0 from hrval _,
      sub_zero, abs_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) (hfnorm (v n)))
  have hanti : Antitone (fun n => (v n).val) := antitone_nat_of_succ_le hvstep
  obtain ⟨a, ha⟩ := tendsto_of_monotone_bddAbove h (fun i j hij => neg_le_neg (hanti hij))
    ⟨0, fun i => neg_nonpos.mpr (v i).property⟩
  have hvlim : Tendsto (fun n => (v n).val) atTop (𝓝 (-a)) := by simpa using ha.neg
  have hvlim' := (tendsto_add_atTop_iff_nat 1).mpr hvlim
  have hdiff : Tendsto (fun n => ‖(v n).val - (v (n + 1)).val‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hvlim.sub hvlim').norm
  have hfaithful (x : E) (hx : 0 ≤ x) (hxu : x ≤ u) (hxφ : φ x = 0) : x = 0 := by
    have hxv (n : ℕ) : x ≤ (v n).val := by
      induction n with
      | zero => exact hxu
      | succ n => exact hrmax (v n) x hx ‹x ≤ (v n).val› (hvanish x hx hxφ n)
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply ge_of_tendsto' hdiff
    intro n
    apply le_trans _ (hnorm_rem n)
    apply HasSolidNorm.solid
    simpa only [abs_of_nonneg hx, abs_of_nonneg (v n).property] using hxv n
  refine ⟨φ, fun x hx => ?_, fun x hx hxb hxφ => ?_⟩
  · rw [← (hsum x).tsum_eq]
    exact tsum_nonneg (hgpos x hx)
  · have hφmono : Monotone φ := monotone_of_positive fun b hb => by
      rw [← (hsum b).tsum_eq]
      exact tsum_nonneg (hgpos b hb)
    have hxu : x ⊓ u = 0 :=
      hfaithful (x ⊓ u) (le_inf hx hu) inf_le_right
        (le_antisymm ((hφmono inf_le_left).trans_eq hxφ) (by
          rw [← (hsum _).tsum_eq]
          exact tsum_nonneg (hgpos _ (le_inf hx hu))))
    exact eq_zero_of_mem_principalBand_of_disjoint hxb (by
      simpa [LatticeDisjoint, abs_of_nonneg hx, abs_of_nonneg hu] using hxu)

/-- On an order interval in the band, small functional values force small
ambient norm. Faithfulness and order continuity supply this implication
uniformly on the interval. -/
theorem norm_small_of_principalBand_functional_small (h : DisjointSequencesAreNormNull E)
    {u : E} {φ : StrongDual ℝ E} (hφ : IsPositiveContinuousLinearFunctional φ)
    (hfaith : ∀ x, 0 ≤ x → x ∈ principalBand u → φ x = 0 → x = 0)
    {v : E} (hv : 0 ≤ v) (hvb : v ∈ principalBand u) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, 0 ≤ x → x ≤ v → φ x < δ → ‖x‖ < ε := by
  classical
  by_contra! hbad
  let b (n : ℕ) : ℝ := (1 / 2) ^ n
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hb_step (n : ℕ) : b n = 2 * b (n + 1) := by
    dsimp [b]
    rw [pow_succ]
    ring
  choose x hx hxu hxφ hlarge using fun n : ℕ => hbad (b n) (hb n)
  let q (n : ℕ) : ℕ → E :=
    Nat.rec (x n) (fun k a => a ⊔ x (n + k + 1))
  have hq_mono (n : ℕ) : Monotone (q n) :=
    monotone_nat_of_le_succ fun _ => le_sup_left
  have hq_v (n k : ℕ) : q n k ≤ v := by
    induction k with
    | zero => exact hxu n
    | succ k ih => exact sup_le ih (hxu _)
  have hq_nonneg (n k : ℕ) : 0 ≤ q n k :=
    (hx n).trans (hq_mono n (Nat.zero_le k))
  have hq_x (n k : ℕ) : x (n + k) ≤ q n k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_sup_right
  have hq_bound (n : ℕ) (z : E) (hz : ∀ j ≥ n, x j ≤ z) (k : ℕ) : q n k ≤ z := by
    induction k with
    | zero => exact hz n le_rfl
    | succ k ih => exact sup_le ih (hz _ (by omega))
  have hφq (n k : ℕ) : φ (q n k) ≤ 2 * b n - b (n + k) := by
    induction k with
    | zero => change φ (x n) ≤ 2 * b n - b n; linarith [hxφ n]
    | succ k ih =>
      have hle : q n (k + 1) ≤ q n k + x (n + k + 1) :=
        sup_le (le_add_of_nonneg_right (hx _)) (le_add_of_nonneg_left (hq_nonneg n k))
      have hφle := (monotone_of_positive hφ) hle
      rw [map_add] at hφle
      exact hφle.trans (by
        have hstep := hb_step (n + k)
        change _ ≤ 2 * b n - b (n + k + 1)
        linarith [hxφ (n + k + 1)])
  choose y hy using fun n => tendsto_of_monotone_bddAbove h (hq_mono n) ⟨v, hq_v n⟩
  have hlub (n : ℕ) := isLUB_of_tendsto_atTop (hq_mono n) (hy n)
  have hy_nonneg (n : ℕ) : 0 ≤ y n := (hx n).trans ((hlub n).1 ⟨0, rfl⟩)
  have hy_v (n : ℕ) : y n ≤ v := (hlub n).2 (by
    rintro _ ⟨k, rfl⟩
    exact hq_v n k)
  have hy_x (n j : ℕ) (hj : n ≤ j) : x j ≤ y n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (hq_x n k).trans ((hlub n).1 ⟨k, rfl⟩)
  have hy_anti : Antitone y := by
    intro n m hnm
    apply (hlub m).2
    rintro _ ⟨k, rfl⟩
    exact hq_bound m (y n) (fun j hj => hy_x n j (hnm.trans hj)) k
  have hφy (n : ℕ) : φ (y n) ≤ 2 * b n := by
    apply le_of_tendsto' (φ.continuous.continuousAt.tendsto.comp (hy n))
    intro k
    exact (hφq n k).trans (sub_le_self _ (hb _).le)
  obtain ⟨a, ha⟩ := tendsto_of_monotone_bddAbove h
    (fun i j hij => neg_le_neg (hy_anti hij)) ⟨0, fun i => neg_nonpos.mpr (hy_nonneg i)⟩
  have hylim : Tendsto y atTop (𝓝 (-a)) := by simpa using ha.neg
  have ha0 : 0 ≤ -a := ge_of_tendsto' hylim hy_nonneg
  have hav : -a ≤ v := le_of_tendsto' hylim hy_v
  have hb_lim : Tendsto b atTop (𝓝 0) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).tendsto_atTop_zero
  have hφa : φ (-a) = 0 := by
    apply le_antisymm _ (hφ _ ha0)
    have htwo : Tendsto (fun n => (2 : ℝ) * b n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb_lim.const_mul 2
    exact le_of_tendsto_of_tendsto' (φ.continuous.continuousAt.tendsto.comp hylim) htwo hφy
  have hab : -a ∈ principalBand u := principalBand_solid
    (by simpa only [abs_of_nonneg ha0, abs_of_nonneg hv] using hav) hvb
  have ha_zero := hfaith (-a) ha0 hab hφa
  rw [ha_zero] at hylim
  have hεle : ε ≤ 0 := by
    apply ge_of_tendsto' (by simpa only [norm_zero] using hylim.norm)
    intro n
    exact (hlarge n).trans (HasSolidNorm.solid (by
      simpa only [abs_of_nonneg (hx n), abs_of_nonneg (hy_nonneg n)] using hy_x n n le_rfl))
  exact hε.not_ge hεle

end
end Axioms2
