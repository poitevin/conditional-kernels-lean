import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import NakanoLattices.Stability.HomogeneousHingeApproximation

/-! Approximate the interaction part of a continuous positively homogeneous
kernel by finitely many minima of separate nonnegative functions. -/

namespace NakanoLattices

open Set Metric MeasureTheory

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

omit [NormedSpace ℝ E] [ProperSpace E] in
private theorem exists_measurable_finite_choice [DecidableEq E] (s : Finset E) (η : ℝ) :
    ∃ f : E → E, Measurable f ∧ (∀ z, f z ∈ insert 0 s) ∧
      ∀ z, (∃ c ∈ s, dist z c < η) → dist z (f z) < η := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, measurable_const, by simp, by simp⟩
  | @insert c t hc ih =>
    obtain ⟨f, hf, hmem, hnear⟩ := ih
    let g (z : E) := if z ∈ ball c η then c else f z
    refine ⟨g, measurable_const.piecewise isOpen_ball.measurableSet hf, ?_, ?_⟩
    · intro z
      by_cases hz : z ∈ ball c η
      · rw [show g z = c from if_pos hz]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · simpa only [g, if_neg hz, Finset.mem_insert] using
          ((Finset.mem_insert.mp (hmem z)).elim Or.inl (fun h => Or.inr (Or.inr h)))
    · rintro z ⟨d, hd, hzd⟩
      by_cases hz : z ∈ ball c η
      · simpa only [g, if_pos hz] using hz
      · rw [show g z = f z from if_neg hz]
        exact hnear z ⟨d, (Finset.mem_insert.mp hd).resolve_left (fun he => hz (he ▸ hzd)), hzd⟩

omit [NormedSpace ℝ E] in
private theorem exists_unitBall_choice (η : ℝ) (hη : 0 < η) :
    ∃ (s : Finset E) (f : E → E), Measurable f ∧ (∀ z, f z ∈ s) ∧
      (∀ c ∈ s, ‖c‖ ≤ 1) ∧ ∀ z, ‖z‖ ≤ 1 → dist z (f z) < η := by
  classical
  obtain ⟨T, hT, hfin, hcover⟩ := finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : E) 1).totallyBounded η hη
  obtain ⟨f, hfm, hf, hnear⟩ := exists_measurable_finite_choice hfin.toFinset η
  refine ⟨insert 0 hfin.toFinset, f, hfm, hf, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · simp
    · exact mem_closedBall_zero_iff.mp (hT (hfin.mem_toFinset.mp hc))
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp (hcover (mem_closedBall_zero_iff.mpr hz))
    exact hnear z ⟨c, hfin.mem_toFinset.mpr hc, hzc⟩

private def direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) : V :=
  ‖x‖⁻¹ • x

private theorem norm_direction_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) :
    ‖direction x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, direction]
  · rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem smul_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) :
    ‖x‖ • direction x = x := by
  by_cases hx : x = 0
  · simp [hx, direction]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private theorem measurable_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] :
    Measurable (direction : V → V) :=
  continuous_norm.measurable.inv.smul measurable_id

private def sectionValue (H : E × F → ℝ) (z : E × F × ℝ) : ℝ :=
  let a := z.2.2 • z.1
  let b := (1 - z.2.2) • z.2.1
  H (a, b) - H (a, 0) - H (0, b)

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_sectionValue (H : E × F → ℝ) (hH : Continuous H) :
    Continuous (sectionValue H) := by
  unfold sectionValue
  fun_prop

/-- The approximating functions depend on one input apiece and are bounded
by one common constant times its norm. The estimate is uniform on the
whole product, with error proportional to the combined input norm. -/
theorem exists_homogeneous_min_approximation [SecondCountableTopology E] [SecondCountableTopology F]
    (H : E × F → ℝ) (hH : Continuous H)
    (hhom : ∀ t : ℝ, 0 ≤ t → ∀ x : E, ∀ y : F, H (t • x, t • y) = t * H (x, y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ((E × F) × (ℕ × Fin 3))) (c : (E × F) × (ℕ × Fin 3) → ℝ)
      (P : (E × F) × (ℕ × Fin 3) → E → ℝ) (Q : (E × F) × (ℕ × Fin 3) → F → ℝ) (R : ℝ),
      0 < R ∧
      (∀ k ∈ s, Measurable (P k) ∧ Measurable (Q k) ∧
        (∀ x, 0 ≤ P k x ∧ P k x ≤ R * ‖x‖) ∧ (∀ y, 0 ≤ Q k y ∧ Q k y ≤ R * ‖y‖)) ∧
      ∀ x y, |H (x, y) - (H (x, 0) + H (0, y) + ∑ k ∈ s, c k * min (P k x) (Q k y))| ≤
        ε * (‖x‖ + ‖y‖) := by
  classical
  let D := closedBall (0 : E) 1 ×ˢ (closedBall (0 : F) 1 ×ˢ Icc (0 : ℝ) 1)
  have hD : IsCompact D := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hc : ContinuousOn (sectionValue H) D := (continuous_sectionValue H hH).continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hc)
    (ε / 2) (half_pos hε)
  obtain ⟨S, selE, hselE, hmemE, hnormE, hnearE⟩ := exists_unitBall_choice (E := E) δ hδ
  obtain ⟨T, selF, hselF, hmemF, hnormF, hnearF⟩ := exists_unitBall_choice (E := F) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNreal := (div_pos zero_lt_one hδ).trans hN
  have hNpos : 0 < N := by exact_mod_cast hNreal
  have hmesh : 1 / (N : ℝ) ≤ δ := (div_le_iff₀ hNreal).mpr
    ((div_le_iff₀ hδ).mp hN.le |>.trans_eq (mul_comm _ _))
  let J := Finset.Ioo 0 N ×ˢ (Finset.univ : Finset (Fin 3))
  let work := (S ×ˢ T) ×ˢ J
  let lower (j : ℕ × Fin 3) := (N : ℝ) - ((j.1 : ℝ) + hingeSlopeOffset j.2)
  let upper (j : ℕ × Fin 3) := (j.1 : ℝ) + hingeSlopeOffset j.2
  let c (k : (E × F) × (ℕ × Fin 3)) := hingeCoefficient k.2.2 *
    sectionValue H (k.1.1, k.1.2, (k.2.1 : ℝ) / N)
  let P (k : (E × F) × (ℕ × Fin 3)) (x : E) :=
    if selE (direction x) = k.1.1 then lower k.2 * ‖x‖ else 0
  let Q (k : (E × F) × (ℕ × Fin 3)) (y : F) :=
    if selF (direction y) = k.1.2 then upper k.2 * ‖y‖ else 0
  have hslopes (j : ℕ × Fin 3) (hj : j ∈ J) :
      0 ≤ upper j ∧ 0 ≤ lower j := hinge_slopes_nonneg (Finset.mem_product.mp hj).1 j.2
  have hH₀ : H (0, 0) = 0 := by simpa using hhom 0 le_rfl (0 : E) (0 : F)
  refine ⟨work, c, P, Q, N, hNreal, ?_, ?_⟩
  · intro k hk
    have hj := hslopes k.2 (Finset.mem_product.mp hk).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (continuous_norm.measurable.const_mul _).piecewise
        ((hselE.comp measurable_direction) (measurableSet_singleton _)) measurable_const
    · exact (continuous_norm.measurable.const_mul _).piecewise
        ((hselF.comp measurable_direction) (measurableSet_singleton _)) measurable_const
    · intro x
      dsimp [P]
      split_ifs
      · exact ⟨mul_nonneg hj.2 (norm_nonneg _), mul_le_mul_of_nonneg_right
          (sub_le_self _ hj.1) (norm_nonneg _)⟩
      · exact ⟨le_rfl, mul_nonneg hNreal.le (norm_nonneg _)⟩
    · intro y
      dsimp [Q]
      split_ifs
      · exact ⟨mul_nonneg hj.1 (norm_nonneg _), mul_le_mul_of_nonneg_right
          (sub_nonneg.mp hj.2) (norm_nonneg _)⟩
      · exact ⟨le_rfl, mul_nonneg hNreal.le (norm_nonneg _)⟩
  · intro x y
    let a := ‖x‖
    let b := ‖y‖
    by_cases hab : 0 < a + b
    · let t := a / (a + b)
      let x₀ := direction x
      let y₀ := direction y
      let X := selE x₀
      let Y := selF y₀
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (norm_nonneg _) hab.le, (div_le_one hab).2 (le_add_of_nonneg_right (norm_nonneg _))⟩
      have hx₀ : ‖x₀‖ ≤ 1 := norm_direction_le x
      have hy₀ : ‖y₀‖ ≤ 1 := norm_direction_le y
      have hX : ‖X‖ ≤ 1 := hnormE X (hmemE x₀)
      have hY : ‖Y‖ ≤ 1 := hnormF Y (hmemF y₀)
      have hxy : |sectionValue H (x₀, y₀, t) - sectionValue H (X, Y, t)| ≤ ε / 2 := by
        have h₁ : (x₀, y₀, t) ∈ D :=
          ⟨mem_closedBall_zero_iff.mpr hx₀, mem_closedBall_zero_iff.mpr hy₀, ht⟩
        have h₂ : (X, Y, t) ∈ D :=
          ⟨mem_closedBall_zero_iff.mpr hX, mem_closedBall_zero_iff.mpr hY, ht⟩
        have hd : dist (x₀, y₀, t) (X, Y, t) < δ := by
          simp only [Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hnearE _ hx₀, hnearF _ hy₀, hδ⟩
        exact (by simpa only [Real.dist_eq] using hu _ h₁ _ h₂ hd :
          |sectionValue H (x₀, y₀, t) - sectionValue H (X, Y, t)| < ε / 2).le
      have hclose : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |r - s| < δ →
          |sectionValue H (X, Y, r) - sectionValue H (X, Y, s)| ≤ ε / 2 := by
        intro r hr s hs hrs
        have h₁ : (X, Y, r) ∈ D := ⟨mem_closedBall_zero_iff.mpr hX, mem_closedBall_zero_iff.mpr hY, hr⟩
        have h₂ : (X, Y, s) ∈ D := ⟨mem_closedBall_zero_iff.mpr hX, mem_closedBall_zero_iff.mpr hY, hs⟩
        have hd : dist (X, Y, r) (X, Y, s) < δ := by
          simp only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq]
          exact ⟨hδ, hδ, hrs⟩
        exact (by simpa only [Real.dist_eq] using hu _ h₁ _ h₂ hd :
          |sectionValue H (X, Y, r) - sectionValue H (X, Y, s)| < ε / 2).le
      have hsx : (a + b) • (t • x₀) = x := by
        rw [smul_smul, mul_div_cancel₀ _ hab.ne', smul_direction]
      have hsy : (a + b) • ((1 - t) • y₀) = y := by
        rw [smul_smul, show (a + b) * (1 - t) = b by dsimp [t]; field_simp; ring, smul_direction]
      have hres : (a + b) * sectionValue H (x₀, y₀, t) = H (x, y) - (H (x, 0) + H (0, y)) := by
        unfold sectionValue
        rw [mul_sub, mul_sub, ← hhom _ hab.le, ← hhom _ hab.le, ← hhom _ hab.le, hsx, hsy,
          smul_zero, smul_zero]
        ring
      have hsum : (∑ k ∈ work, c k * min (P k x) (Q k y)) =
          ∑ i ∈ Finset.Ioo 0 N, ∑ j : Fin 3, c ((X, Y), i, j) *
            min (lower (i, j) * a) (upper (i, j) * b) := by
        rw [Finset.sum_product]
        rw [Finset.sum_eq_single (X, Y)]
        · rw [Finset.sum_product]
          simp [P, Q, X, Y, x₀, y₀, a, b]
        · intro k hk hne
          apply Finset.sum_eq_zero
          intro j hj
          rcases not_and_or.mp (fun h : X = k.1 ∧ Y = k.2 => hne (Prod.ext h.1.symm h.2.symm)) with h | h
          · rw [show P (k, j) x = 0 by simp [P, ← show X = selE (direction x) from rfl, h]]
            have hq : 0 ≤ Q (k, j) y := by
              unfold Q
              split_ifs
              · exact mul_nonneg (hslopes _ hj).1 (norm_nonneg _)
              · rfl
            simp [min_eq_left hq]
          · rw [show Q (k, j) y = 0 by simp [Q, ← show Y = selF (direction y) from rfl, h]]
            have hp : 0 ≤ P (k, j) x := by
              unfold P
              split_ifs
              · exact mul_nonneg (hslopes _ hj).2 (norm_nonneg _)
              · rfl
            simp [min_eq_right hp]
        · exact fun h => (h (Finset.mem_product.mpr ⟨hmemE _, hmemF _⟩)).elim
      have happrox := abs_sub_hinge_sum_le (fun r => sectionValue H (X, Y, r))
        hNpos hmesh (by simp [sectionValue, hH₀]) (by simp [sectionValue, hH₀])
        hclose (norm_nonneg x) (norm_nonneg y) hab
      have hshift : |(a + b) * sectionValue H (x₀, y₀, t) -
          (a + b) * sectionValue H (X, Y, t)| ≤ (ε / 2) * (a + b) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hab.le, mul_comm (a + b)]
        exact mul_le_mul_of_nonneg_right hxy hab.le
      rw [hsum]
      change |H (x, y) - (H (x, 0) + H (0, y) + _)| ≤ _
      rw [show ∀ u v w z : ℝ, u - (v + w + z) = u - (v + w) - z from fun _ _ _ _ => by ring, ← hres]
      refine (abs_sub_le _ ((a + b) * sectionValue H (X, Y, t)) _).trans ?_
      exact (add_le_add hshift happrox).trans_eq (by ring)
    · have hx : x = 0 := norm_eq_zero.mp (by dsimp [a, b] at hab; linarith [norm_nonneg x, norm_nonneg y])
      have hy : y = 0 := norm_eq_zero.mp (by dsimp [a, b] at hab; linarith [norm_nonneg x, norm_nonneg y])
      subst x
      subst y
      simp [P, Q, hH₀]

end
end NakanoLattices
