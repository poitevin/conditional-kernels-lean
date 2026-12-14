import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice
import NakanoLattices.MeasureAlgebras.BooleanScalarSuprema
import GurarijBanachLattice.Foundations.BanachLattice
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Completeness of the Luxemburg lattice by the Boolean tail bound and absolute series. -/

namespace NakanoLattices

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

set_option autoImplicit false

namespace BooleanNakanoSpace

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => booleanNakanoModular cSup hcSup m

/-- At a level at least one, the modular bounds the mass of the original upper cut. -/
theorem mass_cut_mul_lowerPower_le_modular (f : S) {t : ℚ} (ht : 1 ≤ t) :
    ENNReal.ofReal ((t : ℝ) ^ p.lower) * m.mass (f.cut t) ≤ Θ f p.scalar := by
  let u : Fin 2 → S := ![f, p.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  let x : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let q : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hx : Measurable x := measurable_pi_apply 0
  have hq : Measurable q := measurable_pi_apply 1
  have hfx : (coordinateScalar β hcSup x hx).toRational = f :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 0)
  have hpq : (coordinateScalar β hcSup q hq).toRational = p.scalar :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u 1)
  let A := x ⁻¹' Ioi (t : ℝ)
  let D := q ⁻¹' Icc p.lower p.upper
  have hA : MeasurableSet A := hx measurableSet_Ioi
  have hD : MeasurableSet D := hq measurableSet_Icc
  have hfull : β.value D hD = ⊤ := by
    let γ := β.comap q hq
    have he := γ.value_eq_of_ratUpperCuts (booleanScalarEvaluation cSup hcSup p.scalar)
      (fun r => (intrinsicJointBorel_coordinateCut cSup hcSup u 1 r).trans
        (booleanScalarEvaluation_cut cSup hcSup p.scalar r).symm) (measurableSet_Icc (a := p.lower) (b := p.upper))
    exact he.trans p.full
  have hmass : coordinateDistribution β hcSup m (A ∩ D) = m.mass (f.cut t) := by
    rw [coordinateDistribution_apply _ hcSup m (hA.inter hD), β.map_inter hcSup A D hA hD, hfull,
      inf_top_eq]
    exact congrArg m.mass (intrinsicJointBorel_coordinateCut cSup hcSup u 0 t)
  rw [← hmass, ← lintegral_indicator_const (hA.inter hD), ← hfx, ← hpq, booleanNakanoModular_coordinate]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ A ∩ D
  · rw [indicator_of_mem hz]
    have ht₁ : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hzx : (t : ℝ) < x z := hz.1
    have hzq : q z ∈ Icc p.lower p.upper := hz.2
    apply ENNReal.ofReal_le_ofReal
    exact (Real.rpow_le_rpow_of_exponent_le ht₁ (hzq.1.trans (le_max_right 1 (q z)))).trans
      (Real.rpow_le_rpow (zero_le_one.trans ht₁) (hzx.le.trans (le_abs_self _)) (by positivity))
  · rw [indicator_of_notMem hz]
    exact zero_le _

/-- Chapter 1's bound on each upper integer tail of a vector in the unit ball. -/
theorem mass_integer_cut_le (f : X) (hf : ‖f‖ ≤ 1) (n : ℕ) :
    m.mass (f.scalar.cut (n + 1 : ℚ)) ≤ (ENNReal.ofReal (((n : ℝ) + 1) ^ p.lower))⁻¹ := by
  have hpow : 0 < ((n : ℝ) + 1) ^ p.lower := by positivity
  have h := mass_cut_mul_lowerPower_le_modular (p := p) (m := m) f.scalar
    (t := (n + 1 : ℚ)) (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hle := h.trans ((norm_le_one_iff_modular_le_one f).mp hf)
  rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hle
  rw [← one_div]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpow).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])

private theorem integerTails_unitBall (f : ℕ → X) (hf : Monotone f) (hb : ∀ n, ‖f n‖ ≤ 1) :
    IsGLB (range fun n : ℕ => cSup (fun i => (f i).scalar.cut (n + 1 : ℚ))) ⊥ := by
  refine ⟨fun _ _ => bot_le, fun d hd => le_bot_iff.mpr ((m.mass_eq_zero_iff d).mp ?_)⟩
  apply le_bot_iff.mp
  have ht : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto_of_tendsto' (g := _) tendsto_const_nhds ht
  intro n
  let e i := (f i).scalar.cut (n + 1 : ℚ)
  have he : Monotone e := fun _ _ hij => ((scalar_le_iff).mpr (hf hij)) _
  refine (booleanMeasureMass_mono cSup hcSup m (hd (mem_range_self n))).trans ?_
  rw [booleanMeasureMass_monotone_iSup cSup hcSup m e he]
  apply iSup_le
  intro i
  refine (mass_integer_cut_le (f i) (hb i) n).trans ?_
  apply ENNReal.inv_le_inv.mpr
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) p.one_le_lower)

/-- A nonnegative increasing sequence in the unit ball has a supremum in the
unit ball, obtained by joining its rational cuts. -/
theorem exists_isLUB_norm_le_one (f : ℕ → X) (hf : Monotone f)
    (hzero : ∀ n, 0 ≤ f n) (hb : ∀ n, ‖f n‖ ≤ 1) :
    ∃ x : X, IsLUB (range f) x ∧ ‖x‖ ≤ 1 := by
  obtain ⟨w, hw, _⟩ := exists_booleanScalar_isLUB_of_integerTails cSup hcSup (fun n => (f n).scalar)
    (integerTails_unitBall f hf hb)
  have hlim := booleanNakanoModular_tendsto_of_monotone cSup hcSup m p.scalar
    (fun n => (f n).scalar) (fun n => (scalar_le_iff).mpr (hzero n))
    (fun _ _ hnm => (scalar_le_iff).mpr (hf hnm)) hw
  have hw₁ := le_of_tendsto' hlim (fun n => (norm_le_one_iff_modular_le_one (f n)).mp (hb n))
  let x : X := ⟨w, hw₁.trans_lt ENNReal.one_lt_top⟩
  refine ⟨x, ⟨?_, ?_⟩, (norm_le_one_iff_modular_le_one x).mpr hw₁⟩
  · rintro _ ⟨n, rfl⟩
    exact (scalar_le_iff).mp (hw.1 (mem_range_self n))
  · intro y hy
    apply (scalar_le_iff).mp
    apply hw.2
    rintro _ ⟨n, rfl⟩
    exact (scalar_le_iff).mpr (hy (mem_range_self n))

/-- Increasing nonnegative sequences bounded in norm have a supremum with the same bound. -/
theorem exists_isLUB_norm_le (f : ℕ → X) (hf : Monotone f) (hzero : ∀ n, 0 ≤ f n)
    {b : ℝ} (hb : 0 ≤ b) (hn : ∀ n, ‖f n‖ ≤ b) : ∃ x : X, IsLUB (range f) x ∧ ‖x‖ ≤ b := by
  rcases hb.eq_or_lt with hb | hb
  · have he : f = fun _ => (0 : X) :=
      funext fun n => norm_le_zero_iff.mp ((hn n).trans_eq hb.symm)
    rw [he, range_const]
    exact ⟨0, isLUB_singleton, norm_zero.trans_le hb.le⟩
  let J : X ≃o X := OrderIso.smulRight hb
  let g n := b⁻¹ • f n
  have hg : Monotone g := fun _ _ h => smul_le_smul_of_nonneg_left (hf h) (inv_nonneg.mpr hb.le)
  have hzero' n : 0 ≤ g n := smul_nonneg (inv_nonneg.mpr hb.le) (hzero n)
  have hball n : ‖g n‖ ≤ 1 := by
    rw [show g n = b⁻¹ • f n from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
    exact (mul_le_mul_of_nonneg_left (hn n) (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')
  obtain ⟨w, hw, hnw⟩ := exists_isLUB_norm_le_one g hg hzero' hball
  refine ⟨b • w, ?_, ?_⟩
  · have hJ := (J.isLUB_image').mpr hw
    rw [← range_comp] at hJ
    simpa only [J, g, Function.comp_def, OrderIso.smulRight_apply, smul_inv_smul₀ hb.ne'] using hJ
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left hnw hb.le).trans_eq (mul_one b)

/-- The partial sums of a positive series converge to their cut supremum.
The norm error is bounded by the sum of the remaining norms. -/
theorem exists_sum_isLUB_norm_sub_le (g : ℕ → X) (hzero : ∀ i, 0 ≤ g i)
    (hg : Summable fun i => ‖g i‖) :
    ∃ w : X, IsLUB (range fun n => ∑ i ∈ Finset.range n, g i) w ∧
      ∀ n, ‖w - ∑ i ∈ Finset.range n, g i‖ ≤ ∑' i, ‖g (i + n)‖ := by
  let s n := ∑ i ∈ Finset.range n, g i
  have hs : Monotone s := monotone_nat_of_le_succ fun k => by
    rw [show s (k + 1) = s k + g k from Finset.sum_range_succ g k]
    exact le_add_of_nonneg_right (hzero k)
  have hs₀ n : 0 ≤ s n := Finset.sum_nonneg fun i _ => hzero i
  have hsn n : ‖s n‖ ≤ ∑' i, ‖g i‖ := (norm_sum_le _ _).trans
    (hg.sum_le_tsum (Finset.range n) fun i _ => norm_nonneg _)
  obtain ⟨w, hw, _⟩ := exists_isLUB_norm_le s hs hs₀ ((norm_nonneg _).trans (hsn 0)) hsn
  refine ⟨w, hw, fun n => ?_⟩
  let d k := s (n + k) - s n
  let c := ∑' i, ‖g (i + n)‖
  have hd : Monotone d := fun i j hij => sub_le_sub_right (hs (Nat.add_le_add_left hij n)) _
  have hd₀ k : 0 ≤ d k := sub_nonneg.mpr (hs (Nat.le_add_right n k))
  have hsum k : d k = ∑ i ∈ Finset.range k, g (i + n) := by
    dsimp only [d, s]
    rw [Finset.sum_range_add g n k, add_sub_cancel_left]
    simp only [Nat.add_comm]
  have hdN k : ‖d k‖ ≤ c := by
    have ht : Summable fun i => ‖g (i + n)‖ := (summable_nat_add_iff n).mpr hg
    rw [hsum]
    exact (norm_sum_le _ _).trans (ht.sum_le_tsum (Finset.range k) fun _ _ => norm_nonneg _)
  obtain ⟨z, hz, hnz⟩ := exists_isLUB_norm_le d hd hd₀ ((norm_nonneg _).trans (hdN 0)) hdN
  have hshift : IsLUB (range fun k => s (n + k)) w := by
    refine ⟨?_, fun a ha => hw.2 ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hw.1 (mem_range_self (n + k))
    · rintro _ ⟨k, rfl⟩
      exact (hs (Nat.le_add_left k n)).trans (ha (mem_range_self k))
  have hdiff : IsLUB (range d) (w - s n) := by
    have h := ((OrderIso.addRight (-(s n))).isLUB_image').mpr hshift
    simpa only [← range_comp, Function.comp_def, OrderIso.addRight_apply, d, sub_eq_add_neg] using h
  exact (hdiff.unique hz).symm ▸ hnz

private theorem exists_tendsto_sum_of_nonnegative (g : ℕ → X) (hzero : ∀ i, 0 ≤ g i)
    (hg : Summable fun i => ‖g i‖) : ∃ w : X, Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop (𝓝 w) := by
  obtain ⟨w, _, hw⟩ := exists_sum_isLUB_norm_sub_le g hzero hg
  refine ⟨w, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [dist_eq_norm, norm_sub_rev _ w]
  exact squeeze_zero (fun _ => norm_nonneg _) hw (tendsto_sum_nat_add fun i => ‖g i‖)

/-- The absolute-series proof of convergence on the original Boolean algebra. -/
theorem exists_tendsto_sum_of_summable_norm (g : ℕ → X) (hg : Summable fun i => ‖g i‖) :
    ∃ w : X, Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop (𝓝 w) := by
  have hpos : Summable fun i => ‖(g i)⁺‖ :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg (posPart_nonneg _), posPart_def]
      exact sup_le (le_abs_self _) (abs_nonneg _))
  have hneg : Summable fun i => ‖(g i)⁻‖ :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg (negPart_nonneg _), negPart_def]
      exact sup_le (neg_le_abs _) (abs_nonneg _))
  obtain ⟨a, ha⟩ := exists_tendsto_sum_of_nonnegative (fun i => (g i)⁺) (fun _ => posPart_nonneg _) hpos
  obtain ⟨b, hb⟩ := exists_tendsto_sum_of_nonnegative (fun i => (g i)⁻) (fun _ => negPart_nonneg _) hneg
  refine ⟨a - b, (ha.sub hb).congr fun n => ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => posPart_sub_negPart (g i)

/-- The Luxemburg norm on the finite cut scalars is complete. -/
instance : CompleteSpace X :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto exists_tendsto_sum_of_summable_norm

instance : GurarijBanachLattice.RealBanachLattice X where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

end BooleanNakanoSpace

end
end NakanoLattices
