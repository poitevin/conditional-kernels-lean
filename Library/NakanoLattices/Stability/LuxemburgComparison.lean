import NakanoLattices.Stability.ScaledTermModular

/-! The common Luxemburg divisor of §5.3, for term norms on the original algebras. -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C] {joins : (ℕ → C) → C}
  {hjoins : ∀ u, IsLUB (range u) (joins u)} {m : BooleanSigmaMeasureData C joins}
  {p q : BooleanNakanoExponent joins hjoins}

local notation "Θ" => booleanNakanoModular joins hjoins m

private theorem norm_le_realModular_of_one_le (w : BooleanNakanoSpace m p) (hw : 1 ≤ ‖w‖) :
    ‖w‖ ≤ (Θ w.scalar p.scalar).toReal := by
  have hmod := (booleanNakanoLuxemburgGauge_modular_bounds joins hjoins m p.scalar
    p.one_le_lower p.lower_le_upper p.full w.scalar w.finite_modular).1
  rw [← norm_eq_gauge w] at hmod
  apply le_trans _ (ENNReal.toReal_mono w.finite_modular.ne hmod)
  have hmin : ‖w‖ ≤ min (‖w‖ ^ p.lower) (‖w‖ ^ p.upper) := by
    have h (a : ℝ) (ha : 1 ≤ a) : ‖w‖ ≤ ‖w‖ ^ a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw ha
    exact le_min (h _ p.one_le_lower) (h _ (p.one_le_lower.trans p.lower_le_upper))
  rwa [ENNReal.toReal_ofReal ((norm_nonneg _).trans hmin)]

private theorem no_norm_gap_of_scaled_modular_close (u : BooleanNakanoSpace m p)
    (v : BooleanNakanoSpace m q) {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hv : ‖v‖ ≤ R)
    (hclose : ∀ t ∈ Icc 0 (2 / κ),
      |(Θ (t • u).scalar p.scalar).toReal - (Θ (t • v).scalar q.scalar).toReal| < κ / (2 * R)) :
    ¬‖u‖ + κ ≤ ‖v‖ := by
  intro hgap
  let d := ‖u‖ + κ / 2
  have hd₀ : κ / 2 ≤ d := le_add_of_nonneg_left (norm_nonneg _)
  have hd : 0 < d := (half_pos hκ).trans_le hd₀
  have hdR : d ≤ R := by dsimp [d]; linarith
  have hscale : d⁻¹ ∈ Icc 0 (2 / κ) := by
    refine ⟨inv_nonneg.mpr hd.le, ?_⟩
    rw [← one_div, ← show 1 / (κ / 2) = 2 / κ from by ring]
    exact one_div_le_one_div_of_le (half_pos hκ) hd₀
  have hsmall : (Θ (d⁻¹ • u).scalar p.scalar).toReal ≤ 1 := by
    exact_mod_cast ENNReal.toReal_mono ENNReal.one_ne_top
      ((norm_le_iff_modular_inv_smul_le_one u hd).mp (by dsimp [d]; linarith))
  have hlarge : 1 + κ / (2 * R) ≤ ‖d⁻¹ • v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul]
    calc
      _ ≤ 1 + κ / (2 * d) := by gcongr
      _ = (‖u‖ + κ) / d := by
        field_simp [hd.ne']
        dsimp [d]
        ring
      _ ≤ ‖v‖ / d := div_le_div_of_nonneg_right hgap hd.le
  have hbig : 1 ≤ ‖d⁻¹ • v‖ := (le_add_of_nonneg_right (by positivity)).trans hlarge
  have hmod := norm_le_realModular_of_one_le (d⁻¹ • v) hbig
  have habs := (abs_lt.mp (hclose d⁻¹ hscale)).1
  linarith

/-- Comparing both modulars at the same reciprocal divisor controls the norm
gap. The divisor lies between `κ / 2` and the common norm bound `R`. -/
theorem abs_norm_sub_lt_of_scaled_modular_close (u : BooleanNakanoSpace m p)
    (v : BooleanNakanoSpace m q) {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hclose : ∀ t ∈ Icc 0 (2 / κ),
      |(Θ (t • u).scalar p.scalar).toReal - (Θ (t • v).scalar q.scalar).toReal| < κ / (2 * R)) :
    |‖u‖ - ‖v‖| < κ := by
  have h₁ := no_norm_gap_of_scaled_modular_close u v hR hκ hv hclose
  have h₂ := no_norm_gap_of_scaled_modular_close v u hR hκ hu (fun t ht => by
    rw [abs_sub_comm]
    exact hclose t ht)
  rw [not_le] at h₁ h₂
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- A single exponent tolerance controls the unnormalized norm of a term for
all tuples whose two evaluated term norms are bounded by `R`. -/
theorem exists_uniform_termNorm_exponentChange {n : ℕ} (radii : Fin n → BallRadius)
    (term : NumericalRealLatticeTerm n) (s R : ℝ) (hR : 0 < R) {κ : ℝ} (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {D : Type*} [BooleanAlgebra D]
      (cSup : (ℕ → D) → D) (hcSup : ∀ u, IsLUB (range u) (cSup u))
      (mass : BooleanSigmaMeasureData D cSup) (p q : BooleanNakanoExponent cSup hcSup),
    p.upper ≤ s → q.upper ≤ s →
    booleanScalarAbs cSup hcSup (booleanScalarSub cSup hcSup p.scalar q.scalar) ≤
      booleanScalarConst cSup hcSup η →
    ∀ (f : ∀ i, ClosedBall (BooleanNakanoSpace mass p) (radii i)),
      let u := term.eval (fun i => (f i).1)
      let v := term.eval (fun i => radiusExponentChange p q (radii i) (f i).1)
      ‖u‖ ≤ R → ‖v‖ ≤ R → |‖u‖ - ‖v‖| < κ := by
  obtain ⟨η, hη, hmod⟩ := exists_uniform_scaledTermModular radii term s (2 / κ)
    (div_pos hκ (by positivity : 0 < 2 * R))
  refine ⟨η, hη, ?_⟩
  intro D inst cSup hcSup mass p q hp hq hpq f
  dsimp only
  intro hu hv
  exact abs_norm_sub_lt_of_scaled_modular_close _ _ hR hκ hu hv (hmod cSup hcSup mass p q hp hq hpq f)

end
end NakanoLattices.BooleanNakanoSpace
