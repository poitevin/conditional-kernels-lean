import ConditionalKernelsNondividing.ModularNormalization

/-! Scaling by a radius above the Luxemburg norm leaves a quantitative
modular margin below one. The bound is uniform on every fixed norm ball. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Above the norm, the modular is at most the ratio of the norm to the
chosen positive scale. Zero vectors are included. -/
theorem modular_inv_smul_le_norm_div (f : p.Space μ) {t : ℝ}
    (ht : 0 < t) (hft : ‖f‖ ≤ t) :
    p.modular μ (t⁻¹ • f : p.Space μ).1 ≤ ENNReal.ofReal (‖f‖ / t) := by
  by_cases hf : f = 0
  · subst f
    simp only [smul_zero, norm_zero, zero_div, ENNReal.ofReal_zero]
    exact (p.modular_zero μ).le
  · have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let u : p.Space μ := ‖f‖⁻¹ • f
    let c : ℝ := ‖f‖ / t
    have hu : ‖u‖ = 1 := by
      change ‖‖f‖⁻¹ • f‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)), inv_mul_cancel₀ hn.ne']
    have hcpos : 0 < c := div_pos hn ht
    have hcle : c ≤ 1 := (div_le_iff₀ ht).mpr (by simpa only [one_mul] using hft)
    have hsplit : t⁻¹ • f = c • u := by
      change t⁻¹ • f = (‖f‖ / t) • (‖f‖⁻¹ • f)
      rw [smul_smul]
      congr 1
      field_simp
    have hscale := p.modular_smul_upper_of_le_one μ u.1 hcpos hcle
    rw [modular_eq_one_of_norm_eq_one u hu, mul_one] at hscale
    have hpow : ENNReal.ofReal c ^ p.lower ≤ ENNReal.ofReal c := by
      calc
        _ ≤ ENNReal.ofReal c ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_ge
            (by simpa using ENNReal.ofReal_le_ofReal hcle) p.one_le_lower
        _ = _ := ENNReal.rpow_one _
    rw [hsplit]
    exact hscale.trans hpow

/-- Adding any positive error to the norm yields an explicit modular
margin; no finite ambient measure hypothesis is needed. -/
theorem modular_norm_add_pos_le (f : p.Space μ) {ε : ℝ} (hε : 0 < ε) :
    p.modular μ ((‖f‖ + ε)⁻¹ • f : p.Space μ).1 ≤
      ENNReal.ofReal (‖f‖ / (‖f‖ + ε)) :=
  modular_inv_smul_le_norm_div f (add_pos_of_nonneg_of_pos (norm_nonneg f) hε)
    (le_add_of_nonneg_right hε.le)

/-- On a norm ball of radius R the modular margin depends only on R
and the positive error, not on the vector or the underlying measure. -/
theorem modular_norm_add_pos_le_of_norm_le (f : p.Space μ) {R ε : ℝ}
    (hR : ‖f‖ ≤ R) (hε : 0 < ε) :
    p.modular μ ((‖f‖ + ε)⁻¹ • f : p.Space μ).1 ≤ ENNReal.ofReal (R / (R + ε)) := by
  apply (modular_norm_add_pos_le f hε).trans
  apply ENNReal.ofReal_le_ofReal
  have hfpos := add_pos_of_nonneg_of_pos (norm_nonneg f) hε
  have hRpos := add_pos_of_nonneg_of_pos ((norm_nonneg f).trans hR) hε
  apply (div_le_div_iff₀ hfpos hRpos).mpr
  nlinarith

/-- The real bound supplying that margin is strictly below one. -/
theorem norm_ball_modular_margin_lt_one {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    R / (R + ε) < 1 := by
  apply (div_lt_iff₀ (add_pos_of_nonneg_of_pos hR hε)).mpr
  linarith

end ConditionalKernelsNondividing
