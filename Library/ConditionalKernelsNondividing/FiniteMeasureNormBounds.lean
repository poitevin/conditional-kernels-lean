import ConditionalKernelsNondividing.ModularNormMargin

/-! Uniform scalar bounds give modular and Luxemburg norm bounds on
finite measures, including measures and vectors that vanish. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- For scalar bounds at most one, the lower exponent bound one gives a
linear modular estimate in the scalar bound and the total measure. -/
theorem modular_le_const_mul_measure_of_ae_abs_le (f : Ω →ₘ[μ] ℝ) {c : ℝ}
    (hc1 : c ≤ 1) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ c) :
    p.modular μ f ≤ ENNReal.ofReal c * μ univ := by
  change (∫⁻ ω, variablePower p f ω ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ _ω, ENNReal.ofReal c ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hf] with ω hω
      unfold variablePower
      calc
        _ ≤ ENNReal.ofReal c ^ p ω :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) (p.nonneg ω)
        _ ≤ ENNReal.ofReal c ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_ge
            (by simpa using ENNReal.ofReal_le_ofReal hc1) (p.one_le ω)
        _ = _ := ENNReal.rpow_one _
    _ = _ := by simp

/-- Every essentially bounded representative belongs to each bounded
Nakano exponent space on a finite measure, without changing its quotient. -/
theorem memFinite_of_ae_abs_le (f : Ω →ₘ[μ] ℝ) (hμ : μ univ < ∞)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ C) : p.MemFinite μ f := by
  let c := C + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos hC zero_lt_one
  let g : Ω →ₘ[μ] ℝ := c⁻¹ • f
  have hg : ∀ᵐ ω ∂μ, |g ω| ≤ 1 := by
    filter_upwards [hf, AEEqFun.coeFn_smul c⁻¹ f] with ω hω hsmul
    change |(c⁻¹ • f : Ω →ₘ[μ] ℝ) ω| ≤ _
    rw [hsmul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      _ ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hc.le)
      _ ≤ 1 := by
        rw [← div_eq_inv_mul]
        exact (div_le_one hc).mpr (by dsimp [c]; linarith)
  have hgfin : p.MemFinite μ g := by
    have hmod := modular_le_const_mul_measure_of_ae_abs_le (p := p) g le_rfl hg
    simp only [ENNReal.ofReal_one, one_mul] at hmod
    exact hmod.trans_lt hμ
  have hscaled := Exponent.memFinite_smul hgfin c
  have heq : c • g = f := by
    dsimp [g]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rwa [heq] at hscaled

/-- A bounded real a.e. representative gives an actual vector for any
bounded exponent on the same finite measure. -/
def boundedRepresentative (p : Exponent Ω) (f : Ω →ₘ[μ] ℝ) (hμ : μ univ < ∞)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ C) : p.Space μ :=
  ⟨f, memFinite_of_ae_abs_le f hμ hC hf⟩

@[simp]
theorem boundedRepresentative_val (p : Exponent Ω) (f : Ω →ₘ[μ] ℝ) (hμ : μ univ < ∞)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    (boundedRepresentative p f hμ hC hf).1 = f := rfl

/-- On total measure at most two, a uniform a.e. scalar error δ has
Luxemburg norm at most 2δ. The endpoint exponent one is included. -/
theorem norm_le_two_mul_of_ae_abs_le (f : p.Space μ) (hμ : μ univ ≤ 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ᵐ ω ∂μ, |f.1 ω| ≤ δ) : ‖f‖ ≤ 2 * δ := by
  by_cases hzero : δ = 0
  · subst δ
    have hfzero : f = 0 := by
      apply Subtype.ext
      apply AEEqFun.ext
      filter_upwards [hf, AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ)] with ω hω hz
      exact (abs_eq_zero.mp (le_antisymm hω (abs_nonneg _))).trans hz.symm
    simp [hfzero]
  have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hzero)
  have hscale : 0 < 2 * δ := mul_pos (by norm_num) hδpos
  let u : p.Space μ := (2 * δ)⁻¹ • f
  have hu : ∀ᵐ ω ∂μ, |u.1 ω| ≤ (1 / 2 : ℝ) := by
    filter_upwards [hf, AEEqFun.coeFn_smul (2 * δ)⁻¹ f.1] with ω hω hsmul
    change |((2 * δ)⁻¹ • f.1 : Ω →ₘ[μ] ℝ) ω| ≤ _
    rw [hsmul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hscale.le)]
    calc
      _ ≤ (2 * δ)⁻¹ * δ := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hscale.le)
      _ = 1 / 2 := by field_simp
  have humod : p.modular μ u.1 ≤ 1 := by
    calc
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * μ univ :=
        modular_le_const_mul_measure_of_ae_abs_le u.1 (by norm_num) hu
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * 2 := mul_le_mul_right hμ _
      _ = 1 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
  have hunorm : ‖u‖ ≤ 1 := (p.luxemburgGauge_le_one_iff_modular_le_one μ u).mpr humod
  have hdiv : ‖f‖ / (2 * δ) ≤ 1 := by
    simpa only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le),
      div_eq_inv_mul] using hunorm
  exact (div_le_one hscale).mp hdiv

end ConditionalKernelsNondividing
