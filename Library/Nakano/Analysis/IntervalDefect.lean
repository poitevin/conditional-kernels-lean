import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A bounded interval-support estimate for symmetric log-Laplace transforms

This file proves the exact analytic estimate used by the partition argument
behind the positive-definiteness scheme in `axioms`.  If a random variable is
supported in an interval of width `δ`, then the sum of its log-Laplace
transforms at `t` and `-t` is at most `δ ^ 2 * t ^ 2 / 4`.

The proof is self-contained modulo Mathlib.  It derives a scalar
Kantorovich inequality, applies it to `exp (t * X)`, and bounds the resulting
endpoint ratio using `cosh x ≤ exp (x ^ 2 / 2)`.  Thus no external Hoeffding
lemma is assumed.
-/

open MeasureTheory Set

namespace Nakano.Analysis

noncomputable section

/-- The pointwise algebraic inequality underlying Kantorovich's inequality. -/
theorem kantorovich_pointwise {m M z : ℝ} (hm : 0 < m)
    (hmz : m ≤ z) (hzM : z ≤ M) :
    z + m * M * z⁻¹ ≤ M + m := by
  have hz : 0 < z := hm.trans_le hmz
  have hprod : 0 ≤ (M - z) * (z - m) :=
    mul_nonneg (sub_nonneg.mpr hzM) (sub_nonneg.mpr hmz)
  field_simp
  nlinarith

/-- Squaring Mathlib's Gaussian upper bound for the hyperbolic cosine. -/
theorem cosh_sq_le_exp_sq (x : ℝ) :
    Real.cosh x ^ 2 ≤ Real.exp (x ^ 2) := by
  have h := Real.cosh_le_exp_half_sq x
  have hc : 0 ≤ Real.cosh x := (Real.cosh_pos x).le
  have he : 0 ≤ Real.exp (x ^ 2 / 2) := (Real.exp_pos _).le
  calc
    Real.cosh x ^ 2 ≤ Real.exp (x ^ 2 / 2) ^ 2 := by nlinarith
    _ = Real.exp (x ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- The endpoint ratio in Kantorovich's inequality is a squared hyperbolic
cosine. -/
theorem exp_endpoint_ratio_eq_cosh_sq (u v : ℝ) :
    (Real.exp u + Real.exp v) ^ 2 /
        (4 * Real.exp u * Real.exp v) =
      Real.cosh ((u - v) / 2) ^ 2 := by
  rw [Real.cosh_eq]
  have hu : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hv : Real.exp v = Real.exp (v / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have huv : Real.exp ((u - v) / 2) =
      Real.exp (u / 2) / Real.exp (v / 2) := by
    rw [show (u - v) / 2 = u / 2 - v / 2 by ring, Real.exp_sub]
  have hvu : Real.exp (-((u - v) / 2)) =
      Real.exp (v / 2) / Real.exp (u / 2) := by
    rw [show -((u - v) / 2) = v / 2 - u / 2 by ring, Real.exp_sub]
  rw [hu, hv, huv, hvu]
  field_simp [ne_of_gt (Real.exp_pos _)]
  ring

/-- The exponential endpoint ratio is controlled by the squared endpoint
difference. -/
theorem exp_endpoint_ratio_le (u v : ℝ) :
    (Real.exp u + Real.exp v) ^ 2 /
        (4 * Real.exp u * Real.exp v) ≤
      Real.exp ((u - v) ^ 2 / 4) := by
  rw [exp_endpoint_ratio_eq_cosh_sq]
  convert cosh_sq_le_exp_sq ((u - v) / 2) using 1
  ring_nf

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Kantorovich's integral inequality on a probability space.  This form is
useful independently of the exponential specialization below. -/
theorem integral_mul_integral_inv_le_kantorovich
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEMeasurable f μ)
    {m M : ℝ} (hm : 0 < m)
    (hbound : ∀ᵐ ω ∂μ, m ≤ f ω ∧ f ω ≤ M) :
    (∫ ω, f ω ∂μ) * (∫ ω, (f ω)⁻¹ ∂μ) ≤
      (M + m) ^ 2 / (4 * m * M) := by
  have hM : 0 < M := by
    obtain ⟨ω, hω⟩ := hbound.exists
    exact hm.trans_le (hω.1.trans hω.2)
  have hfInt : Integrable f μ := by
    refine Integrable.mono' (integrable_const M) hf.aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    change |f ω| ≤ M
    rw [abs_of_pos (hm.trans_le hω.1)]
    exact hω.2
  have hinvMeas : AEMeasurable (fun ω ↦ (f ω)⁻¹) μ := hf.inv
  have hinvInt : Integrable (fun ω ↦ (f ω)⁻¹) μ := by
    refine Integrable.mono' (integrable_const m⁻¹)
      hinvMeas.aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    have hfpos : 0 < f ω := hm.trans_le hω.1
    change |(f ω)⁻¹| ≤ m⁻¹
    rw [abs_of_pos (inv_pos.mpr hfpos)]
    exact (inv_le_inv₀ hfpos hm).2 hω.1
  have hpoint : ∀ᵐ ω ∂μ,
      f ω + m * M * (f ω)⁻¹ ≤ M + m :=
    hbound.mono fun ω hω ↦ kantorovich_pointwise hm hω.1 hω.2
  have hsum : (∫ ω, f ω ∂μ) +
      m * M * (∫ ω, (f ω)⁻¹ ∂μ) ≤ M + m := by
    have hint := integral_mono_ae
      (hfInt.add (hinvInt.const_mul (m * M)))
      (integrable_const (M + m)) hpoint
    change (∫ ω, f ω + m * M * (f ω)⁻¹ ∂μ) ≤
      ∫ _ : Ω, M + m ∂μ at hint
    rw [integral_add hfInt (hinvInt.const_mul (m * M)),
      integral_const_mul] at hint
    simpa [integral_const, probReal_univ] using hint
  have hfNonneg : 0 ≤ ∫ ω, f ω ∂μ :=
    integral_nonneg_of_ae
      (hbound.mono fun _ hω ↦ (hm.trans_le hω.1).le)
  have hinvNonneg : 0 ≤ ∫ ω, (f ω)⁻¹ ∂μ :=
    integral_nonneg_of_ae
      (hbound.mono fun _ hω ↦ (inv_pos.mpr (hm.trans_le hω.1)).le)
  have hcoef : 0 < m * M := mul_pos hm hM
  have hsumNonneg : 0 ≤ (∫ ω, f ω ∂μ) +
      m * M * (∫ ω, (f ω)⁻¹ ∂μ) := by positivity
  have hupperNonneg : 0 ≤ M + m := by positivity
  have hsq : ((∫ ω, f ω ∂μ) +
      m * M * (∫ ω, (f ω)⁻¹ ∂μ)) ^ 2 ≤ (M + m) ^ 2 := by
    nlinarith
  have hamgm : 4 * (m * M) *
      ((∫ ω, f ω ∂μ) * (∫ ω, (f ω)⁻¹ ∂μ)) ≤
      ((∫ ω, f ω ∂μ) +
        m * M * (∫ ω, (f ω)⁻¹ ∂μ)) ^ 2 := by
    nlinarith [sq_nonneg ((∫ ω, f ω ∂μ) -
      m * M * (∫ ω, (f ω)⁻¹ ∂μ))]
  rw [le_div_iff₀ (by positivity : 0 < 4 * m * M)]
  nlinarith

/-- Symmetric exponential moments of a random variable supported in `[a,b]`
obey the sharp interval-width estimate needed below. -/
theorem integral_exp_mul_integral_exp_neg_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {a b : ℝ} (hXrange : ∀ᵐ ω ∂μ, a ≤ X ω ∧ X ω ≤ b)
    (t : ℝ) :
    (∫ ω, Real.exp (t * X ω) ∂μ) *
        (∫ ω, Real.exp (-t * X ω) ∂μ) ≤
      Real.exp ((b - a) ^ 2 * t ^ 2 / 4) := by
  have hexpMeas : AEMeasurable (fun ω ↦ Real.exp (t * X ω)) μ :=
    (hX.const_mul t).exp
  by_cases ht : 0 ≤ t
  · have hexpRange : ∀ᵐ ω ∂μ,
        Real.exp (t * a) ≤ Real.exp (t * X ω) ∧
          Real.exp (t * X ω) ≤ Real.exp (t * b) := by
      filter_upwards [hXrange] with ω hω
      exact ⟨Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hω.1 ht),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 ht)⟩
    have hkant := integral_mul_integral_inv_le_kantorovich μ hexpMeas
      (Real.exp_pos (t * a)) hexpRange
    calc
      (∫ ω, Real.exp (t * X ω) ∂μ) *
          (∫ ω, Real.exp (-t * X ω) ∂μ) =
          (∫ ω, Real.exp (t * X ω) ∂μ) *
            (∫ ω, (Real.exp (t * X ω))⁻¹ ∂μ) := by
              congr 2 with ω
              rw [← Real.exp_neg]
              congr 1
              ring
      _ ≤ (Real.exp (t * b) + Real.exp (t * a)) ^ 2 /
          (4 * Real.exp (t * a) * Real.exp (t * b)) := hkant
      _ ≤ Real.exp ((t * b - t * a) ^ 2 / 4) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          exp_endpoint_ratio_le (t * b) (t * a)
      _ = Real.exp ((b - a) ^ 2 * t ^ 2 / 4) := by
        congr 1
        ring
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hexpRange : ∀ᵐ ω ∂μ,
        Real.exp (t * b) ≤ Real.exp (t * X ω) ∧
          Real.exp (t * X ω) ≤ Real.exp (t * a) := by
      filter_upwards [hXrange] with ω hω
      exact ⟨Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hω.2 ht'),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω.1 ht')⟩
    have hkant := integral_mul_integral_inv_le_kantorovich μ hexpMeas
      (Real.exp_pos (t * b)) hexpRange
    calc
      (∫ ω, Real.exp (t * X ω) ∂μ) *
          (∫ ω, Real.exp (-t * X ω) ∂μ) =
          (∫ ω, Real.exp (t * X ω) ∂μ) *
            (∫ ω, (Real.exp (t * X ω))⁻¹ ∂μ) := by
              congr 2 with ω
              rw [← Real.exp_neg]
              congr 1
              ring
      _ ≤ (Real.exp (t * a) + Real.exp (t * b)) ^ 2 /
          (4 * Real.exp (t * b) * Real.exp (t * a)) := hkant
      _ ≤ Real.exp ((t * a - t * b) ^ 2 / 4) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          exp_endpoint_ratio_le (t * a) (t * b)
      _ = Real.exp ((b - a) ^ 2 * t ^ 2 / 4) := by
        congr 1
        ring

/-- Exponentiating a bounded random variable gives an integrable function. -/
theorem integrable_exp_mul_of_ae_mem_Icc
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {a b : ℝ} (hXrange : ∀ᵐ ω ∂μ, a ≤ X ω ∧ X ω ≤ b)
    (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  by_cases ht : 0 ≤ t
  · refine Integrable.mono' (integrable_const (Real.exp (t * b)))
      (hX.const_mul t).exp.aestronglyMeasurable ?_
    filter_upwards [hXrange] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2 ht)
  · have ht' : t ≤ 0 := le_of_not_ge ht
    refine Integrable.mono' (integrable_const (Real.exp (t * a)))
      (hX.const_mul t).exp.aestronglyMeasurable ?_
    filter_upwards [hXrange] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω.1 ht')

/-- Probability-space form of the bounded interval-support log-Laplace
defect estimate. -/
theorem log_integral_exp_add_log_integral_exp_neg_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {a b : ℝ} (hXrange : ∀ᵐ ω ∂μ, a ≤ X ω ∧ X ω ≤ b)
    (t : ℝ) :
    Real.log (∫ ω, Real.exp (t * X ω) ∂μ) +
        Real.log (∫ ω, Real.exp (-t * X ω) ∂μ) ≤
      (b - a) ^ 2 * t ^ 2 / 4 := by
  have hIntPos : 0 < ∫ ω, Real.exp (t * X ω) ∂μ :=
    integral_exp_pos (integrable_exp_mul_of_ae_mem_Icc μ hX hXrange t)
  have hNegIntPos : 0 < ∫ ω, Real.exp (-t * X ω) ∂μ := by
    convert integral_exp_pos
      (integrable_exp_mul_of_ae_mem_Icc μ hX hXrange (-t)) using 1
  have hprod := integral_exp_mul_integral_exp_neg_le μ hX hXrange t
  calc
    Real.log (∫ ω, Real.exp (t * X ω) ∂μ) +
        Real.log (∫ ω, Real.exp (-t * X ω) ∂μ) =
        Real.log ((∫ ω, Real.exp (t * X ω) ∂μ) *
          (∫ ω, Real.exp (-t * X ω) ∂μ)) := by
            rw [Real.log_mul hIntPos.ne' hNegIntPos.ne']
    _ ≤ Real.log (Real.exp ((b - a) ^ 2 * t ^ 2 / 4)) := by
      exact Real.strictMonoOn_log.monotoneOn
        (Set.mem_Ioi.mpr (mul_pos hIntPos hNegIntPos))
        (Set.mem_Ioi.mpr (Real.exp_pos _)) hprod
    _ = (b - a) ^ 2 * t ^ 2 / 4 := Real.log_exp _

section FiniteMeasure

variable [Nonempty Ω]

/-- The symmetric log-Laplace defect of a finite measure, expressed using
Mathlib's normalized average integral. -/
noncomputable def symmetricLogLaplaceDefect
    (ν : FiniteMeasure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  Real.log (⨍ ω, Real.exp (t * X ω) ∂(ν : Measure Ω)) +
    Real.log (⨍ ω, Real.exp (-t * X ω) ∂(ν : Measure Ω))

/-- A finite nonzero measure supported in `[a,b]` has symmetric log-Laplace
defect at most `(b-a)²t²/4`. -/
theorem symmetricLogLaplaceDefect_le
    (ν : FiniteMeasure Ω) (hν : ν ≠ 0)
    {X : Ω → ℝ} (hX : Measurable X)
    {a b : ℝ} (hXrange : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (t : ℝ) :
    symmetricLogLaplaceDefect ν X t ≤ (b - a) ^ 2 * t ^ 2 / 4 := by
  rw [symmetricLogLaplaceDefect,
    ν.average_eq_integral_normalize hν,
    ν.average_eq_integral_normalize hν]
  exact log_integral_exp_add_log_integral_exp_neg_le
    (ν.normalize : Measure Ω) hX.aemeasurable
      (Filter.Eventually.of_forall hXrange) t

/-- Width-parameter form of the interval-support estimate.  This is the
statement used in the positive-definiteness partition proof. -/
theorem symmetricLogLaplaceDefect_le_of_width
    (ν : FiniteMeasure Ω) (hν : ν ≠ 0)
    {X : Ω → ℝ} (hX : Measurable X)
    {a b δ : ℝ} (hXrange : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hab : a ≤ b) (hwidth : b - a ≤ δ)
    (t : ℝ) :
    symmetricLogLaplaceDefect ν X t ≤ δ ^ 2 * t ^ 2 / 4 := by
  refine (symmetricLogLaplaceDefect_le ν hν hX hXrange t).trans ?_
  have hsquares : (b - a) ^ 2 ≤ δ ^ 2 := by nlinarith
  gcongr

end FiniteMeasure

end
end Nakano.Analysis
