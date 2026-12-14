import Nakano.Analysis.ModularIndicator

/-!
# Essential ranges and normalized indicator vectors

This module packages the elementary measure-theoretic input used to localize
a Nakano vector to an exponent window.  The essential-range predicate is
stated directly by positive measure of every neighborhood, avoiding any
external model-theoretic or representation theorem.
-/

open scoped ENNReal
open MeasureTheory Set

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every neighborhood of each member of `K` has positive exponent-preimage
measure. -/
def HasEssentialRange (p : Exponent Ω) (μ : Measure Ω) (K : Set ℝ) : Prop :=
  ∀ t ∈ K, ∀ ε : ℝ, 0 < ε → 0 < μ (p ⁻¹' Metric.ball t ε)

/-- An essential-range point in an open interval produces a measurable
positive-measure set on which the exponent stays in that interval. -/
theorem exists_positive_measure_exponent_between
    (p : Exponent Ω) (μ : Measure Ω) {K : Set ℝ}
    (hessential : p.HasEssentialRange μ K) {t a b : ℝ}
    (ht : t ∈ K) (ha : a < t) (hb : t < b) :
    ∃ s : Set Ω, MeasurableSet s ∧ 0 < μ s ∧
      ∀ ω ∈ s, a < p ω ∧ p ω < b := by
  let ε : ℝ := min (t - a) (b - t)
  have hε : 0 < ε := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  let s : Set Ω := p ⁻¹' Metric.ball t ε
  have hs : MeasurableSet s :=
    measurableSet_ball.preimage p.measurable_toFun
  have hspos : 0 < μ s := hessential t ht ε hε
  refine ⟨s, hs, hspos, ?_⟩
  intro ω hω
  have hdist : dist (p ω) t < ε := hω
  rw [Real.dist_eq] at hdist
  have habs := abs_lt.mp hdist
  constructor
  · have hleft : -(t - a) < p ω - t :=
      lt_of_le_of_lt (neg_le_neg (min_le_left (t - a) (b - t))) habs.1
    linarith
  · have hright : p ω - t < b - t :=
      habs.2.trans_le (min_le_right (t - a) (b - t))
    linarith

@[simp]
theorem variablePower_one_ae (p : Exponent Ω) (μ : Measure Ω) :
    variablePower p ((1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 1 := by
  filter_upwards [AEEqFun.coeFn_one (α := Ω) (μ := μ) (β := ℝ)] with ω hω
  have hω' : ((1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 1 := by simpa using hω
  change variablePower p.toFun ((1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = (1 : ℝ≥0∞)
  simp [variablePower, hω']

theorem modular_aeIndicator_one (p : Exponent Ω) (μ : Measure Ω)
    (s : Set Ω) (hs : MeasurableSet s) :
    p.modular μ (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)) = μ s := by
  rw [p.modular_indicatorPart, withDensity_apply _ hs]
  calc
    (∫⁻ ω in s, variablePower p ((1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω ∂μ) =
        ∫⁻ _ω in s, (1 : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae (p.variablePower_one_ae μ))
    _ = μ s := setLIntegral_one s

theorem memFinite_aeIndicator_one (p : Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) :
    p.MemFinite μ (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)) := by
  rw [MemFinite, p.modular_aeIndicator_one μ s hs]
  exact measure_lt_top μ s

/-- The characteristic function of a measurable set as a finite-modular
Nakano vector. -/
def Space.indicatorOne (p : Exponent Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Set Ω) (hs : MeasurableSet s) : p.Space μ :=
  ⟨aeIndicator s hs (1 : Ω →ₘ[μ] ℝ),
    p.memFinite_aeIndicator_one μ s hs⟩

@[simp]
theorem modular_indicatorOne (p : Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) :
    p.modular μ (Space.indicatorOne p μ s hs) = μ s :=
  p.modular_aeIndicator_one μ s hs

theorem Space.indicatorOne_ne_zero (p : Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s)
    (hspos : 0 < μ s) : Space.indicatorOne p μ s hs ≠ 0 := by
  intro hzero
  have hmodzero : p.modular μ (Space.indicatorOne p μ s hs) = 0 := by
    rw [hzero]
    exact Exponent.Space.modular_zero p μ
  rw [p.modular_indicatorOne μ s hs] at hmodzero
  exact hspos.ne' hmodzero

/-- The norm-one normalization of a positive-measure characteristic
function. -/
def Space.normalizedIndicatorOne (p : Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) : p.Space μ :=
  ‖Space.indicatorOne p μ s hs‖⁻¹ • Space.indicatorOne p μ s hs

@[simp]
theorem Space.norm_normalizedIndicatorOne (p : Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s)
    (hspos : 0 < μ s) :
    ‖Space.normalizedIndicatorOne p μ s hs‖ = 1 := by
  rw [Space.normalizedIndicatorOne, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr
      (Space.indicatorOne_ne_zero p μ s hs hspos)))]
  exact inv_mul_cancel₀ (norm_pos_iff.mpr
    (Space.indicatorOne_ne_zero p μ s hs hspos)).ne'

theorem Space.normalizedIndicatorOne_nonneg (p : Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) :
    0 ≤ Space.normalizedIndicatorOne p μ s hs := by
  change (0 : Ω →ₘ[μ] ℝ) ≤
    (Space.normalizedIndicatorOne p μ s hs : p.Space μ).1
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_zero (α := Ω) (μ := μ) (β := ℝ),
    AEEqFun.coeFn_smul ‖Space.indicatorOne p μ s hs‖⁻¹
      (Space.indicatorOne p μ s hs : Ω →ₘ[μ] ℝ),
    aeIndicator_coeFn s hs (1 : Ω →ₘ[μ] ℝ),
    AEEqFun.coeFn_one (α := Ω) (μ := μ) (β := ℝ)] with ω hzero hsmul hind hone
  rw [hzero]
  change 0 ≤ ((Space.normalizedIndicatorOne p μ s hs : p.Space μ) : Ω → ℝ) ω
  rw [show ((Space.normalizedIndicatorOne p μ s hs : p.Space μ) : Ω → ℝ) ω =
      ‖Space.indicatorOne p μ s hs‖⁻¹ *
        (Space.indicatorOne p μ s hs : Ω → ℝ) ω by
      simpa [Space.normalizedIndicatorOne] using hsmul]
  change 0 ≤ ‖Space.indicatorOne p μ s hs‖⁻¹ *
    (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω
  rw [hind]
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω, hone]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
  · simp [hω]

theorem Space.normalizedIndicatorOne_supported
    (p : Exponent Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Set Ω) (hs : MeasurableSet s) :
    ∀ᵐ ω ∂μ,
      ((Space.normalizedIndicatorOne p μ s hs : p.Space μ) : Ω → ℝ) ω ≠ 0 →
        ω ∈ s := by
  filter_upwards [AEEqFun.coeFn_smul
      ‖Space.indicatorOne p μ s hs‖⁻¹
      (Space.indicatorOne p μ s hs : Ω →ₘ[μ] ℝ),
    aeIndicator_coeFn s hs (1 : Ω →ₘ[μ] ℝ)] with ω hsmul hind hne
  by_contra hω
  apply hne
  rw [show ((Space.normalizedIndicatorOne p μ s hs : p.Space μ) : Ω → ℝ) ω =
      ‖Space.indicatorOne p μ s hs‖⁻¹ *
        (Space.indicatorOne p μ s hs : Ω → ℝ) ω by
        simpa [Space.normalizedIndicatorOne] using hsmul]
  change ‖Space.indicatorOne p μ s hs‖⁻¹ *
    (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ω = 0
  rw [hind]
  simp [hω]

end
end Nakano.Analysis.Exponent
