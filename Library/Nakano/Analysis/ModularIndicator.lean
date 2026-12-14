import Nakano.Analysis.Atomless
import Nakano.Analysis.FiniteModular
import Nakano.Analysis.LuxemburgLattice

/-!
# Modular indicator components

This file specializes the atomless prescribed-mass theorem to the modular
density of a finite variable-exponent vector.  Indicator restriction is
defined at the `AEEqFun` level, its modular is identified with a measure with
density, and complementary indicator components with arbitrary prescribed
modular weights are constructed without choosing a noncanonical
representative of the a.e. class.
-/

open scoped ENNReal
open MeasureTheory Set

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
@[simp]
theorem variablePower_indicator (p u : Ω → ℝ) (hp : ∀ ω, 0 < p ω)
    {s : Set Ω} (ω : Ω) :
    variablePower p (s.indicator u) ω = s.indicator (variablePower p u) ω := by
  by_cases hω : ω ∈ s
  · simp only [variablePower, Set.indicator_of_mem hω]
  · simp only [variablePower, Set.indicator_of_notMem hω,
      abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (hp ω)]

/-- The measurable a.e.-class obtained by restricting a representative to a
measurable set. -/
def aeIndicator {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (s.indicator (f : Ω → ℝ))
    ((f.measurable.indicator hs).aestronglyMeasurable)

@[simp]
theorem aeIndicator_coeFn {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    (aeIndicator s hs f : Ω → ℝ) =ᵐ[μ] s.indicator (f : Ω → ℝ) :=
  AEEqFun.coeFn_mk _ _

theorem aeIndicator_add_compl {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    aeIndicator s hs f + aeIndicator sᶜ hs.compl f = f := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_add (aeIndicator s hs f)
      (aeIndicator sᶜ hs.compl f),
    aeIndicator_coeFn s hs f, aeIndicator_coeFn sᶜ hs.compl f] with ω hadd hsω hscω
  rw [hadd]
  change (aeIndicator s hs f) ω + (aeIndicator sᶜ hs.compl f) ω = f ω
  rw [hsω, hscω]
  by_cases hω : ω ∈ s <;> simp [hω]

theorem aeIndicator_nonneg {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) {f : Ω →ₘ[μ] ℝ} (hf : 0 ≤ f) :
    0 ≤ aeIndicator s hs f := by
  rw [← AEEqFun.coeFn_le] at hf ⊢
  have hzero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
  filter_upwards [hf, hzero,
    aeIndicator_coeFn s hs f] with ω hfω hzero hsω
  have hfω' : 0 ≤ f ω := by
    rw [hzero] at hfω
    simpa only [Pi.zero_apply] using hfω
  rw [hzero, hsω, Pi.zero_apply]
  by_cases hω : ω ∈ s <;> simp [hω, hfω']

theorem aeIndicator_le {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) {f : Ω →ₘ[μ] ℝ} (hf : 0 ≤ f) :
    aeIndicator s hs f ≤ f := by
  rw [← AEEqFun.coeFn_le] at hf ⊢
  have hzero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
  filter_upwards [hf, hzero, aeIndicator_coeFn s hs f] with ω hfω hzeroω hsω
  have hfω' : 0 ≤ f ω := by
    rw [hzeroω] at hfω
    simpa only [Pi.zero_apply] using hfω
  rw [hsω]
  by_cases hω : ω ∈ s <;> simp [hω, hfω']

/-- Complementary indicator parts are disjoint in the Banach-lattice sense,
even when the original function is signed. -/
theorem aeIndicator_abs_inf_abs_compl {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    |aeIndicator s hs f| ⊓ |aeIndicator sᶜ hs.compl f| = 0 := by
  apply AEEqFun.ext
  have hzero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
  filter_upwards [AEEqFun.coeFn_inf |aeIndicator s hs f|
      |aeIndicator sᶜ hs.compl f|,
    AEEqFun.coeFn_abs (aeIndicator s hs f),
    AEEqFun.coeFn_abs (aeIndicator sᶜ hs.compl f),
    aeIndicator_coeFn s hs f, aeIndicator_coeFn sᶜ hs.compl f,
    hzero] with ω hinf habs habsc hsω hscω hzero
  rw [hinf, habs, habsc, hsω, hscω, hzero]
  change min |s.indicator (f : Ω → ℝ) ω|
      |sᶜ.indicator (f : Ω → ℝ) ω| = 0
  by_cases hω : ω ∈ s <;> simp [hω]

/-- Restricting `|f|` to a measurable set introduces no more component-order
defect relative to `f` than the global positivity defect `|f| - f`. -/
theorem aeIndicator_abs_componentOrder_le {μ : Measure Ω}
    (s : Set Ω) (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    |aeIndicator s hs |f| - (aeIndicator s hs |f| ⊓ f)| ≤ |(|f| - f)| := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs
      (aeIndicator s hs |f| - (aeIndicator s hs |f| ⊓ f)),
    AEEqFun.coeFn_sub (aeIndicator s hs |f|) (aeIndicator s hs |f| ⊓ f),
    AEEqFun.coeFn_inf (aeIndicator s hs |f|) f,
    aeIndicator_coeFn s hs |f|,
    AEEqFun.coeFn_abs f,
    AEEqFun.coeFn_abs (|f| - f),
    AEEqFun.coeFn_sub |f| f] with ω habs hsub hinf hind hfabs hrabs hrsub
  rw [habs, hsub, Pi.sub_apply, hinf, hind, hrabs, hrsub, Pi.sub_apply]
  by_cases hω : ω ∈ s
  · by_cases hf : 0 ≤ f ω
    · simp only [Set.indicator_of_mem hω]
      rw [hfabs, abs_of_nonneg hf]
      simp
    · have hf' : f ω ≤ 0 := le_of_not_ge hf
      simp only [Set.indicator_of_mem hω]
      rw [hfabs, abs_of_nonpos hf', min_eq_right (by linarith)]
  · by_cases hf : 0 ≤ f ω
    · simp only [Set.indicator_of_notMem hω]
      rw [hfabs, abs_of_nonneg hf]
      simp [hf]
    · have hf' : f ω ≤ 0 := le_of_not_ge hf
      simp only [Set.indicator_of_notMem hω]
      rw [hfabs, abs_of_nonpos hf', min_eq_right hf']
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- Restricting `|f|` to a measurable set introduces no more component-
disjointness defect relative to `f` than the global positivity defect. -/
theorem aeIndicator_abs_componentDisjointness_le {μ : Measure Ω}
    (s : Set Ω) (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    |aeIndicator s hs |f| ⊓ (f - aeIndicator s hs |f|)| ≤ |(|f| - f)| := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs
      (aeIndicator s hs |f| ⊓ (f - aeIndicator s hs |f|)),
    AEEqFun.coeFn_inf (aeIndicator s hs |f|)
      (f - aeIndicator s hs |f|),
    AEEqFun.coeFn_sub f (aeIndicator s hs |f|),
    aeIndicator_coeFn s hs |f|,
    AEEqFun.coeFn_abs f,
    AEEqFun.coeFn_abs (|f| - f),
    AEEqFun.coeFn_sub |f| f] with ω habs hinf hsub hind hfabs hrabs hrsub
  rw [habs, hinf, hsub, Pi.sub_apply, hind, hrabs, hrsub, Pi.sub_apply]
  by_cases hω : ω ∈ s
  · by_cases hf : 0 ≤ f ω
    · simp only [Set.indicator_of_mem hω]
      rw [hfabs, abs_of_nonneg hf]
      simp
      exact hf
    · have hf' : f ω ≤ 0 := le_of_not_ge hf
      simp only [Set.indicator_of_mem hω]
      rw [hfabs, abs_of_nonpos hf', min_eq_right (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · by_cases hf : 0 ≤ f ω
    · simp only [Set.indicator_of_notMem hω]
      rw [hfabs, abs_of_nonneg hf]
      simp [hf]
    · have hf' : f ω ≤ 0 := le_of_not_ge hf
      simp only [Set.indicator_of_notMem hω]
      rw [hfabs, abs_of_nonpos hf', sub_zero, min_eq_right hf',
        abs_of_nonpos hf', abs_of_nonneg (by linarith)]
      linarith

namespace Exponent

/-- The modular of an indicator part is the measure of the indicator set for
the density given by the original modular integrand. -/
theorem modular_indicatorPart (p : Exponent Ω) {μ : Measure Ω} (s : Set Ω)
    (hs : MeasurableSet s) (f : Ω →ₘ[μ] ℝ) :
    p.modular μ (aeIndicator s hs f) =
      (μ.withDensity (variablePower p f)) s := by
  unfold Exponent.modular Nakano.Analysis.modular
  calc
    (∫⁻ ω, variablePower p (aeIndicator s hs f) ω ∂μ) =
        ∫⁻ ω, variablePower p (s.indicator (f : Ω → ℝ)) ω ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [aeIndicator_coeFn s hs f] with ω hω
      unfold variablePower
      rw [hω]
    _ = ∫⁻ ω, s.indicator (variablePower p f) ω ∂μ := by
      apply lintegral_congr
      intro ω
      exact variablePower_indicator p f
        (fun x ↦ zero_lt_one.trans_le (p.one_le x)) ω
    _ = ∫⁻ ω in s, variablePower p f ω ∂μ := lintegral_indicator hs _
    _ = (μ.withDensity (variablePower p f)) s := (withDensity_apply _ hs).symm

theorem memFinite_aeIndicator (p : Exponent Ω) {μ : Measure Ω}
    {f : Ω →ₘ[μ] ℝ} (hf : p.MemFinite μ f) (s : Set Ω)
    (hs : MeasurableSet s) :
    p.MemFinite μ (aeIndicator s hs f) := by
  rw [MemFinite, p.modular_indicatorPart s hs f]
  calc
    (μ.withDensity (variablePower p f)) s ≤
        (μ.withDensity (variablePower p f)) Set.univ :=
      measure_mono (subset_univ s)
    _ = p.modular μ f := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rfl
    _ < ⊤ := hf

/-- Restriction to a measurable indicator set, as an element of the
finite-modular space. -/
def Space.indicatorPart (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) : p.Space μ :=
  ⟨aeIndicator s hs f, p.memFinite_aeIndicator f.property s hs⟩

@[simp]
theorem Space.coe_indicatorPart (p : Exponent Ω) {μ : Measure Ω}
    (f : p.Space μ) (s : Set Ω) (hs : MeasurableSet s) :
    (Space.indicatorPart p f s hs : Ω →ₘ[μ] ℝ) = aeIndicator s hs f :=
  rfl

theorem Space.indicatorPart_add_compl (p : Exponent Ω) {μ : Measure Ω}
    (f : p.Space μ) (s : Set Ω) (hs : MeasurableSet s) :
    Space.indicatorPart p f s hs + Space.indicatorPart p f sᶜ hs.compl = f := by
  apply Subtype.ext
  exact aeIndicator_add_compl s hs (f : Ω →ₘ[μ] ℝ)

theorem Space.indicatorPart_nonneg (p : Exponent Ω) {μ : Measure Ω}
    {f : p.Space μ} (hf : (0 : Ω →ₘ[μ] ℝ) ≤ f) (s : Set Ω)
    (hs : MeasurableSet s) :
    (0 : Ω →ₘ[μ] ℝ) ≤ Space.indicatorPart p f s hs :=
  aeIndicator_nonneg s hs hf

theorem Space.indicatorPart_le (p : Exponent Ω) {μ : Measure Ω}
    {f : p.Space μ} (hf : (0 : Ω →ₘ[μ] ℝ) ≤ f) (s : Set Ω)
    (hs : MeasurableSet s) :
    (Space.indicatorPart p f s hs : Ω →ₘ[μ] ℝ) ≤ f :=
  aeIndicator_le s hs hf

/-- The component-order defect of an indicator part of `|f|` is bounded by
the positivity defect of `f`. -/
theorem Space.norm_indicatorPart_abs_componentOrder_le
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) :
    ‖Space.indicatorPart p |f| s hs -
        (Space.indicatorPart p |f| s hs ⊓ f)‖ ≤ ‖|f| - f‖ := by
  let y : p.Space μ := Space.indicatorPart p |f| s hs
  change ‖y - (y ⊓ f)‖ ≤ ‖|f| - f‖
  apply norm_le_norm_of_abs_le_abs
  change |y.1 - (y.1 ⊓ f.1)| ≤ |(|f.1| - f.1)|
  change |aeIndicator s hs |f.1| - (aeIndicator s hs |f.1| ⊓ f.1)| ≤
    |(|f.1| - f.1)|
  exact aeIndicator_abs_componentOrder_le s hs f.1

/-- The component-disjointness defect of an indicator part of `|f|` is
bounded by the positivity defect of `f`. -/
theorem Space.norm_indicatorPart_abs_componentDisjointness_le
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) :
    ‖Space.indicatorPart p |f| s hs ⊓
        (f - Space.indicatorPart p |f| s hs)‖ ≤ ‖|f| - f‖ := by
  let y : p.Space μ := Space.indicatorPart p |f| s hs
  change ‖y ⊓ (f - y)‖ ≤ ‖|f| - f‖
  apply norm_le_norm_of_abs_le_abs
  change |y.1 ⊓ (f.1 - y.1)| ≤ |(|f.1| - f.1)|
  change |aeIndicator s hs |f.1| ⊓ (f.1 - aeIndicator s hs |f.1|)| ≤
    |(|f.1| - f.1)|
  exact aeIndicator_abs_componentDisjointness_le s hs f.1

/-- Complementary indicator parts of `|f|` have lattice infimum zero. -/
theorem Space.indicatorPart_abs_inf_compl_eq_zero
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) :
    Space.indicatorPart p |f| s hs ⊓
      Space.indicatorPart p |f| sᶜ hs.compl = 0 := by
  apply Subtype.ext
  change aeIndicator s hs |f.1| ⊓ aeIndicator sᶜ hs.compl |f.1| = 0
  apply AEEqFun.ext
  have hzero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
  filter_upwards [AEEqFun.coeFn_inf (aeIndicator s hs |f.1|)
      (aeIndicator sᶜ hs.compl |f.1|),
    aeIndicator_coeFn s hs |f.1|,
    aeIndicator_coeFn sᶜ hs.compl |f.1|,
    AEEqFun.coeFn_abs f.1, hzero] with ω hinf hy hz hfabs hzero
  rw [hinf, hy, hz, hzero]
  have hnonneg : 0 ≤ (|f.1| : Ω →ₘ[μ] ℝ) ω := by
    rw [hfabs]
    positivity
  by_cases hω : ω ∈ s <;> simp [hω, hnonneg]

/-- Indicator restriction of `|f|` does not increase the finite-modular
norm. -/
theorem Space.norm_indicatorPart_abs_le
    (p : Exponent Ω) {μ : Measure Ω} (f : p.Space μ)
    (s : Set Ω) (hs : MeasurableSet s) :
    ‖Space.indicatorPart p |f| s hs‖ ≤ ‖f‖ := by
  apply norm_le_norm_of_abs_le_abs
  change |(Space.indicatorPart p |f| s hs).1| ≤ |f.1|
  change |(aeIndicator s hs |f.1|)| ≤ |f.1|
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (aeIndicator s hs |f.1|),
    aeIndicator_coeFn s hs |f.1|,
    AEEqFun.coeFn_abs f.1] with ω hyabs hy hfabs
  rw [hyabs, hy]
  by_cases hω : ω ∈ s
  · simp only [Set.indicator_of_mem hω]
    rw [hfabs]
    simp
  · simp only [Set.indicator_of_notMem hω, abs_zero]
    rw [hfabs]
    positivity

/-- A finite-modular vector over an atomless finite base splits into
indicator components having any prescribed pair of complementary modular
weights. -/
theorem exists_indicatorPart_modular_split (p : Exponent Ω) {μ : Measure Ω}
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ) (f : p.Space μ)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ∃ s : Set Ω, ∃ hs : MeasurableSet s,
      Space.indicatorPart p f s hs + Space.indicatorPart p f sᶜ hs.compl = f ∧
      (p.modular μ (Space.indicatorPart p f s hs)).toReal =
        τ * (p.modular μ f).toReal ∧
      (p.modular μ (Space.indicatorPart p f sᶜ hs.compl)).toReal =
        (1 - τ) * (p.modular μ f).toReal := by
  let density : Ω → ENNReal := variablePower p f
  have hdensity : Measurable density :=
    variablePower_measurable p.measurable_toFun
      (f : Ω →ₘ[μ] ℝ).measurable p.one_le
  let ν : Measure Ω := μ.withDensity density
  have hνatomless : IsAtomlessMeasure ν := hμ.withDensity hdensity
  have hνuniv : ν.real Set.univ = (p.modular μ f).toReal := by
    rw [show ν = μ.withDensity density from rfl,
      show density = variablePower p f from rfl,
      measureReal_def, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    rfl
  have hνfin : ν Set.univ ≠ ⊤ := by
    rw [show ν = μ.withDensity density from rfl,
      show density = variablePower p f from rfl,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact ne_of_lt f.property
  have htarget0 : 0 ≤ τ * ν.real Set.univ := mul_nonneg hτ0 measureReal_nonneg
  have htargetle : τ * ν.real Set.univ ≤ ν.real Set.univ := by
    nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
  obtain ⟨s, hs, _hsuniv, hsmass⟩ :=
    hνatomless.exists_subset_measureReal_eq MeasurableSet.univ hνfin
      htarget0 htargetle
  refine ⟨s, hs, Space.indicatorPart_add_compl p f s hs, ?_, ?_⟩
  · change (p.modular μ (aeIndicator s hs (f : Ω →ₘ[μ] ℝ))).toReal = _
    rw [p.modular_indicatorPart, show μ.withDensity (variablePower p f) = ν from rfl,
      show (ν s).toReal = ν.real s from rfl, hsmass, hνuniv]
  · change (p.modular μ (aeIndicator sᶜ hs.compl (f : Ω →ₘ[μ] ℝ))).toReal = _
    rw [p.modular_indicatorPart, show μ.withDensity (variablePower p f) = ν from rfl]
    have hcomp : ν.real sᶜ = ν.real Set.univ - ν.real s := by
      simpa only [diff_eq, univ_inter] using
        (measureReal_diff (s₁ := Set.univ) (s₂ := s) (subset_univ s) hs hνfin)
    rw [show (ν sᶜ).toReal = ν.real sᶜ from rfl, hcomp, hsmass, hνuniv]
    ring

end Exponent

end
end Nakano.Analysis
