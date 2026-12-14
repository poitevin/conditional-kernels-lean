import ConditionalKernelsNondividing.KernelTests
import Nakano.Analysis.FiniteModular

/-! Extended modular reconstruction in a concrete measure-space presentation. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k : ℕ}

/-- The finite weight of an anchor, given by the variable-power density
already used for the Nakano modular. -/
def anchorMeasure (μ : @Measure Ω mΩ) (p a : Ω → ℝ) : @Measure Ω mΩ :=
  μ.withDensity (variablePower p a)

theorem anchorMeasure_univ_eq_modular (μ : @Measure Ω mΩ) (p a : Ω → ℝ) :
    anchorMeasure μ p a univ = modular μ p a := by
  rw [anchorMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

theorem isFiniteMeasure_anchorMeasure {μ : @Measure Ω mΩ} {p a : Ω → ℝ}
    (ha : modular μ p a < ∞) : IsFiniteMeasure (anchorMeasure μ p a) :=
  ⟨by rwa [anchorMeasure_univ_eq_modular]⟩

/-- The coordinatewise ratios by the anchor. Division by zero extends them
by zero off the support of a nonnegative anchor. -/
def normalizeTuple (a : Ω → ℝ) (u : Ω → Fin n → ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  u ω i / a ω

theorem measurable_normalizeTuple {a : Ω → ℝ} {u : Ω → Fin n → ℝ}
    (ha : @Measurable Ω ℝ mΩ _ a) (hu : @Measurable Ω (Fin n → ℝ) mΩ _ u) :
    @Measurable Ω (Fin n → ℝ) mΩ _ (normalizeTuple a u) := by
  exact measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp hu).div ha

/-- The concrete form of the extended modular reconstruction formula. Only
the trace of the exponent, the parameter ratios, and the part of the test
event on the anchor support must be measurable in the conditioning algebra.
The complement contributes the same test at the zero tuple. -/
theorem setLIntegral_modular_reconstruction
    {μ : @Measure Ω mΩ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {p a : Ω → ℝ} (hp : @Measurable Ω ℝ mΩ _ p) (hp1 : ∀ ω, 1 ≤ p ω)
    (ha : @Measurable Ω ℝ mΩ _ a) (ha0 : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    [IsFiniteMeasure (anchorMeasure μ p a)]
    {u : Ω → Fin n → ℝ} (hu : @Measurable Ω (Fin n → ℝ) mΩ _ u)
    (hu0 : ∀ᵐ ω ∂μ, a ω = 0 → u ω = 0) (b : Ω → Fin k → ℝ)
    (hp' : @Measurable Ω ℝ m _ ({ω | 0 < a ω}.indicator p))
    (hb' : @Measurable Ω (Fin k → ℝ) m _ (normalizeTuple a b))
    {φ : (Fin n → ℝ) × ℝ × (Fin k → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hφscale : ∀ (z : Fin n → ℝ) (q : ℝ) (y : Fin k → ℝ) {t : ℝ}, 0 < t →
      φ (t • z, q, t • y) = ENNReal.ofReal t ^ q * φ (z, q, y))
    {c : Set Ω} (hc : @MeasurableSet Ω mΩ c)
    (hce : MeasurableSet[m] (c ∩ {ω | 0 < a ω})) :
    (∫⁻ ω in c, φ (u ω, p ω, b ω) ∂μ) =
      (∫⁻ ω in c ∩ {ω | 0 < a ω},
        ∫⁻ z, φ (z, p ω, normalizeTuple a b ω)
          ∂(conditionalKernel m (anchorMeasure μ p a) (normalizeTuple a u) ω)
        ∂(anchorMeasure μ p a)) +
      ∫⁻ ω in c \ {ω | 0 < a ω}, φ (0, p ω, b ω) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let e : Set Ω := {ω | 0 < a ω}
  have he : MeasurableSet e := measurableSet_lt measurable_const ha
  let ν := anchorMeasure μ p a
  let f := normalizeTuple a u
  let K := conditionalKernel m ν f
  have hf : Measurable f := measurable_normalizeTuple ha hu
  let F : Ω × (Fin n → ℝ) → ℝ≥0∞ :=
    fun t => φ (t.2, e.indicator p t.1, normalizeTuple a b t.1)
  have hF : @Measurable _ ℝ≥0∞ (m.prod inferInstance) _ F := by
    letI : MeasurableSpace Ω := m
    exact hφ.comp (measurable_snd.prodMk
      ((hp'.comp measurable_fst).prodMk (hb'.comp measurable_fst)))
  have hdiag : Measurable (fun ω => F (ω, f ω)) :=
    hF.comp ((measurable_id'' hm).prodMk hf)
  have hscale {l : ℕ} (v : Ω → Fin l → ℝ) {ω : Ω} (hω : ω ∈ e) :
      a ω • normalizeTuple a v ω = v ω := by
    funext i
    have hpos : 0 < a ω := hω
    change a ω * (v ω i / a ω) = v ω i
    rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  rw [← lintegral_inter_add_diff _ c he]
  congr 1
  · calc
      _ = ∫⁻ ω in c ∩ e, variablePower p a ω * F (ω, f ω) ∂μ := by
        apply setLIntegral_congr_fun (hc.inter he)
        intro ω hω
        have hpos : 0 < a ω := hω.2
        simpa only [hscale u hω.2, hscale b hω.2, variablePower, abs_of_pos hpos,
          F, Set.indicator_of_mem hω.2] using
          hφscale (normalizeTuple a u ω) (p ω) (normalizeTuple a b ω) hpos
      _ = ∫⁻ ω in c ∩ e, F (ω, f ω) ∂ν :=
        (setLIntegral_withDensity_eq_setLIntegral_mul μ
          (variablePower_measurable hp ha hp1) hdiag (hc.inter he)).symm
      _ = ∫⁻ ω in c ∩ e, ∫⁻ z, F (ω, z) ∂(K ω) ∂ν :=
        (setLIntegral_conditionalKernel_test (μ := ν) (f := f) hm hf.aemeasurable hF hce).symm
      _ = _ := by
        apply setLIntegral_congr_fun (hc.inter he)
        intro ω hω
        change (∫⁻ z, F (ω, z) ∂(K ω)) =
          ∫⁻ z, φ (z, p ω, normalizeTuple a b ω) ∂(K ω)
        simp only [F, Set.indicator_of_mem hω.2]
  · apply setLIntegral_congr_fun_ae (hc.diff he)
    filter_upwards [ha0, hu0] with ω hnonneg hsupp
    intro hω
    have haω : a ω = 0 := le_antisymm (le_of_not_gt hω.2) hnonneg
    change φ (u ω, p ω, b ω) = φ (0, p ω, b ω)
    rw [hsupp haω]

/-- Equal kernels on one covering anchor give equal extended integrals of
every modularly homogeneous test, including tests with a contribution
outside that anchor. -/
theorem setLIntegral_eq_of_anchoredKernels_ae_eq
    {μ : @Measure Ω mΩ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {p a : Ω → ℝ} (hp : @Measurable Ω ℝ mΩ _ p) (hp1 : ∀ ω, 1 ≤ p ω)
    (ha : @Measurable Ω ℝ mΩ _ a) (ha0 : ∀ᵐ ω ∂μ, 0 ≤ a ω)
    [IsFiniteMeasure (anchorMeasure μ p a)]
    {u v : Ω → Fin n → ℝ} (hu : @Measurable Ω (Fin n → ℝ) mΩ _ u)
    (hv : @Measurable Ω (Fin n → ℝ) mΩ _ v)
    (hu0 : ∀ᵐ ω ∂μ, a ω = 0 → u ω = 0) (hv0 : ∀ᵐ ω ∂μ, a ω = 0 → v ω = 0)
    (hLaw : conditionalKernel m (anchorMeasure μ p a) (normalizeTuple a u) =ᵐ[anchorMeasure μ p a]
      conditionalKernel m (anchorMeasure μ p a) (normalizeTuple a v))
    (b : Ω → Fin k → ℝ)
    (hp' : @Measurable Ω ℝ m _ ({ω | 0 < a ω}.indicator p))
    (hb' : @Measurable Ω (Fin k → ℝ) m _ (normalizeTuple a b))
    {φ : (Fin n → ℝ) × ℝ × (Fin k → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hφscale : ∀ (z : Fin n → ℝ) (q : ℝ) (y : Fin k → ℝ) {t : ℝ}, 0 < t →
      φ (t • z, q, t • y) = ENNReal.ofReal t ^ q * φ (z, q, y))
    {c : Set Ω} (hc : @MeasurableSet Ω mΩ c)
    (hce : MeasurableSet[m] (c ∩ {ω | 0 < a ω})) :
    (∫⁻ ω in c, φ (u ω, p ω, b ω) ∂μ) = ∫⁻ ω in c, φ (v ω, p ω, b ω) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  rw [setLIntegral_modular_reconstruction hm hp hp1 ha ha0 hu hu0 b hp' hb' hφ hφscale hc hce,
    setLIntegral_modular_reconstruction hm hp hp1 ha ha0 hv hv0 b hp' hb' hφ hφscale hc hce]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hLaw] with ω hω
  rw [hω]

end

end ConditionalKernelsNondividing
