import ConditionalKernelsNondividing.KernelChange
import ConditionalKernelsNondividing.Reconstruction

/-! Compatible weights and the change-of-anchor law on a common support. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis
open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} {p a a' : Ω → ℝ}

/-- A positive anchor gives the same null sets as the underlying measure on
its support. Apply this to the ambient measure restricted to that support. -/
theorem absolutelyContinuous_anchorMeasure
    (hp : @Measurable Ω ℝ mΩ _ p) (ha : @Measurable Ω ℝ mΩ _ a)
    (hp1 : ∀ ω, 1 ≤ p ω) (ha_pos : ∀ᵐ ω ∂μ, 0 < a ω) :
    μ ≪ anchorMeasure μ p a := by
  apply withDensity_absolutelyContinuous' (variablePower_measurable hp ha hp1).aemeasurable
  filter_upwards [ha_pos] with ω hω
  rw [variablePower, abs_of_pos hω]
  exact (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hω)
    (zero_le_one.trans (hp1 ω))).ne'

/-- On the common support, the new anchor measure is the old one
reweighted by the variable power of the ratio of the anchors. -/
theorem anchorMeasure_change (hp : @Measurable Ω ℝ mΩ _ p)
    (ha : @Measurable Ω ℝ mΩ _ a) (ha' : @Measurable Ω ℝ mΩ _ a')
    (hp1 : ∀ ω, 1 ≤ p ω)
    (ha_pos : ∀ᵐ ω ∂μ, 0 < a ω) (ha'_pos : ∀ᵐ ω ∂μ, 0 < a' ω) :
    anchorMeasure μ p a' =
      (anchorMeasure μ p a).withDensity (variablePower p (fun ω => a' ω / a ω)) := by
  unfold anchorMeasure
  rw [← withDensity_mul μ (variablePower_measurable hp ha hp1)
    (variablePower_measurable hp (ha'.div ha) hp1)]
  apply withDensity_congr_ae
  filter_upwards [ha_pos, ha'_pos] with ω hω hω'
  have hratio : 0 < a' ω / a ω := div_pos hω' hω
  have hmul : a ω * (a' ω / a ω) = a' ω := by
    rw [mul_comm, div_mul_cancel₀ _ hω.ne']
  simp only [Pi.mul_apply, variablePower, abs_of_pos hω, abs_of_pos hω', abs_of_pos hratio]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans (hp1 ω)),
    ← ENNReal.ofReal_mul hω.le, hmul]

/-- The conditional law after changing anchors is the pointwise pushforward
under division by the ratio of the anchors. The underlying measure can be
the restriction to any common support of the two anchors. -/
theorem conditionalKernel_changeAnchor_ae
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hp : @Measurable Ω ℝ m _ p) (hratio : @Measurable Ω ℝ m _ (fun ω => a' ω / a ω))
    (ha : @Measurable Ω ℝ mΩ _ a) (ha' : @Measurable Ω ℝ mΩ _ a')
    (hp1 : ∀ ω, 1 ≤ p ω)
    (ha_pos : ∀ᵐ ω ∂μ, 0 < a ω) (ha'_pos : ∀ᵐ ω ∂μ, 0 < a' ω)
    [IsFiniteMeasure (anchorMeasure μ p a)] [IsFiniteMeasure (anchorMeasure μ p a')]
    {n : ℕ} {u : Ω → Fin n → ℝ} (hu : @Measurable Ω (Fin n → ℝ) mΩ _ u) :
    conditionalKernel m (anchorMeasure μ p a') (normalizeTuple a' u) =ᵐ[anchorMeasure μ p a']
      fun ω => (conditionalKernel m (anchorMeasure μ p a) (normalizeTuple a u) ω).map
        (fun z i => z i / (a' ω / a ω)) := by
  letI : MeasurableSpace Ω := mΩ
  let ν := anchorMeasure μ p a
  let ν' := anchorMeasure μ p a'
  let t : Ω → ℝ := fun ω => a' ω / a ω
  let w := variablePower p t
  let f := normalizeTuple a u
  let g : Ω × (Fin n → ℝ) → (Fin n → ℝ) := fun x i => x.2 i / t x.1
  have hf : Measurable f := measurable_normalizeTuple ha hu
  have hw : @Measurable Ω ℝ≥0∞ m _ w := by
    letI : MeasurableSpace Ω := m
    exact variablePower_measurable hp hratio hp1
  have hg : @Measurable _ (Fin n → ℝ) (m.prod inferInstance) _ g := by
    letI : MeasurableSpace Ω := m
    exact measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_snd).div (hratio.comp measurable_fst)
  have hν' : ν' = ν.withDensity w :=
    anchorMeasure_change (hp.mono hm le_rfl) ha ha' hp1 ha_pos ha'_pos
  have hrescale : (fun ω => g (ω, f ω)) =ᵐ[ν'] normalizeTuple a' u := by
    apply (withDensity_absolutelyContinuous μ (variablePower p a')).ae_eq
    filter_upwards [ha_pos] with ω hω
    funext i
    change u ω i / a ω / (a' ω / a ω) = u ω i / a' ω
    rw [div_div, mul_comm (a ω), div_mul_cancel₀ _ hω.ne']
  have hchange (ρ : Measure Ω) [IsFiniteMeasure ρ] (hρ : ρ = ν.withDensity w) :
      conditionalKernel m ρ (fun ω => g (ω, f ω)) =ᵐ[ρ]
        fun ω => (conditionalKernel m ν f ω).map (fun z => g (ω, z)) := by
    subst ρ
    exact conditionalKernel_withDensity_map_ae hm hf hw hg
  have h := hchange ν' hν'
  rw [conditionalKernel_congr_ae hrescale] at h
  exact h

end ConditionalKernelsNondividing
