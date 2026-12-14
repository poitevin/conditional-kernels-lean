import ConditionalKernelsNondividing.FairBitNondefinableAnchor
import ConditionalKernelsNondividing.ConstantExponentFibers

/-! Exact weighted laws of the native ratios for the nondefinable anchor. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem fairBitWeightedFactor_map {Z : Type*} [MeasurableSpace Z]
    (w : Bool → ℝ≥0∞) (g : Bool → Z) :
    ((μ.prod fairBitMeasure).withDensity (w ∘ Prod.snd)).map (g ∘ Prod.snd) =
      ((1 / 2 : ℝ≥0∞) * w false) • Measure.dirac (g false) +
        ((1 / 2 : ℝ≥0∞) * w true) • Measure.dirac (g true) := by
  apply Measure.ext
  intro s hs
  have hg : Measurable (g ∘ (Prod.snd : Ω × Bool → Bool)) :=
    (measurable_of_countable g).comp measurable_snd
  have hpre := hg hs
  have hw := ((measurable_of_countable w).comp measurable_snd).indicator hpre
  rw [Measure.map_apply hg hs,
    withDensity_apply _ hpre, ← lintegral_indicator hpre,
    lintegral_prod _ hw.aemeasurable]
  simp only [fairBitMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
  by_cases h₀ : g false ∈ s <;> by_cases h₁ : g true ∈ s <;>
    simp [Function.comp_def, h₀, h₁, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ hs, smul_eq_mul]

variable (t : ℝ) (ht : 1 ≤ t)

local notation "P" => fairBitFactorExponent (constantNakanoExponent Ω t ht)

theorem fairBitBadAnchor_weight_eq :
    anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1 =
      (μ.prod fairBitMeasure).withDensity
        ((fun b => ENNReal.ofReal |1 + fairBitReal b| ^ t) ∘ Prod.snd) := by
  apply withDensity_congr_ae
  filter_upwards [fairBitBadAnchor_ae μ (P)] with x hx
  change ENNReal.ofReal |(fairBitBadAnchor μ (P)).1 x| ^ t = _
  rw [hx]
  rfl

theorem fairBitBadAnchor_ratio_ae (flip : Bool) :
    (fun x => (fairBitVector μ (P) flip).1 x / (fairBitBadAnchor μ (P)).1 x)
      =ᵐ[anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1]
        ((fun b => (if flip then 1 - fairBitReal b else fairBitReal b) /
          (1 + fairBitReal b)) ∘ Prod.snd) := by
  apply (withDensity_absolutelyContinuous (μ.prod fairBitMeasure)
    (variablePower (P) (fairBitBadAnchor μ (P)).1)).ae_eq
  filter_upwards [fairBitVector_ae μ (P) flip, fairBitBadAnchor_ae μ (P)] with x hx ha
  exact congrArg₂ (fun r a : ℝ => r / a) hx ha

theorem fairBitBadAnchor_ratio_law (flip : Bool) :
    (anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1).map
        (fun x => (fairBitVector μ (P) flip).1 x / (fairBitBadAnchor μ (P)).1 x) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (if flip then (1 : ℝ) else 0) +
        ((1 / 2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ t) •
          Measure.dirac (if flip then (0 : ℝ) else 1 / 2) := by
  rw [Measure.map_congr (fairBitBadAnchor_ratio_ae μ t ht flip), fairBitBadAnchor_weight_eq]
  simpa only [fairBitReal, Bool.false_eq_true, ↓reduceIte, add_zero, abs_one,
    ENNReal.ofReal_one, ENNReal.one_rpow, mul_one, sub_zero, div_one,
    show (1 : ℝ) + 1 = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, sub_self, ite_div, zero_div] using
    fairBitWeightedFactor_map μ (fun b => ENNReal.ofReal |1 + fairBitReal b| ^ t)
      (fun b => (if flip then 1 - fairBitReal b else fairBitReal b) / (1 + fairBitReal b))

theorem fairBitBadAnchor_ratio_laws_ne :
    (anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1).map
        (fun x => (fairBitVector μ (P) false).1 x / (fairBitBadAnchor μ (P)).1 x) ≠
      (anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1).map
        (fun x => (fairBitVector μ (P) true).1 x / (fairBitBadAnchor μ (P)).1 x) := by
  intro h
  have he := congrArg (fun ν : Measure ℝ => ν {(1 / 2 : ℝ)}) h
  rw [fairBitBadAnchor_ratio_law, fairBitBadAnchor_ratio_law] at he
  norm_num [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply] at he

instance fairBitBadAnchor_weight_finite :
    IsFiniteMeasure (anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1) :=
  isFiniteMeasure_anchorMeasure (fairBitBadAnchor μ (P)).property

theorem fairBitBadAnchor_trivial_kernels_ne :
    ¬ (conditionalKernel ⊥
        (anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1)
        (fun x => (fairBitVector μ (P) false).1 x / (fairBitBadAnchor μ (P)).1 x)
      =ᵐ[anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1]
        conditionalKernel ⊥
          (anchorMeasure (μ.prod fairBitMeasure) (P) (fairBitBadAnchor μ (P)).1)
          (fun x => (fairBitVector μ (P) true).1 x / (fairBitBadAnchor μ (P)).1 x)) := by
  intro h
  apply fairBitBadAnchor_ratio_laws_ne μ t ht
  have hf := (fairBitVector μ (P) false).1.measurable.div (fairBitBadAnchor μ (P)).1.measurable
  have hg := (fairBitVector μ (P) true).1.measurable.div (fairBitBadAnchor μ (P)).1.measurable
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs]
  have h₀ := setLIntegral_conditionalKernel (μ := anchorMeasure (μ.prod fairBitMeasure) (P)
    (fairBitBadAnchor μ (P)).1) (m := ⊥) bot_le hf.aemeasurable
    (c := univ) MeasurableSet.univ hs
  have h₁ := setLIntegral_conditionalKernel (μ := anchorMeasure (μ.prod fairBitMeasure) (P)
    (fairBitBadAnchor μ (P)).1) (m := ⊥) bot_le hg.aemeasurable
    (c := univ) MeasurableSet.univ hs
  simp only [Measure.restrict_univ, univ_inter] at h₀ h₁
  exact h₀.symm.trans ((lintegral_congr_ae (h.mono fun x hx =>
    congrArg (fun ν : Measure ℝ => ν s) hx)).trans h₁)

end
end ConditionalKernelsNondividing
