import Nakano.Analysis.EssentialRange
import Nakano.Analysis.LocalizedScaling
import Nakano.ContinuousLogic.FragmentationModelTheory
import Nakano.ContinuousLogic.WindowPinningTheory

/-!
# Canonical satisfaction of window pinning

An essential-range point in a rational window supplies a positive-measure
exponent slice.  Normalizing its characteristic function gives an exact
positive norm-one witness, and support-local modular scaling makes every
tested window defect vanish.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real modular satisfies the two-sided scaling window when the exponent
bounds hold only where the vector is nonzero. -/
theorem realModular_scaling_on_support
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {r s c : ℝ} (hc0 : 0 < c)
    (hrp : ∀ᵐ ω ∂μ, (f : Ω → ℝ) ω ≠ 0 → r ≤ p ω)
    (hps : ∀ᵐ ω ∂μ, (f : Ω → ℝ) ω ≠ 0 → p ω ≤ s) :
    min (c ^ r) (c ^ s) * p.realModular μ f ≤
        p.realModular μ (c • f) ∧
      p.realModular μ (c • f) ≤
        max (c ^ r) (c ^ s) * p.realModular μ f := by
  have hmodScaled : p.modular μ ((c • f : p.Space μ) : Ω →ₘ[μ] ℝ) =
      Nakano.Analysis.modular μ p (c • (f : Ω → ℝ)) := by
    unfold Exponent.modular
    exact Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul c (f : Ω →ₘ[μ] ℝ))
  have hscaled : Nakano.Analysis.modular μ p (c • (f : Ω → ℝ)) ≠ ∞ := by
    rw [← Nakano.Analysis.modular_congr_ae (ae_eq_refl p)
      (AEEqFun.coeFn_smul c (f : Ω →ₘ[μ] ℝ))]
    exact ne_of_lt (c • f).property
  rcases le_total c 1 with hc1 | hc1
  · have hraw := Nakano.Analysis.modular_scaling_of_le_one_on_support μ p
      (f : Ω → ℝ) hc0 hc1
        (ae_of_all μ fun ω ↦ zero_lt_one.trans_le (p.one_le ω)) hrp hps
    have hleft : ENNReal.ofReal c ^ s * Nakano.Analysis.modular μ p f ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr hc0) ENNReal.ofReal_ne_top)
        (ne_of_lt f.property)
    have hright : ENNReal.ofReal c ^ r * Nakano.Analysis.modular μ p f ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr hc0) ENNReal.ofReal_ne_top)
        (ne_of_lt f.property)
    have hlower := (ENNReal.toReal_le_toReal hleft hscaled).2 hraw.1
    have hupper := (ENNReal.toReal_le_toReal hscaled hright).2 hraw.2
    constructor
    · calc
        min (c ^ r) (c ^ s) * p.realModular μ f ≤
            c ^ s * p.realModular μ f :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (p.realModular_nonneg μ f)
        _ ≤ p.realModular μ (c • f) := by
          unfold Exponent.realModular
          rw [hmodScaled]
          simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal hc0.le] using hlower
    · calc
        p.realModular μ (c • f) ≤ c ^ r * p.realModular μ f := by
          unfold Exponent.realModular
          rw [hmodScaled]
          simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal hc0.le] using hupper
        _ ≤ max (c ^ r) (c ^ s) * p.realModular μ f :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (p.realModular_nonneg μ f)
  · have hraw := Nakano.Analysis.modular_scaling_of_one_le_on_support μ p
      (f : Ω → ℝ) hc1
        (ae_of_all μ fun ω ↦ zero_lt_one.trans_le (p.one_le ω)) hrp hps
    have hleft : ENNReal.ofReal c ^ r * Nakano.Analysis.modular μ p f ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr hc0) ENNReal.ofReal_ne_top)
        (ne_of_lt f.property)
    have hright : ENNReal.ofReal c ^ s * Nakano.Analysis.modular μ p f ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg'
        (ENNReal.ofReal_pos.mpr hc0) ENNReal.ofReal_ne_top)
        (ne_of_lt f.property)
    have hlower := (ENNReal.toReal_le_toReal hleft hscaled).2 hraw.1
    have hupper := (ENNReal.toReal_le_toReal hscaled hright).2 hraw.2
    constructor
    · calc
        min (c ^ r) (c ^ s) * p.realModular μ f ≤
            c ^ r * p.realModular μ f :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (p.realModular_nonneg μ f)
        _ ≤ p.realModular μ (c • f) := by
          unfold Exponent.realModular
          rw [hmodScaled]
          simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal hc0.le] using hlower
    · calc
        p.realModular μ (c • f) ≤ c ^ s * p.realModular μ f := by
          unfold Exponent.realModular
          rw [hmodScaled]
          simpa [Exponent.modular, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal hc0.le] using hupper
        _ ≤ max (c ^ r) (c ^ s) * p.realModular μ f :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (p.realModular_nonneg μ f)

end
end Nakano.Analysis.Exponent

namespace Nakano.ContinuousLogic.NakanoTheory

noncomputable section

open _root_.ContinuousLogic

variable {Ω : Type*} [MeasurableSpace Ω]

theorem standard_rawPinningScaleDefectValue_eq_zero
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    (window : PinningInterval interval) {N : BallRadius} {extraCount : ℕ}
    (tests : WindowTestFamily N extraCount) (i : Fin (extraCount + 1))
    (x : p.Space μ)
    (hlower : ∀ᵐ ω ∂μ,
      ((x : p.Space μ) : Ω → ℝ) ω ≠ 0 → (window.lower : ℝ) ≤ p ω)
    (hupper : ∀ᵐ ω ∂μ,
      ((x : p.Space μ) : Ω → ℝ) ω ≠ 0 → p ω ≤ (window.upper : ℝ))
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (pinningContext parameters))
    (hassignment : (assignment 0).1 = x) :
    rawPinningScaleDefectValue parameters window tests i
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment = 0 := by
  have hscale := p.realModular_scaling_on_support μ x
    (c := ((tests.scale i).value : ℝ))
    (r := (window.lower : ℝ)) (s := (window.upper : ℝ))
    (by exact_mod_cast (tests.scale i).value_pos)
    hlower hupper
  have hscale' :
      pinningLower window (tests.scale i) * p.realModular μ x ≤
          p.realModular μ (((tests.scale i).value : ℝ) • x) ∧
        p.realModular μ (((tests.scale i).value : ℝ) • x) ≤
          pinningUpper window (tests.scale i) * p.realModular μ x := by
    simpa [pinningLower, pinningUpper] using hscale
  unfold rawPinningScaleDefectValue
  rw [standard_rawModularValue, standard_rawModularValue]
  rw [hassignment]
  have hscaledTerm :
      ((NakanoTerm.smul (tests.scale i).value 1 N
        (tests.forwardBound i) (pinningWholeTerm parameters)).realize
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment).1 = ((tests.scale i).value : ℝ) • x := by
    simp [NakanoTerm.smul, pinningWholeTerm, standardNakanoStructure,
      standardFunctionInterpretation, ballSmul, hassignment]
  rw [hscaledTerm]
  change max (pinningLower window (tests.scale i) * p.realModular μ x -
      p.realModular μ (((tests.scale i).value : ℝ) • x)) 0 +
    max (p.realModular μ (((tests.scale i).value : ℝ) • x) -
      pinningUpper window (tests.scale i) * p.realModular μ x) 0 = 0
  rw [max_eq_right (sub_nonpos.mpr hscale'.1),
    max_eq_right (sub_nonpos.mpr hscale'.2), zero_add]

/-- Every canonical Nakano structure whose exponent has the stated essential
range models the complete window-pinning family. -/
theorem standard_models_windowPinningTheory
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hparameters : parameters.Compatible p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper)) :
    Theory.Models (windowPinningTheory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atWindow window N extraCount tests =>
      rw [WindowPinningAxiom.condition_satisfiedBy_iff]
      intro eta heta
      obtain ⟨t, htLower, htUpper, hwindowLower, hwindowUpper⟩ := window.meets
      obtain ⟨s, hs, hspos, hsrange⟩ :=
        p.exists_positive_measure_exponent_between μ hessential
          (show t ∈ Set.Icc interval.lower interval.upper from ⟨htLower, htUpper⟩)
          hwindowLower hwindowUpper
      let x : p.Space μ := Analysis.Exponent.Space.normalizedIndicatorOne p μ s hs
      have hxNorm : ‖x‖ = 1 :=
        Analysis.Exponent.Space.norm_normalizedIndicatorOne p μ s hs hspos
      have hxNonneg : 0 ≤ x :=
        Analysis.Exponent.Space.normalizedIndicatorOne_nonneg p μ s hs
      have hsupport :=
        Analysis.Exponent.Space.normalizedIndicatorOne_supported p μ s hs
      have hlower : ∀ᵐ ω ∂μ,
          ((x : p.Space μ) : Ω → ℝ) ω ≠ 0 →
            (window.lower : ℝ) ≤ p ω :=
        hsupport.mono fun ω hω hne ↦ (hsrange ω (hω hne)).1.le
      have hupper : ∀ᵐ ω ∂μ,
          ((x : p.Space μ) : Ω → ℝ) ω ≠ 0 →
            p ω ≤ (window.upper : ℝ) :=
        hsupport.mono fun ω hω hne ↦ (hsrange ω (hω hne)).2.le
      let xBall : ClosedBall (p.Space μ) 1 := ⟨x, by simp [hxNorm]⟩
      let assignment :
          (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
            (pinningContext parameters) := fun _ ↦ xBall
      have hassignment : (assignment 0).1 = x := rfl
      have hwindow : rawPinningWindowValue parameters window tests
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment = 0 := by
        unfold rawPinningWindowValue
        calc
          Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ rawPinningScaleDefectValue parameters window tests i
                (standardNakanoStructure parameters p μ hparameters).toPrestructure
                assignment) =
              Finset.univ.sup' Finset.univ_nonempty (fun _i ↦ (0 : ℝ)) := by
            apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
            funext i
            exact standard_rawPinningScaleDefectValue_eq_zero parameters p μ
              hparameters window tests i x hlower hupper assignment hassignment
          _ = 0 := by simp
      refine ⟨assignment, ?_⟩
      rw [show rawPinningTargetValue parameters window tests
          (standardNakanoStructure parameters p μ hparameters).toPrestructure
          assignment = 0 by
        unfold rawPinningTargetValue
        rw [standard_rawNormValue,
          standard_fragmentationPositivityGuardTerm_val,
          standard_rawNormValue, hwindow]
        change ‖|x| - x‖ + |‖x‖ - 1| + 0 = 0
        rw [abs_of_nonneg hxNonneg, sub_self, norm_zero, hxNorm]
        norm_num]
      exact heta

/-- The canonical finite atomless Nakano structure models the scheduled
Orlicz and fragmentation core together with all window-pinning sentences. -/
theorem standard_models_sigmaNakanoScheduledWindowPinningCore
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper)) :
    Theory.Models
      (sigmaNakanoScheduledWindowPinningCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters)
        (standardLuxemburgGuardSchedule parameters)
        standardFragmentationGuardSchedule)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledWindowPinningCore_iff]
  exact ⟨standard_models_sigmaNakanoScheduledFragmentationCore parameters interval
      p μ hμ hparameters hinterval,
    standard_models_windowPinningTheory parameters interval p μ hparameters
      hessential⟩

end
end Nakano.ContinuousLogic.NakanoTheory
