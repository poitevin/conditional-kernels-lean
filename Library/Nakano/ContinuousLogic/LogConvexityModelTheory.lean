import Nakano.Analysis.LogConvexity
import Nakano.ContinuousLogic.WindowPinningModelTheory
import Nakano.ContinuousLogic.LogConvexityTheory

/-!
# Canonical satisfaction of logarithmic convexity

The extended modular inequality in `Nakano.Analysis.LogConvexity` descends to
the finite real modular.  Truncation from below preserves convexity, so the
canonical logarithmic-convexity target is exactly zero for every vector.  In
particular, the syntactic positivity and threshold guards require no separate
stability estimate in the canonical model.
-/

open scoped ENNReal NNReal
open MeasureTheory

namespace Nakano.Analysis.Exponent

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hölder log-convexity for the finite real modular. -/
theorem realModular_geometric_scale_le
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {left middle right weight : ℝ}
    (hleft : 0 < left) (hmiddle : 0 < middle) (hright : 0 < right)
    (hweight0 : 0 < weight) (hweight1 : weight < 1)
    (hrelation : Real.log middle =
      weight * Real.log left + (1 - weight) * Real.log right) :
    p.realModular μ (middle • f) ≤
      p.realModular μ (left • f) ^ weight *
        p.realModular μ (right • f) ^ (1 - weight) := by
  have hraw := p.modular_geometric_scale_le μ (f : Ω →ₘ[μ] ℝ)
    hleft hmiddle hright hweight0 hweight1 hrelation
  have hmiddleTop : p.modular μ (middle • f) ≠ ∞ :=
    ne_of_lt (middle • f).property
  have hleftTop : p.modular μ (left • f) ≠ ∞ :=
    ne_of_lt (left • f).property
  have hrightTop : p.modular μ (right • f) ≠ ∞ :=
    ne_of_lt (right • f).property
  have hrhsTop : p.modular μ (left • f) ^ weight *
      p.modular μ (right • f) ^ (1 - weight) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hweight0.le hleftTop)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hweight1.le) hrightTop)
  have hreal := (ENNReal.toReal_le_toReal hmiddleTop hrhsTop).2 hraw
  simpa [Exponent.realModular, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow] using hreal

/-- The truncated logarithm of the real modular is convex along
logarithmically interpolated positive scales. -/
theorem log_max_realModular_geometric_scale_le
    (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ)
    {left middle right delta weight : ℝ}
    (hleft : 0 < left) (hmiddle : 0 < middle) (hright : 0 < right)
    (hdelta : 0 < delta) (hweight0 : 0 < weight) (hweight1 : weight < 1)
    (hrelation : Real.log middle =
      weight * Real.log left + (1 - weight) * Real.log right) :
    Real.log (max (p.realModular μ (middle • f)) delta) ≤
      weight * Real.log (max (p.realModular μ (left • f)) delta) +
        (1 - weight) *
          Real.log (max (p.realModular μ (right • f)) delta) := by
  exact Nakano.Analysis.log_max_geometric_le
    (p.realModular_nonneg μ (left • f))
    (p.realModular_nonneg μ (right • f)) hdelta hweight0 hweight1
    (p.realModular_geometric_scale_le μ f hleft hmiddle hright
      hweight0 hweight1 hrelation)

end
end Nakano.Analysis.Exponent

namespace Nakano.ContinuousLogic.NakanoTheory

noncomputable section

open _root_.ContinuousLogic

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp]
theorem standard_logConvexityScaledTerm_val
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N) (i : Fin 3)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (logConvexityContext parameters n)) :
    ((logConvexityScaledTerm parameters scales ambient i).realize
        (standardNakanoStructure parameters p μ hparameters).toPrestructure
        assignment).1 =
      (((scales.scale i).value : ℚ) : ℝ) • (assignment 0).1 := by
  rfl

/-- Every raw logarithmic-convexity target in a canonical Nakano structure
vanishes exactly, independently of its syntactic guards. -/
theorem standard_rawLogConvexityTargetValue_eq_zero
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p)
    (weight : InteriorDyadicWeight)
    (scales : LogConvexityScaleTriple weight) {n N : BallRadius}
    (ambient : LogConvexityAmbientBounds scales n N)
    (delta : PositiveRational)
    (assignment :
      (standardNakanoStructure parameters p μ hparameters).toPrestructure.Assignment
        (logConvexityContext parameters n)) :
    rawLogConvexityTargetValue parameters weight scales ambient delta
      (standardNakanoStructure parameters p μ hparameters).toPrestructure
      assignment = 0 := by
  let x : p.Space μ := (assignment 0).1
  have hweight0 : 0 < (weight.1.value : ℝ) := by
    exact_mod_cast weight.2.1
  have hweight1 : (weight.1.value : ℝ) < 1 := by
    exact_mod_cast weight.2.2
  have hleft : 0 < (scales.left.value : ℝ) := scales.left.realValue_pos
  have hmiddle : 0 < (scales.middle.value : ℝ) := scales.middle.realValue_pos
  have hright : 0 < (scales.right.value : ℝ) := scales.right.realValue_pos
  have hconvex := p.log_max_realModular_geometric_scale_le μ x
    hleft hmiddle hright delta.realValue_pos hweight0 hweight1
      scales.logarithmicRelation
  unfold rawLogConvexityTargetValue rawLogConvexityProfileValue
  simp only [standard_rawModularValue, standard_logConvexityScaledTerm_val,
    LogConvexityScaleTriple.scale, Matrix.cons_val_zero, Matrix.cons_val_one]
  change max
    ((Real.log (max (p.realModular μ ((scales.middle.value : ℝ) • x))
          (delta.value : ℝ)) -
        Real.log (max (p.realModular μ x) (delta.value : ℝ))) -
      (weight.1.value : ℝ) *
        (Real.log (max (p.realModular μ ((scales.left.value : ℝ) • x))
            (delta.value : ℝ)) -
          Real.log (max (p.realModular μ x) (delta.value : ℝ))) -
      (1 - (weight.1.value : ℝ)) *
        (Real.log (max (p.realModular μ ((scales.right.value : ℝ) • x))
            (delta.value : ℝ)) -
          Real.log (max (p.realModular μ x) (delta.value : ℝ)))) 0 = 0
  rw [max_eq_right]
  linarith

/-- Any positive schedule is sound for canonical models because the exact
target already vanishes.  Reusing the requested target tolerance gives the
simplest explicit schedule. -/
def standardLogConvexityGuardSchedule : LogConvexityGuardSchedule :=
  fun _weight _scales _n _N _delta rho ↦ rho

/-- Every canonical Nakano structure models all scheduled logarithmic-
convexity clauses under the explicit standard schedule. -/
theorem standard_models_logConvexityTheory
    (parameters : LanguageParameters) (p : Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) :
    Theory.Models
      (logConvexityTheory parameters standardLogConvexityGuardSchedule)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  intro condition hcondition
  rcases hcondition with ⟨code, rfl⟩
  cases code with
  | atTolerance weight scales n N ambient delta rho =>
      rw [LogConvexityAxiom.condition_satisfiedBy_iff]
      intro assignment _hguard
      rw [standard_rawLogConvexityTargetValue_eq_zero]
      exact rho.realValue_pos.le

/-- The canonical finite atomless Nakano structure models the scheduled core
through window pinning and logarithmic convexity. -/
theorem standard_models_sigmaNakanoScheduledLogConvexityCore
    (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval)
    (p : Analysis.Exponent Ω) (μ : Measure Ω)
    [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper)) :
    Theory.Models
      (sigmaNakanoScheduledLogConvexityCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters)
        (standardLuxemburgGuardSchedule parameters)
        standardFragmentationGuardSchedule
        standardLogConvexityGuardSchedule)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure := by
  rw [models_sigmaNakanoScheduledLogConvexityCore_iff]
  exact ⟨standard_models_sigmaNakanoScheduledWindowPinningCore parameters
      interval p μ hμ hparameters hinterval hessential,
    standard_models_logConvexityTheory parameters p μ hparameters⟩

end
end Nakano.ContinuousLogic.NakanoTheory
