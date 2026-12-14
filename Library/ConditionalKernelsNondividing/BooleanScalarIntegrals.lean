import ConditionalKernelsNondividing.BorelSubspaceScalar
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Measure-algebra identifications preserve every finite scalar joint
law and every positive Borel integral, including infinite values. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

namespace SigmaEventMorphism

/-- Actual mass preservation on event classes is the precise measure
compatibility needed for scalar integrals; it is not assumed of a general
Boolean map. -/
def PreservesMass (j : SigmaEventMorphism μ ν) : Prop :=
  ∀ e : MeasureAlgebra μ, MeasureAlgebra.mass ν (j e) = MeasureAlgebra.mass μ e

/-- All finite scalar joint laws agree under a mass-preserving Boolean
map and its CONSTRUCTED lift. No finite-measure hypothesis. -/
theorem scalarLift_jointLaw_eq (j : SigmaEventMorphism μ ν) (hmass : j.PreservesMass)
    {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ) :
    Measure.map (fun y i => j.scalarLift (F i) y) ν =
      Measure.map (fun ω i => F i ω) μ := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => (j.scalarLift (F i)).measurable) hs,
    Measure.map_apply (measurable_pi_iff.mpr fun i => (F i).measurable) hs]
  have hmap := j.scalarTuple_preimage_eq j.scalarLift j.scalarLift_transportsRatUpperCuts F hs
  calc
    ν ((fun y i => j.scalarLift (F i) y) ⁻¹' s) =
        MeasureAlgebra.mass ν (MeasureAlgebra.ofSet ν
          ((fun y i => j.scalarLift (F i) y) ⁻¹' s)
          ((measurable_pi_iff.mpr fun i => (j.scalarLift (F i)).measurable) hs)) :=
      (MeasureAlgebra.mass_ofSet ν _ _).symm
    _ = MeasureAlgebra.mass ν (j (MeasureAlgebra.ofSet μ ((fun ω i => F i ω) ⁻¹' s)
        ((measurable_pi_iff.mpr fun i => (F i).measurable) hs))) :=
      congrArg (MeasureAlgebra.mass ν) hmap.symm
    _ = MeasureAlgebra.mass μ (MeasureAlgebra.ofSet μ ((fun ω i => F i ω) ⁻¹' s)
        ((measurable_pi_iff.mpr fun i => (F i).measurable) hs)) := hmass _
    _ = μ ((fun ω i => F i ω) ⁻¹' s) := MeasureAlgebra.mass_ofSet μ _ _

/-- EVERY positive Borel integral is preserved, including value infinity.
Neither the measures nor the integral are assumed finite. -/
theorem scalarLift_lintegral_eq (j : SigmaEventMorphism μ ν) (hmass : j.PreservesMass)
    {n : ℕ} (F : Fin n → Ω →ₘ[μ] ℝ)
    (H : (Fin n → ℝ) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ y, H (fun i => j.scalarLift (F i) y) ∂ν) =
      ∫⁻ ω, H (fun i => F i ω) ∂μ := by
  have hsource := measurable_pi_iff.mpr fun i => (F i).measurable
  have htarget := measurable_pi_iff.mpr fun i => (j.scalarLift (F i)).measurable
  calc
    _ = ∫⁻ z, H z ∂(Measure.map (fun y i => j.scalarLift (F i) y) ν) :=
      (lintegral_map hH htarget).symm
    _ = ∫⁻ z, H z ∂(Measure.map (fun ω i => F i ω) μ) :=
      congrArg (fun m : Measure (Fin n → ℝ) => ∫⁻ z, H z ∂m) (j.scalarLift_jointLaw_eq hmass F)
    _ = _ := lintegral_map hH hsource

end SigmaEventMorphism

end
end ConditionalKernelsNondividing
