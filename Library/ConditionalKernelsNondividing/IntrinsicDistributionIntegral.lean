import NakanoFoundations.CutOperations
import ConditionalKernelsNondividing.IntrinsicRealCuts
import ConditionalKernelsNondividing.IntrinsicBorelIndependence
import Mathlib.MeasureTheory.Integral.Layercake

/-! The literal measure-algebra distribution integral agrees with the
positive integral of measurable representatives, INCLUDING infinity.
No finiteness, completeness or localizability assumption on the measure. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

export NakanoLattices (intrinsicPositiveIntegral lintegral_ofReal_eq_distribution)

variable {Ω C : Type*} [MeasurableSpace Ω] [PartialOrder C] (μ : Measure Ω)
  {zero one : C} (e : C ≃o MeasureAlgebra μ)
  (hzero : e zero = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e one = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞) (hmass : ∀ c, mass c = MeasureAlgebra.mass μ (e c))

include hmass in
/-- The ACTUAL intrinsic real-cut distribution integral equals the
ordinary positive integral of its constructed measurable representative.
Event-mass compatibility is the only measure compatibility assumption. -/
theorem intrinsicPositiveIntegral_eq_lintegral (f : IntrinsicRationalScalar C zero one) :
    intrinsicPositiveIntegral mass (intrinsicRealScalar μ e hzero hone f) =
      ∫⁻ ω, ENNReal.ofReal (intrinsicScalarRepresentation μ e hzero hone f ω) ∂μ := by
  rw [lintegral_ofReal_eq_distribution μ _
    (intrinsicScalarRepresentation μ e hzero hone f).measurable]
  apply lintegral_congr
  intro t
  change mass (intrinsicRealCut μ e hzero hone f t) = _
  rw [hmass, intrinsicRealCut, e.apply_symm_apply, MeasureAlgebra.mass_ofSet]
  rfl

include hmass in
/-- Representatives in DIFFERENT measure spaces have equal positive
integrals whenever both event representations preserve the SAME mass.
No scalar map, finiteness or equality of measure spaces is assumed. -/
theorem intrinsicRepresentatives_lintegral_eq
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hdzero : d zero = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hdone : d one = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (hdmass : ∀ c, mass c = MeasureAlgebra.mass ν (d c))
    (f : IntrinsicRationalScalar C zero one) :
    (∫⁻ ω, ENNReal.ofReal (intrinsicScalarRepresentation μ e hzero hone f ω) ∂μ) =
      ∫⁻ y, ENNReal.ofReal (intrinsicScalarRepresentation ν d hdzero hdone f y) ∂ν :=
  (intrinsicPositiveIntegral_eq_lintegral μ e hzero hone mass hmass f).symm.trans
    ((congrArg (intrinsicPositiveIntegral mass)
      (intrinsicRealScalar_independent μ e hzero hone ν d hdzero hdone f)).trans
        (intrinsicPositiveIntegral_eq_lintegral ν d hdzero hdone mass hdmass f))

end

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞) (hmass : ∀ c, mass c = MeasureAlgebra.mass μ (e c))

include hmass in
/-- Every finite Borel scalar integral has its literal pointwise value
in the given representation, including infinity. This supplies the
integral comparison for variable powers as well as bounded functions. -/
theorem intrinsicBorelPositiveIntegral_eq_lintegral {n : ℕ}
    (f : Fin n → IntrinsicRationalScalar C ⊥ ⊤)
    (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) :
    intrinsicPositiveIntegral mass
        (intrinsicRealScalar μ e hzero hone (intrinsicBorelApply μ e hzero hone f H hH)) =
      ∫⁻ ω, ENNReal.ofReal
        (H (fun i => intrinsicScalarRepresentation μ e hzero hone (f i) ω)) ∂μ := by
  rw [intrinsicPositiveIntegral_eq_lintegral μ e hzero hone mass hmass]
  have hR : intrinsicScalarRepresentation μ e hzero hone
      (intrinsicBorelApply μ e hzero hone f H hH) =
      scalarBorelApply (fun i => intrinsicScalarRepresentation μ e hzero hone (f i)) H hH :=
    (intrinsicScalarRepresentation μ e hzero hone).apply_symm_apply _
  rw [hR]
  apply lintegral_congr_ae
  exact (AEEqFun.coeFn_mk _ _).mono fun _ h => congrArg ENNReal.ofReal h

end
end ConditionalKernelsNondividing
