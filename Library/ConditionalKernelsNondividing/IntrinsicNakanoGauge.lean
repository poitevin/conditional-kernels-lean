import ConditionalKernelsNondividing.IntrinsicNakanoModular
import ConditionalKernelsNondividing.IntrinsicScalarOperations
import Nakano.Analysis.LuxemburgNorm

/-! The LITERAL intrinsic Luxemburg infimum agrees with the existing
native Nakano norm. Both the scalar rescaling and modular agreement are
derived; no norm/isometry hypothesis is supplied. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞)

/-- Exactly the positive scales with intrinsic modular(f/c)<=1. -/
def intrinsicAdmissibleScales (f p : IntrinsicRationalScalar C ⊥ ⊤) : Set ℝ :=
  {c | 0 < c ∧ intrinsicNakanoModular μ e hzero hone mass
    (intrinsicScalarSmul μ e hzero hone c⁻¹ f) p ≤ 1}

/-- The intrinsic Luxemburg gauge is its stated infimum of admissible
positive scales; it is NOT defined as the pullback of a native norm. -/
def intrinsicLuxemburgGauge (f p : IntrinsicRationalScalar C ⊥ ⊤) : ℝ :=
  sInf (intrinsicAdmissibleScales μ e hzero hone mass f p)

variable (hmass : ∀ c, mass c = MeasureAlgebra.mass μ (e c))
  (p : IntrinsicRationalScalar C ⊥ ⊤) (P : Exponent Ω)
  (hP : (intrinsicScalarRepresentation μ e hzero hone p : Ω → ℝ) =ᵐ[μ] P)

include hmass hP in
/-- Equality of the ACTUAL admissible scale sets, using only derived
scalar rescaling and the proved intrinsic/native modular identity. -/
theorem intrinsicAdmissibleScales_eq (f : IntrinsicNakanoSpace μ e hzero hone mass p) :
    intrinsicAdmissibleScales μ e hzero hone mass f.1 p =
      P.admissibleScales μ (intrinsicNakanoSpaceEquiv μ e hzero hone mass hmass p P hP f) := by
  ext c
  change (0 < c ∧ intrinsicNakanoModular μ e hzero hone mass
      (intrinsicScalarSmul μ e hzero hone c⁻¹ f.1) p ≤ 1) ↔
    (0 < c ∧ P.modular μ (c⁻¹ • intrinsicScalarRepresentation μ e hzero hone f.1) ≤ 1)
  rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP,
    intrinsicScalarSmul_rep μ e hzero hone]

include hmass hP in
/-- Exact agreement of the manuscript's intrinsic Luxemburg formula
with the EXISTING native Nakano norm, for every intrinsic finite vector. -/
theorem intrinsicLuxemburgGauge_eq_norm (f : IntrinsicNakanoSpace μ e hzero hone mass p) :
    intrinsicLuxemburgGauge μ e hzero hone mass f.1 p =
      ‖intrinsicNakanoSpaceEquiv μ e hzero hone mass hmass p P hP f‖ := by
  rw [Exponent.Space.norm_eq_luxemburgGauge]
  change sInf (intrinsicAdmissibleScales μ e hzero hone mass f.1 p) =
    sInf (P.admissibleScales μ (intrinsicNakanoSpaceEquiv μ e hzero hone mass hmass p P hP f))
  exact congrArg sInf (intrinsicAdmissibleScales_eq μ e hzero hone mass hmass p P hP f)

include hmass hP in
theorem intrinsicLuxemburgGauge_nonneg (f : IntrinsicNakanoSpace μ e hzero hone mass p) :
    0 ≤ intrinsicLuxemburgGauge μ e hzero hone mass f.1 p := by
  rw [intrinsicLuxemburgGauge_eq_norm μ e hzero hone mass hmass p P hP]
  exact norm_nonneg _

include hmass hP in
theorem intrinsicAdmissibleScales_nonempty (f : IntrinsicNakanoSpace μ e hzero hone mass p) :
    (intrinsicAdmissibleScales μ e hzero hone mass f.1 p).Nonempty := by
  rw [intrinsicAdmissibleScales_eq μ e hzero hone mass hmass p P hP]
  exact P.admissibleScales_nonempty μ _

end
end ConditionalKernelsNondividing
