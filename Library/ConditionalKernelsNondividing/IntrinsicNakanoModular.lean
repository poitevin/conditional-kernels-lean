import NakanoFoundations.VariablePower
import ConditionalKernelsNondividing.IntrinsicDistributionIntegral
import Nakano.Analysis.FiniteModular

/-! The intrinsic distribution-defined variable-power modular has its
ACTUAL native Nakano value in a given event representation. Its finite
domain is identified ONTO the existing native Nakano vector space. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set Nakano.Analysis
open scoped ENNReal

noncomputable section

export NakanoLattices (intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate)

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞)

/-- The modular is defined by intrinsic Borel power evaluation and the
literal cut-distribution integral, rather than by a native modular. -/
def intrinsicNakanoModular (f p : IntrinsicRationalScalar C ⊥ ⊤) : ℝ≥0∞ :=
  intrinsicPositiveIntegral mass (intrinsicRealScalar μ e hzero hone
    (intrinsicBorelApply μ e hzero hone ![f, p] intrinsicVariablePowerGate
      continuous_intrinsicVariablePowerGate.measurable))

/-- The actual intrinsic finite-modular domain. -/
def IntrinsicNakanoSpace (p : IntrinsicRationalScalar C ⊥ ⊤) :=
  {f : IntrinsicRationalScalar C ⊥ ⊤ // intrinsicNakanoModular μ e hzero hone mass f p < ∞}

instance intrinsicNakanoSpacePartialOrder (p : IntrinsicRationalScalar C ⊥ ⊤) :
    PartialOrder (IntrinsicNakanoSpace μ e hzero hone mass p) := by
  unfold IntrinsicNakanoSpace
  infer_instance

variable (hmass : ∀ c, mass c = MeasureAlgebra.mass μ (e c))
  (p : IntrinsicRationalScalar C ⊥ ⊤) (P : Exponent Ω)
  (hP : (intrinsicScalarRepresentation μ e hzero hone p : Ω → ℝ) =ᵐ[μ] P)

include hmass hP in
/-- Agreement with the EXISTING native Nakano modular, including
infinite values. P is the given bounded exponent representative of p;
event-mass compatibility and exponent representation are explicit. -/
theorem intrinsicNakanoModular_eq (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicNakanoModular μ e hzero hone mass f p =
      P.modular μ (intrinsicScalarRepresentation μ e hzero hone f) := by
  rw [intrinsicNakanoModular,
    intrinsicBorelPositiveIntegral_eq_lintegral μ e hzero hone mass hmass]
  change (∫⁻ ω, ENNReal.ofReal
      (|intrinsicScalarRepresentation μ e hzero hone f ω| ^
        max 1 (intrinsicScalarRepresentation μ e hzero hone p ω)) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal |intrinsicScalarRepresentation μ e hzero hone f ω| ^ P ω ∂μ
  apply lintegral_congr_ae
  filter_upwards [hP] with ω hω
  rw [hω, max_eq_right (P.one_le ω),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (P.nonneg ω)]

include hmass hP in
/-- The finiteness domains correspond EXACTLY under the derived scalar
representation; no integrability implication is assumed. -/
theorem intrinsicNakanoModular_lt_top_iff (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicNakanoModular μ e hzero hone mass f p < ∞ ↔
      P.modular μ (intrinsicScalarRepresentation μ e hzero hone f) < ∞ := by
  rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP]

include hmass hP in
/-- ONTO identification of the ACTUAL finite modular domains. The
native target is Exponent.Space, not a newly defined function-space proxy.
Linear/lattice/norm compatibility is a separate next step. -/
def intrinsicNakanoSpaceEquiv : IntrinsicNakanoSpace μ e hzero hone mass p ≃ P.Space μ where
  toFun f := ⟨intrinsicScalarRepresentation μ e hzero hone f.1,
    (intrinsicNakanoModular_lt_top_iff μ e hzero hone mass hmass p P hP f.1).mp f.2⟩
  invFun F := ⟨(intrinsicScalarRepresentation μ e hzero hone).symm F.1, by
    apply (intrinsicNakanoModular_lt_top_iff μ e hzero hone mass hmass p P hP _).mpr
    simpa only [OrderIso.apply_symm_apply] using F.2⟩
  left_inv f := Subtype.ext ((intrinsicScalarRepresentation μ e hzero hone).symm_apply_apply f.1)
  right_inv F := Subtype.ext ((intrinsicScalarRepresentation μ e hzero hone).apply_symm_apply F.1)

end
end ConditionalKernelsNondividing
