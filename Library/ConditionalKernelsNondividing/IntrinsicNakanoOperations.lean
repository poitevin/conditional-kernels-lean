import ConditionalKernelsNondividing.IntrinsicNakanoGauge
import Nakano.Analysis.LuxemburgLattice

/-! The finite intrinsic modular domain is closed under its ACTUAL
Borel vector/lattice operations. Their native values and the original
rational-cut order are preserved by the onto representation. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)
  (mass : C → ℝ≥0∞) (hmass : ∀ c, mass c = MeasureAlgebra.mass μ (e c))
  (p : IntrinsicRationalScalar C ⊥ ⊤) (P : Exponent Ω)
  (hP : (intrinsicScalarRepresentation μ e hzero hone p : Ω → ℝ) =ᵐ[μ] P)

include hmass hP

local notation "S" => IntrinsicNakanoSpace μ e hzero hone mass p
local notation "E" => intrinsicNakanoSpaceEquiv μ e hzero hone mass hmass p P hP

def intrinsicNakanoZero : S :=
  ⟨intrinsicScalarConst μ e hzero hone 0, by
    rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP, intrinsicScalarConst_rep]
    exact P.memFinite_zero μ⟩

def intrinsicNakanoAdd (f g : S) : S :=
  ⟨intrinsicScalarAdd μ e hzero hone f.1 g.1, by
    rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP, intrinsicScalarAdd_rep]
    exact Exponent.memFinite_add (E f).2 (E g).2⟩

def intrinsicNakanoSmul (c : ℝ) (f : S) : S :=
  ⟨intrinsicScalarSmul μ e hzero hone c f.1, by
    rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP, intrinsicScalarSmul_rep]
    exact Exponent.memFinite_smul (E f).2 c⟩

def intrinsicNakanoSup (f g : S) : S :=
  ⟨intrinsicScalarSup μ e hzero hone f.1 g.1, by
    rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP, intrinsicScalarSup_rep]
    exact Exponent.memFinite_sup (E f).2 (E g).2⟩

def intrinsicNakanoInf (f g : S) : S :=
  ⟨intrinsicScalarInf μ e hzero hone f.1 g.1, by
    rw [intrinsicNakanoModular_eq μ e hzero hone mass hmass p P hP, intrinsicScalarInf_rep]
    exact Exponent.memFinite_inf (E f).2 (E g).2⟩

theorem intrinsicNakanoZero_native : E (intrinsicNakanoZero μ e hzero hone mass hmass p P hP) = 0 :=
  Subtype.ext (intrinsicScalarConst_rep μ e hzero hone 0)

theorem intrinsicNakanoAdd_native (f g : S) :
    E (intrinsicNakanoAdd μ e hzero hone mass hmass p P hP f g) = E f + E g :=
  Subtype.ext (intrinsicScalarAdd_rep μ e hzero hone f.1 g.1)

theorem intrinsicNakanoSmul_native (c : ℝ) (f : S) :
    E (intrinsicNakanoSmul μ e hzero hone mass hmass p P hP c f) = c • E f :=
  Subtype.ext (intrinsicScalarSmul_rep μ e hzero hone c f.1)

theorem intrinsicNakanoSup_native (f g : S) :
    E (intrinsicNakanoSup μ e hzero hone mass hmass p P hP f g) = E f ⊔ E g :=
  Subtype.ext (intrinsicScalarSup_rep μ e hzero hone f.1 g.1)

theorem intrinsicNakanoInf_native (f g : S) :
    E (intrinsicNakanoInf μ e hzero hone mass hmass p P hP f g) = E f ⊓ E g :=
  Subtype.ext (intrinsicScalarInf_rep μ e hzero hone f.1 g.1)

/-- The onto finite-domain identification preserves the ORIGINAL
intrinsic rational-cut order, without defining that order by transport. -/
def intrinsicNakanoOrderIso : S ≃o P.Space μ where
  toEquiv := E
  map_rel_iff' := by
    intro f g
    change intrinsicScalarRepresentation μ e hzero hone f.1 ≤
        intrinsicScalarRepresentation μ e hzero hone g.1 ↔ f.1 ≤ g.1
    exact (intrinsicScalarRepresentation μ e hzero hone).le_iff_le

end
end ConditionalKernelsNondividing
