import ConditionalKernelsNondividing.IntrinsicBorelIndependence

/-! Actual vector, lattice and algebra operations on intrinsic scalars,
defined by the established Borel calculus and compared with native L0.
No supplied linear map or algebra-preservation hypothesis is used. -/

namespace ConditionalKernelsNondividing

open MeasureTheory

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ Set.univ MeasurableSet.univ)

include hzero hone

local notation "R" => intrinsicScalarRepresentation μ e hzero hone

def intrinsicScalarUnary (g : ℝ → ℝ) (hg : Continuous g)
    (f : IntrinsicRationalScalar C ⊥ ⊤) : IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelApply μ e hzero hone ![f] (fun z => g (z 0))
    (hg.comp (continuous_apply (0 : Fin 1))).measurable

theorem intrinsicScalarUnary_rep (g : ℝ → ℝ) (hg : Continuous g)
    (f : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarUnary μ e hzero hone g hg f) = AEEqFun.comp g hg (R f) := by
  change R ((R).symm _) = _
  rw [(R).apply_symm_apply]
  apply AEEqFun.ext
  exact (AEEqFun.coeFn_mk _ _).trans (AEEqFun.coeFn_comp g hg (R f)).symm

def intrinsicScalarBinary (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g))
    (f k : IntrinsicRationalScalar C ⊥ ⊤) : IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelApply μ e hzero hone ![f, k] (fun z => g (z 0) (z 1))
    (by
      change Measurable (Function.uncurry g ∘ (fun z : Fin 2 → ℝ => (z 0, z 1)))
      exact (hg.comp ((continuous_apply (0 : Fin 2)).prodMk
        (continuous_apply (1 : Fin 2)))).measurable)

theorem intrinsicScalarBinary_rep (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g))
    (f k : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarBinary μ e hzero hone g hg f k) = AEEqFun.comp₂ g hg (R f) (R k) := by
  change R ((R).symm _) = _
  rw [(R).apply_symm_apply]
  apply AEEqFun.ext
  exact (AEEqFun.coeFn_mk _ _).trans (AEEqFun.coeFn_comp₂ g hg (R f) (R k)).symm

def intrinsicScalarConst (c : ℝ) : IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicBorelApply μ e hzero hone (fun i : Fin 0 => Fin.elim0 i) (fun _ => c) measurable_const

theorem intrinsicScalarConst_rep (c : ℝ) :
    R (intrinsicScalarConst μ e hzero hone c) = AEEqFun.const Ω c :=
  (R).apply_symm_apply _

def intrinsicScalarSmul (c : ℝ) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    IntrinsicRationalScalar C ⊥ ⊤ :=
  intrinsicScalarUnary μ e hzero hone (c • ·) (continuous_id.const_smul c) f

theorem intrinsicScalarSmul_rep (c : ℝ) (f : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarSmul μ e hzero hone c f) = c • R f :=
  intrinsicScalarUnary_rep μ e hzero hone _ _ f

def intrinsicScalarAdd := intrinsicScalarBinary μ e hzero hone (· + ·) continuous_add
def intrinsicScalarMul := intrinsicScalarBinary μ e hzero hone (· * ·) continuous_mul
def intrinsicScalarSup := intrinsicScalarBinary μ e hzero hone (· ⊔ ·) continuous_sup
def intrinsicScalarInf := intrinsicScalarBinary μ e hzero hone (· ⊓ ·) continuous_inf
def intrinsicScalarNeg := intrinsicScalarUnary μ e hzero hone Neg.neg continuous_neg
def intrinsicScalarAbs := intrinsicScalarUnary μ e hzero hone abs continuous_abs

theorem intrinsicScalarAdd_rep (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarAdd μ e hzero hone f g) = R f + R g :=
  intrinsicScalarBinary_rep μ e hzero hone _ _ f g

theorem intrinsicScalarMul_rep (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarMul μ e hzero hone f g) = R f * R g :=
  intrinsicScalarBinary_rep μ e hzero hone _ _ f g

theorem intrinsicScalarSup_rep (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarSup μ e hzero hone f g) = R f ⊔ R g :=
  intrinsicScalarBinary_rep μ e hzero hone _ _ f g

theorem intrinsicScalarInf_rep (f g : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarInf μ e hzero hone f g) = R f ⊓ R g :=
  intrinsicScalarBinary_rep μ e hzero hone _ _ f g

theorem intrinsicScalarNeg_rep (f : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarNeg μ e hzero hone f) = -R f :=
  intrinsicScalarUnary_rep μ e hzero hone _ _ f

theorem intrinsicScalarAbs_rep (f : IntrinsicRationalScalar C ⊥ ⊤) :
    R (intrinsicScalarAbs μ e hzero hone f) = |R f| := by
  rw [intrinsicScalarAbs, intrinsicScalarUnary_rep]
  apply AEEqFun.ext
  exact (AEEqFun.coeFn_comp abs continuous_abs (R f)).trans (AEEqFun.coeFn_abs (R f)).symm

end
end ConditionalKernelsNondividing
