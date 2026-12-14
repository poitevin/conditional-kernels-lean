import ConditionalKernelsNondividing.IntrinsicScalarAlgebraStructure

/-! The f-algebra disjointness law for actual measurable scalars and
the ORIGINAL intrinsic cut order and Borel product/meet. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory

noncomputable section

theorem scalarAEEqFun_fAlgebra {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g h : Ω →ₘ[μ] ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hfg : f ⊓ g = 0) : (h * f) ⊓ g = 0 := by
  have hi : ∀ᵐ ω ∂μ, f ω ⊓ g ω = 0 := by
    have he := (AEEqFun.coeFn_inf f g).symm
    rw [hfg] at he
    exact he.trans AEEqFun.coeFn_zero
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_inf (h * f) g, AEEqFun.coeFn_mul h f,
    AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ), hi,
    AEEqFun.coeFn_le.mpr hf, AEEqFun.coeFn_le.mpr hg, AEEqFun.coeFn_le.mpr hh]
    with ω hmeet hmul hz hi hf hg hh
  rw [hmeet, hz]
  change (h * f) ω ⊓ g ω = 0
  rw [hmul]
  change h ω * f ω ⊓ g ω = 0
  rw [hz] at hf hg hh
  change 0 ≤ f ω at hf
  change 0 ≤ g ω at hg
  change 0 ≤ h ω at hh
  by_cases hzero : f ω = 0
  · rw [hzero, mul_zero, inf_eq_left.mpr hg]
  · have hgzero : g ω = 0 := by
      rcases le_total (f ω) (g ω) with hle | hle
      · exact False.elim (hzero ((inf_eq_left.mpr hle).symm.trans hi))
      · exact (inf_eq_right.mpr hle).symm.trans hi
    rw [hgzero, inf_eq_right.mpr (mul_nonneg hh hf)]

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ Set.univ MeasurableSet.univ)

local notation "R" => intrinsicScalarRepresentation μ e hzero hone
local notation "zero" => intrinsicScalarConst μ e hzero hone 0

theorem intrinsicScalarConst_nonneg (c : ℝ) (hc : 0 ≤ c) :
    zero ≤ intrinsicScalarConst μ e hzero hone c := by
  apply (R).le_iff_le.mp
  rw [intrinsicScalarConst_rep, intrinsicScalarConst_rep]
  apply AEEqFun.coeFn_le.mp
  filter_upwards [AEEqFun.coeFn_const Ω (0 : ℝ) (μ := μ),
    AEEqFun.coeFn_const Ω c (μ := μ)] with ω h0 hc'
  rw [h0, hc']
  exact hc

/-- Positive multiplication preserves disjointness in the ORIGINAL
intrinsic scalar lattice: the defining f-algebra law is DERIVED. -/
theorem intrinsicScalar_fAlgebra (f g h : IntrinsicRationalScalar C ⊥ ⊤)
    (hf : zero ≤ f) (hg : zero ≤ g) (hh : zero ≤ h)
    (hfg : intrinsicScalarInf μ e hzero hone f g = zero) :
    intrinsicScalarInf μ e hzero hone (intrinsicScalarMul μ e hzero hone h f) g = zero := by
  have h0 : R zero = 0 := intrinsicScalarConst_rep μ e hzero hone 0
  have hfg' : R f ⊓ R g = 0 := by
    rw [← intrinsicScalarInf_rep, hfg, h0]
  apply (R).injective
  rw [intrinsicScalarInf_rep, intrinsicScalarMul_rep, h0]
  apply scalarAEEqFun_fAlgebra μ (R f) (R g) (R h) _ _ _ hfg'
  · simpa only [h0] using (R).monotone hf
  · simpa only [h0] using (R).monotone hg
  · simpa only [h0] using (R).monotone hh

end
end ConditionalKernelsNondividing
