import NakanoFoundations.CutOperations
import ConditionalKernelsNondividing.IntrinsicScalarRepresentation

/-! The manuscript's ALL REAL strict upper cuts and their exact
equivalence with intrinsic rational-cut scalars in any given event
representation. No arbitrary joins or finite measure are assumed. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

export NakanoLattices (IntrinsicRealScalar)

namespace IntrinsicRealScalar
export NakanoLattices.IntrinsicRealScalar (mk cut antitone_cut rounded exhaustive finite
  ext_rat toRational toRational_cut toRational_injective)
end IntrinsicRealScalar

variable {Ω C : Type*} [MeasurableSpace Ω] [PartialOrder C] (μ : Measure Ω)
  {zero one : C} (e : C ≃o MeasureAlgebra μ)
  (hzero : e zero = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e one = MeasureAlgebra.ofSet μ univ MeasurableSet.univ)

/-- Full real cuts constructed from the DERIVED measurable scalar
representation. Rational cuts will be exactly the original given cuts. -/
def intrinsicRealCut (f : IntrinsicRationalScalar C zero one) (a : ℝ) : C :=
  e.symm (MeasureAlgebra.ofSet μ
    ((intrinsicScalarRepresentation μ e hzero hone f : Ω → ℝ) ⁻¹' Ioi a)
    ((intrinsicScalarRepresentation μ e hzero hone f).measurable measurableSet_Ioi))

@[simp] theorem intrinsicRealCut_rat (f : IntrinsicRationalScalar C zero one) (q : ℚ) :
    intrinsicRealCut μ e hzero hone f (q : ℝ) = f.cut q := by
  apply e.injective
  change e (e.symm _) = e (f.cut q)
  rw [e.apply_symm_apply]
  exact (intrinsicScalarRepresentation_cut μ e hzero hone f q).symm

/-- Rational rounding at EVERY real threshold is a proved least-upper
bound, not a new completeness/representation assumption. -/
theorem intrinsicRealCut_rounded (f : IntrinsicRationalScalar C zero one) (a : ℝ) :
    IsLUB (range (fun q : {q : ℚ // a < (q : ℝ)} =>
      intrinsicRealCut μ e hzero hone f (q.1 : ℝ))) (intrinsicRealCut μ e hzero hone f a) := by
  let F := intrinsicScalarRepresentation μ e hzero hone f
  have hU : (⋃ q : {q : ℚ // a < (q : ℝ)}, (F : Ω → ℝ) ⁻¹' Ioi (q.1 : ℝ)) =
      (F : Ω → ℝ) ⁻¹' Ioi a := by
    ext ω
    simp only [mem_iUnion, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨q, hq⟩
      exact q.2.trans hq
    · intro h
      obtain ⟨q, haq, hqF⟩ := exists_rat_btwn h
      exact ⟨⟨q, haq⟩, hqF⟩
  have h := (e.symm.isLUB_image').mpr (MeasureAlgebra.isLUB_ofSet_iUnion μ
    (fun q : {q : ℚ // a < (q : ℝ)} => (F : Ω → ℝ) ⁻¹' Ioi (q.1 : ℝ))
    (fun _ => F.measurable measurableSet_Ioi))
  simpa only [intrinsicRealCut, F, ← range_comp, Function.comp_def, hU] using h

/-- A genuine scalar in the manuscript's ALL REAL cut formulation,
constructed from every intrinsic rational-cut scalar. -/
def intrinsicRealScalar (f : IntrinsicRationalScalar C zero one) :
    IntrinsicRealScalar C zero one where
  cut := intrinsicRealCut μ e hzero hone f
  antitone_cut := by
    intro a b hab
    apply e.symm.monotone
    apply (MeasureAlgebra.ofSet_le_iff μ
      ((intrinsicScalarRepresentation μ e hzero hone f).measurable measurableSet_Ioi)
      ((intrinsicScalarRepresentation μ e hzero hone f).measurable measurableSet_Ioi)).mpr
    exact Eventually.of_forall fun _ hb => hab.trans_lt hb
  rounded := intrinsicRealCut_rounded μ e hzero hone f
  exhaustive := by simpa only [intrinsicRealCut_rat] using f.exhaustive
  finite := by simpa only [intrinsicRealCut_rat] using f.finite

@[simp] theorem intrinsicRealScalar_toRational (f : IntrinsicRationalScalar C zero one) :
    (intrinsicRealScalar μ e hzero hone f).toRational = f := by
  apply IntrinsicRationalScalar.ext
  exact intrinsicRealCut_rat μ e hzero hone f

/-- EXACT equivalence of the rational and full-real-cut definitions
in every given event representation, without any supplied scalar map. -/
def intrinsicRealCutEquiv : IntrinsicRationalScalar C zero one ≃ IntrinsicRealScalar C zero one where
  toFun := intrinsicRealScalar μ e hzero hone
  invFun := IntrinsicRealScalar.toRational
  left_inv := intrinsicRealScalar_toRational μ e hzero hone
  right_inv f := IntrinsicRealScalar.toRational_injective
    (intrinsicRealScalar_toRational μ e hzero hone f.toRational)

/-- The full real cuts themselves are independent of the event
representation; rational agreement and rounding already force this. -/
theorem intrinsicRealScalar_independent
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (d : C ≃o MeasureAlgebra ν)
    (hdzero : d zero = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty)
    (hdone : d one = MeasureAlgebra.ofSet ν univ MeasurableSet.univ)
    (f : IntrinsicRationalScalar C zero one) :
    intrinsicRealScalar μ e hzero hone f = intrinsicRealScalar ν d hdzero hdone f := by
  apply IntrinsicRealScalar.ext_rat
  intro q
  exact (intrinsicRealCut_rat μ e hzero hone f q).trans
    (intrinsicRealCut_rat ν d hdzero hdone f q).symm

end
end ConditionalKernelsNondividing
