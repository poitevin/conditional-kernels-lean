import ConditionalKernelsNondividing.ScalarAEEqFunAlgebra

/-! Actual real-algebra and lattice structures on ALL intrinsic
scalars. The lattice uses the original cut order, and the algebra
operations are proved to be the existing intrinsic Borel operations. -/

namespace ConditionalKernelsNondividing

open MeasureTheory

noncomputable section

variable {Ω C : Type*} [MeasurableSpace Ω] [BooleanAlgebra C] (μ : Measure Ω)
  (e : C ≃o MeasureAlgebra μ)
  (hzero : e ⊥ = MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty)
  (hone : e ⊤ = MeasureAlgebra.ofSet μ Set.univ MeasurableSet.univ)

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤
local notation "R" => intrinsicScalarRepresentation μ e hzero hone

/-- Explicit structure data, without an uninferable global instance. -/
abbrev intrinsicScalarCommRing : CommRing S := (R).toEquiv.commRing

abbrev intrinsicScalarRealAlgebra :
    letI := intrinsicScalarCommRing μ e hzero hone
    Algebra ℝ S := (R).toEquiv.algebra ℝ

theorem intrinsicScalar_ring_add (f g : S) :
    letI := intrinsicScalarCommRing μ e hzero hone
    f + g = intrinsicScalarAdd μ e hzero hone f g := by
  letI := intrinsicScalarCommRing μ e hzero hone
  apply (R).injective
  exact (map_add (R).toEquiv.ringEquiv f g).trans
    (intrinsicScalarAdd_rep μ e hzero hone f g).symm

theorem intrinsicScalar_ring_mul (f g : S) :
    letI := intrinsicScalarCommRing μ e hzero hone
    f * g = intrinsicScalarMul μ e hzero hone f g := by
  letI := intrinsicScalarCommRing μ e hzero hone
  apply (R).injective
  exact (map_mul (R).toEquiv.ringEquiv f g).trans
    (intrinsicScalarMul_rep μ e hzero hone f g).symm

theorem intrinsicScalar_algebraMap (c : ℝ) :
    letI := intrinsicScalarCommRing μ e hzero hone
    letI := intrinsicScalarRealAlgebra μ e hzero hone
    algebraMap ℝ S c = intrinsicScalarConst μ e hzero hone c := by
  letI := intrinsicScalarCommRing μ e hzero hone
  letI := intrinsicScalarRealAlgebra μ e hzero hone
  apply (R).injective
  exact ((R).toEquiv.algEquiv ℝ).commutes c |>.trans
    (intrinsicScalarConst_rep μ e hzero hone c).symm

theorem intrinsicScalar_algebra_smul (c : ℝ) (f : S) :
    letI := intrinsicScalarCommRing μ e hzero hone
    letI := intrinsicScalarRealAlgebra μ e hzero hone
    c • f = intrinsicScalarSmul μ e hzero hone c f := by
  letI := intrinsicScalarCommRing μ e hzero hone
  letI := intrinsicScalarRealAlgebra μ e hzero hone
  apply (R).injective
  exact (map_smul ((R).toEquiv.algEquiv ℝ) c f).trans
    (intrinsicScalarSmul_rep μ e hzero hone c f).symm

theorem intrinsicScalar_isOrderedRing :
    letI := intrinsicScalarCommRing μ e hzero hone
    IsOrderedRing S := by
  letI := intrinsicScalarCommRing μ e hzero hone
  exact Function.Injective.isOrderedRing (R)
    (map_zero (R).toEquiv.ringEquiv) (map_one (R).toEquiv.ringEquiv)
    (map_add (R).toEquiv.ringEquiv) (map_mul (R).toEquiv.ringEquiv)
    (fun {_ _} => (R).le_iff_le)

/-- The lattice has the ORIGINAL rational-cut order and ORIGINAL
Borel supremum/infimum, with its laws derived from the onto OrderIso. -/
abbrev intrinsicScalarLattice : Lattice S where
  __ := (inferInstance : PartialOrder S)
  sup := intrinsicScalarSup μ e hzero hone
  inf := intrinsicScalarInf μ e hzero hone
  le_sup_left f g := by
    apply (R).le_iff_le.mp
    change R f ≤ R (intrinsicScalarSup μ e hzero hone f g)
    rw [intrinsicScalarSup_rep]
    exact le_sup_left
  le_sup_right f g := by
    apply (R).le_iff_le.mp
    change R g ≤ R (intrinsicScalarSup μ e hzero hone f g)
    rw [intrinsicScalarSup_rep]
    exact le_sup_right
  sup_le f g k hf hg := by
    apply (R).le_iff_le.mp
    change R (intrinsicScalarSup μ e hzero hone f g) ≤ R k
    rw [intrinsicScalarSup_rep]
    exact sup_le ((R).monotone hf) ((R).monotone hg)
  inf_le_left f g := by
    apply (R).le_iff_le.mp
    change R (intrinsicScalarInf μ e hzero hone f g) ≤ R f
    rw [intrinsicScalarInf_rep]
    exact inf_le_left
  inf_le_right f g := by
    apply (R).le_iff_le.mp
    change R (intrinsicScalarInf μ e hzero hone f g) ≤ R g
    rw [intrinsicScalarInf_rep]
    exact inf_le_right
  le_inf f g k hfg hfk := by
    apply (R).le_iff_le.mp
    change R f ≤ R (intrinsicScalarInf μ e hzero hone g k)
    rw [intrinsicScalarInf_rep]
    exact le_inf ((R).monotone hfg) ((R).monotone hfk)

end
end ConditionalKernelsNondividing
