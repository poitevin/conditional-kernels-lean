import ConditionalKernelsNondividing.IntrinsicNakanoOperations
import Nakano.Analysis.LuxemburgComplete
import Mathlib.Analysis.Normed.Module.TransferInstance

/-! Explicit Banach structure data on the actual intrinsic finite
modular domain. Transport constructs the algebra/topology; the proved
comparisons identify its operations and norm with the intrinsic formulas. -/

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
local notation "O" => intrinsicNakanoOrderIso μ e hzero hone mass hmass p P hP

/-- The source normed vector-space data and ONTO linear isometry are
CONSTRUCTED. No native exponent is hidden in a global source instance. -/
def intrinsicNakanoLinearIsometryEquiv :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    S ≃ₗᵢ[ℝ] P.Space μ := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  exact { (E).linearEquiv ℝ with norm_map' := fun _ => rfl }

/-- The constructed source norm is EXACTLY the intrinsic Luxemburg
infimum previously defined, rather than an unverified transported norm. -/
theorem intrinsicNakano_norm_eq (f : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    ‖f‖ = intrinsicLuxemburgGauge μ e hzero hone mass f.1 p := by
  exact (intrinsicLuxemburgGauge_eq_norm μ e hzero hone mass hmass p P hP f).symm

/-- The transported vector-space addition is the ORIGINAL intrinsic
Borel addition restricted to its actual finite domain. -/
theorem intrinsicNakano_add_eq (f g : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    f + g = intrinsicNakanoAdd μ e hzero hone mass hmass p P hP f g := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  apply (E).injective
  exact (map_add (E).addEquiv f g).trans
    (intrinsicNakanoAdd_native μ e hzero hone mass hmass p P hP f g).symm

theorem intrinsicNakano_zero_eq :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    (0 : S) = intrinsicNakanoZero μ e hzero hone mass hmass p P hP := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  apply (E).injective
  exact (map_zero (E).addEquiv).trans
    (intrinsicNakanoZero_native μ e hzero hone mass hmass p P hP).symm

theorem intrinsicNakano_smul_eq (c : ℝ) (f : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    c • f = intrinsicNakanoSmul μ e hzero hone mass hmass p P hP c f := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  apply (E).injective
  exact (map_smul ((E).linearEquiv ℝ) c f).trans
    (intrinsicNakanoSmul_native μ e hzero hone mass hmass p P hP c f).symm

/-- BANACH COMPLETENESS is derived from the existing native Nakano
completeness through the constructed ONTO isometry. -/
theorem intrinsicNakano_completeSpace :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    CompleteSpace S := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  exact (intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP).toIsometryEquiv.completeSpace

/-- The source lattice uses the ORIGINAL rational-cut order, with the
already constructed Borel sup/inf operations and all lattice laws. -/
abbrev intrinsicNakanoLattice : Lattice S where
  __ := intrinsicNakanoSpacePartialOrder μ e hzero hone mass p
  sup := intrinsicNakanoSup μ e hzero hone mass hmass p P hP
  inf := intrinsicNakanoInf μ e hzero hone mass hmass p P hP
  le_sup_left f g := by
    apply (O).le_iff_le.mp
    change E f ≤ E (intrinsicNakanoSup μ e hzero hone mass hmass p P hP f g)
    rw [intrinsicNakanoSup_native]
    exact le_sup_left
  le_sup_right f g := by
    apply (O).le_iff_le.mp
    change E g ≤ E (intrinsicNakanoSup μ e hzero hone mass hmass p P hP f g)
    rw [intrinsicNakanoSup_native]
    exact le_sup_right
  sup_le f g k hf hg := by
    apply (O).le_iff_le.mp
    change E (intrinsicNakanoSup μ e hzero hone mass hmass p P hP f g) ≤ E k
    rw [intrinsicNakanoSup_native]
    exact sup_le ((O).monotone hf) ((O).monotone hg)
  inf_le_left f g := by
    apply (O).le_iff_le.mp
    change E (intrinsicNakanoInf μ e hzero hone mass hmass p P hP f g) ≤ E f
    rw [intrinsicNakanoInf_native]
    exact inf_le_left
  inf_le_right f g := by
    apply (O).le_iff_le.mp
    change E (intrinsicNakanoInf μ e hzero hone mass hmass p P hP f g) ≤ E g
    rw [intrinsicNakanoInf_native]
    exact inf_le_right
  le_inf f g k hfg hfk := by
    apply (O).le_iff_le.mp
    change E f ≤ E (intrinsicNakanoInf μ e hzero hone mass hmass p P hP g k)
    rw [intrinsicNakanoInf_native]
    exact le_inf ((O).monotone hfg) ((O).monotone hfk)

/-- The ONTO linear isometry preserves the original source Borel
lattice operations, with the constructed source lattice structure. -/
theorem intrinsicNakanoLinearIsometryEquiv_map_sup (f g : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    letI : Lattice S := intrinsicNakanoLattice μ e hzero hone mass hmass p P hP
    intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP (f ⊔ g) =
      intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP f ⊔
        intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP g :=
  intrinsicNakanoSup_native μ e hzero hone mass hmass p P hP f g

theorem intrinsicNakanoLinearIsometryEquiv_map_inf (f g : S) :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    letI : Lattice S := intrinsicNakanoLattice μ e hzero hone mass hmass p P hP
    intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP (f ⊓ g) =
      intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP f ⊓
        intrinsicNakanoLinearIsometryEquiv μ e hzero hone mass hmass p P hP g :=
  intrinsicNakanoInf_native μ e hzero hone mass hmass p P hP f g

theorem intrinsicNakano_isOrderedAddMonoid :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    IsOrderedAddMonoid S := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  have hadd (a b : S) : E (a + b) = E a + E b := map_add (E).addEquiv a b
  constructor
  · intro f g hfg k
    apply (O).le_iff_le.mp
    change E (f + k) ≤ E (g + k)
    rw [hadd, hadd]
    exact add_le_add (show E f ≤ E g from (O).monotone hfg) le_rfl
  · intro f g hfg k
    apply (O).le_iff_le.mp
    change E (k + f) ≤ E (k + g)
    rw [hadd, hadd]
    exact add_le_add le_rfl (show E f ≤ E g from (O).monotone hfg)

theorem intrinsicNakano_isOrderedModule :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : NormedSpace ℝ S := (E).normedSpace ℝ
    IsOrderedModule ℝ S := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : NormedSpace ℝ S := (E).normedSpace ℝ
  have hsmul (c : ℝ) (f : S) : E (c • f) = c • E f := map_smul ((E).linearEquiv ℝ) c f
  exact
    { toPosSMulMono :=
        { smul_le_smul_of_nonneg_left := by
            intro c hc f g hfg
            apply (O).le_iff_le.mp
            change E (c • f) ≤ E (c • g)
            rw [hsmul, hsmul]
            exact smul_le_smul_of_nonneg_left ((O).monotone hfg) hc }
      toSMulPosMono :=
        { smul_le_smul_of_nonneg_right := by
            intro f hf c d hcd
            have hfN := (O).monotone hf
            change E 0 ≤ E f at hfN
            have hzeroN : E 0 = 0 := map_zero (E).addEquiv
            rw [hzeroN] at hfN
            apply (O).le_iff_le.mp
            change E (c • f) ≤ E (d • f)
            rw [hsmul, hsmul]
            exact smul_le_smul_of_nonneg_right hcd hfN } }

/-- The constructed complete real normed lattice has a SOLID norm
for the original rational-cut order, giving the Banach lattice property. -/
theorem intrinsicNakano_hasSolidNorm :
    letI : NormedAddCommGroup S := (E).normedAddCommGroup
    letI : Lattice S := intrinsicNakanoLattice μ e hzero hone mass hmass p P hP
    HasSolidNorm S := by
  letI : NormedAddCommGroup S := (E).normedAddCommGroup
  letI : Lattice S := intrinsicNakanoLattice μ e hzero hone mass hmass p P hP
  have habs (f : S) : E |f| = |E f| := by
    change E (intrinsicNakanoSup μ e hzero hone mass hmass p P hP f (-f)) = E f ⊔ -E f
    have hneg : E (-f) = -E f := map_neg (E).addEquiv f
    rw [intrinsicNakanoSup_native, hneg]
  constructor
  intro f g hfg
  have hN := (O).monotone hfg
  change E |f| ≤ E |g| at hN
  rw [habs, habs] at hN
  change ‖E f‖ ≤ ‖E g‖
  exact norm_le_norm_of_abs_le_abs hN

end
end ConditionalKernelsNondividing
