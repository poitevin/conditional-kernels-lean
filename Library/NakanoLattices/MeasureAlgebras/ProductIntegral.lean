import NakanoLattices.MeasureAlgebras.BooleanNakanoProduct
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport
import ConditionalKernelsNondividing.IntrinsicSignedIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The distribution integral on the original product of Boolean measure algebras. -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

universe u v

private theorem antitone_eq_zero_of_setLIntegral_eq_zero {g : ℝ → ℝ≥0∞}
    (hg : Antitone g) (h : (∫⁻ t in Ioi (0 : ℝ), g t) = 0) {t : ℝ} (ht : 0 < t) : g t = 0 := by
  have hbound : g t * volume (Ioc 0 t) ≤ ∫⁻ x in Ioi (0 : ℝ), g x := by
    calc
      _ = ∫⁻ _ in Ioc (0 : ℝ) t, g t := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in Ioc (0 : ℝ) t, g x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hg hx.2
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono (fun _ hx => hx.1) le_rfl) le_rfl
  have hvol : volume (Ioc 0 t) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr ht).ne'
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp (hbound.trans_eq h))).resolve_right hvol

/-- A sum of decreasing tail-mass functions can be integrated over the positive
half-line even for an uncountable index set. -/
private theorem setLIntegral_tsum_antitone {ι : Type u} (g : ι → ℝ → ℝ≥0∞)
    (hg : ∀ i, Antitone (g i)) :
    (∫⁻ t in Ioi (0 : ℝ), ∑' i, g i t) = ∑' i, ∫⁻ t in Ioi (0 : ℝ), g i t := by
  let I (i : ι) := ∫⁻ t in Ioi (0 : ℝ), g i t
  have hle : (∑' i, I i) ≤ ∫⁻ t in Ioi (0 : ℝ), ∑' i, g i t := by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    rw [← lintegral_finset_sum s (fun i _ => (hg i).measurable)]
    exact lintegral_mono fun t => ENNReal.sum_le_tsum s
  by_cases hinf : (∑' i, I i) = ∞
  · exact le_antisymm (hinf ▸ le_top) hle
  let J := Function.support I
  have hJ : J.Countable := Summable.countable_support_ennreal hinf
  letI : Countable J := hJ.to_subtype
  calc
    (∫⁻ t in Ioi (0 : ℝ), ∑' i, g i t) = ∫⁻ t in Ioi (0 : ℝ), ∑' i : J, g i t := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (tsum_subtype_eq_of_support_subset (s := J) (f := fun i => g i t) (by
        intro i hi hnot
        exact hi (antitone_eq_zero_of_setLIntegral_eq_zero (hg i) hnot ht))).symm
    _ = ∑' i : J, I i := lintegral_tsum fun i => (hg i).measurable.aemeasurable
    _ = ∑' i, I i := tsum_subtype_eq_of_support_subset (Subset.rfl : Function.support I ⊆ J)

variable {ι : Type u} {C : ι → Type v} [∀ i, BooleanAlgebra (C i)]

/-- The real cuts of a coordinate are the corresponding coordinates of the original cuts. -/
def productRealScalarCoordinate (f : IntrinsicRealScalar (∀ i, C i) ⊥ ⊤) (i : ι) :
    IntrinsicRealScalar (C i) ⊥ ⊤ where
  cut t := f.cut t i
  antitone_cut _ _ h := f.antitone_cut h i
  rounded t := by
    simpa only [← range_comp, Function.comp_def, Function.eval] using (isLUB_pi.mp (f.rounded t)) i
  exhaustive := by
    simpa only [← range_comp, Function.comp_def, Function.eval] using (isLUB_pi.mp f.exhaustive) i
  finite := by
    simpa only [← range_comp, Function.comp_def, Function.eval] using (isGLB_pi.mp f.finite) i

/-- Integrating the positive part on the original product gives the sum of the
coordinate integrals, for any index type and any Boolean sigma-measures. -/
theorem intrinsicProductPositiveIntegral_eq_tsum {cSup : ∀ i, (ℕ → C i) → C i}
    (hcSup : ∀ i a, IsLUB (range a) (cSup i a)) (m : ∀ i, BooleanSigmaMeasureData (C i) (cSup i))
    (f : IntrinsicRealScalar (∀ i, C i) ⊥ ⊤) :
    intrinsicPositiveIntegral (fun a => ∑' i, (m i).mass (a i)) f =
      ∑' i, intrinsicPositiveIntegral (m i).mass (productRealScalarCoordinate f i) :=
  setLIntegral_tsum_antitone (fun i t => (m i).mass (f.cut t i)) fun i _ _ h =>
    booleanMeasureMass_mono (cSup i) (hcSup i) (m i) (f.antitone_cut h i)

section OriginalProduct

variable {cSup : ∀ i, (ℕ → C i) → C i} (hcSup : ∀ i a, IsLUB (range a) (cSup i a))
  (m : ∀ i, BooleanSigmaMeasureData (C i) (cSup i))

local notation "pSup" => booleanProductSup cSup
local notation "pLUB" => isLUB_booleanProductSup hcSup
set_option quotPrecheck false in
local notation "S" => IntrinsicRationalScalar (∀ i, C i) ⊥ ⊤

/-- Borel values of a product scalar are evaluated on each original coordinate. -/
theorem booleanProductScalar_value (f : S) (i : ι) {A : Set ℝ} (hA : MeasurableSet A) :
    (booleanScalarEvaluation pSup pLUB f).value A hA i =
      (booleanScalarEvaluation (cSup i) (hcSup i) (booleanProductScalarCoordinate f i)).value A hA :=
  (intrinsicScalarMap_booleanValue pSup (cSup i) pLUB (hcSup i) (booleanProductProjection i)
    (booleanProductProjection_leftOrdContinuous i) f hA).symm

/-- Scalar multiplication commutes with restriction to an original product coordinate. -/
theorem booleanProductScalarCoordinate_smul (f : S) (t : ℝ) (i : ι) :
    booleanProductScalarCoordinate (booleanScalarSmul pSup pLUB t f) i =
      booleanScalarSmul (cSup i) (hcSup i) t (booleanProductScalarCoordinate f i) := by
  unfold booleanScalarSmul
  exact intrinsicScalarMap_jointBorelApply pSup (cSup i) pLUB (hcSup i)
    (booleanProductProjection i) (booleanProductProjection_leftOrdContinuous i) _ _ _

theorem booleanProductScalarCoordinate_add (f g : S) (i : ι) :
    booleanProductScalarCoordinate (booleanScalarAdd pSup pLUB f g) i =
      booleanScalarAdd (cSup i) (hcSup i) (booleanProductScalarCoordinate f i)
        (booleanProductScalarCoordinate g i) := by
  unfold booleanScalarAdd
  exact intrinsicScalarMap_jointBorelApply_pair pSup (cSup i) pLUB (hcSup i)
    (booleanProductProjection i) (booleanProductProjection_leftOrdContinuous i) f g _ _

theorem booleanProductScalarCoordinate_sub (f g : S) (i : ι) :
    booleanProductScalarCoordinate (booleanScalarSub pSup pLUB f g) i =
      booleanScalarSub (cSup i) (hcSup i) (booleanProductScalarCoordinate f i)
        (booleanProductScalarCoordinate g i) := by
  unfold booleanScalarSub
  exact intrinsicScalarMap_jointBorelApply_pair pSup (cSup i) pLUB (hcSup i)
    (booleanProductProjection i) (booleanProductProjection_leftOrdContinuous i) f g _ _

theorem booleanProductScalarCoordinate_abs (f : S) (i : ι) :
    booleanProductScalarCoordinate (booleanScalarAbs pSup pLUB f) i =
      booleanScalarAbs (cSup i) (hcSup i) (booleanProductScalarCoordinate f i) := by
  unfold booleanScalarAbs
  exact intrinsicScalarMap_jointBorelApply pSup (cSup i) pLUB (hcSup i)
    (booleanProductProjection i) (booleanProductProjection_leftOrdContinuous i) _ _ _

/-- The product formula expressed in the direct, representation-free integral. -/
theorem booleanProductPositiveIntegral_eq_tsum (f : S) :
    booleanPositiveIntegral pSup pLUB (booleanProductMeasure m) f =
      ∑' i, booleanPositiveIntegral (cSup i) (hcSup i) (m i) (booleanProductScalarCoordinate f i) := by
  unfold booleanPositiveIntegral
  rw [show (booleanProductMeasure m).mass = fun a => ∑' i, (m i).mass (a i) from rfl,
    intrinsicProductPositiveIntegral_eq_tsum hcSup m]
  apply tsum_congr
  intro i
  apply congrArg (intrinsicPositiveIntegral (m i).mass)
  apply IntrinsicRealScalar.ext_rat
  intro q
  exact booleanProductScalar_value hcSup f i measurableSet_Ioi

/-- The modular on the original product is the sum of the coordinate modulars. -/
theorem booleanProductNakanoModular_eq_tsum (f p : S) :
    booleanNakanoModular pSup pLUB (booleanProductMeasure m) f p =
      ∑' i, booleanNakanoModular (cSup i) (hcSup i) (m i)
        (booleanProductScalarCoordinate f i) (booleanProductScalarCoordinate p i) := by
  unfold booleanNakanoModular
  rw [booleanProductPositiveIntegral_eq_tsum hcSup m]
  apply tsum_congr
  intro i
  apply congrArg (booleanPositiveIntegral (cSup i) (hcSup i) (m i))
  exact intrinsicScalarMap_jointBorelApply_pair pSup (cSup i) pLUB (hcSup i)
    (booleanProductProjection i) (booleanProductProjection_leftOrdContinuous i) f p _ _

end OriginalProduct

namespace BooleanNakanoData

variable {K : CompactNakanoRange} (B : ι → BooleanNakanoData.{v} K)

local notation "I" => booleanStoneScalarPositiveIntegral

/-- Chapter 1's product formula for rational-cut scalars in the original product,
using the same intrinsic integrals as the other integration theorems. -/
theorem productPositiveIntegral_eq_tsum (f : (product B).Scalar) :
    I (product B).countableSup (product B).isLUB_countableSup (product B).measure f =
      ∑' i, I (B i).countableSup (B i).isLUB_countableSup (B i).measure (scalarCoordinate B f i) := by
  let R := intrinsicRealScalar (product B).stoneMeasure (product B).eventIso
    (product B).eventIso_bot (product B).eventIso_top
  change intrinsicPositiveIntegral (fun a => ∑' i, (B i).measure.mass (a i)) (R f) = _
  refine (intrinsicProductPositiveIntegral_eq_tsum (fun i => (B i).isLUB_countableSup)
    (fun i => (B i).measure) (R f)).trans ?_
  apply tsum_congr
  intro i
  apply congrArg (intrinsicPositiveIntegral (B i).measure.mass)
  apply IntrinsicRealScalar.ext_rat
  intro q
  change intrinsicRealCut (product B).stoneMeasure (product B).eventIso
      (product B).eventIso_bot (product B).eventIso_top f (q : ℝ) i =
    intrinsicRealCut (B i).stoneMeasure (B i).eventIso (B i).eventIso_bot (B i).eventIso_top
      (scalarCoordinate B f i) (q : ℝ)
  rw [intrinsicRealCut_rat, intrinsicRealCut_rat]
  rfl

end BooleanNakanoData

end

end NakanoLattices
