import ConditionalKernelsNondividing.AnchorEventBoolean
import ConditionalKernelsNondividing.ConditioningTransport
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan

/-! Constructing transport of arbitrary measurable real scalars through
bounded arctan encoding in the native anchor band. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- A bounded measurable scalar times an anchor is an ACTUAL native vector.
The ambient measure may be infinite. -/
def boundedAnchorScalarProduct (a : p.Space μ) (F : Ω → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ ω, |F ω| ≤ C) : p.Space μ := by
  let f : Ω →ₘ[μ] ℝ := AEEqFun.mk (fun ω => a.1 ω * F ω)
    (a.1.measurable.mul hF).aestronglyMeasurable
  refine ⟨f, Exponent.memFinite_mono_abs ?_ (Exponent.memFinite_smul a.property C)⟩
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs f, AEEqFun.coeFn_abs (C • a.1),
    AEEqFun.coeFn_mk (fun ω => a.1 ω * F ω) (a.1.measurable.mul hF).aestronglyMeasurable,
    AEEqFun.coeFn_smul C a.1] with ω hf hg hmk hsmul
  rw [hf, hg, hmk, hsmul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hC]
  simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hbound ω) (abs_nonneg (a.1 ω))

theorem boundedAnchorScalarProduct_coe (a : p.Space μ) (F : Ω → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ ω, |F ω| ≤ C) :
    ((boundedAnchorScalarProduct a F hF C hC hbound).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => a.1 ω * F ω :=
  AEEqFun.coeFn_mk _ _

/-- Every real scalar, including an unbounded one, has a bounded native
encoding on the anchor. -/
def anchorScalarCode (a : p.Space μ) (F : Ω → ℝ) (hF : Measurable F) : p.Space μ :=
  boundedAnchorScalarProduct a (fun ω => Real.arctan (F ω)) hF.arctan (Real.pi / 2)
    (half_pos Real.pi_pos).le (fun ω => abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan (F ω)).le, (Real.arctan_lt_pi_div_two (F ω)).le⟩)

theorem anchorScalarCode_ratio (a : p.Space μ) (ha : 0 ≤ a)
    (F : Ω → ℝ) (hF : Measurable F) :
    (fun ω => (anchorScalarCode a F hF).1 ω / a.1 ω) =ᵐ[anchorMeasure μ p a.1]
      fun ω => Real.arctan (F ω) := by
  have hcoe := boundedAnchorScalarProduct_coe a (fun ω => Real.arctan (F ω)) hF.arctan
    (Real.pi / 2) (half_pos Real.pi_pos).le (fun ω => abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan (F ω)).le, (Real.arctan_lt_pi_div_two (F ω)).le⟩)
  have hw := (withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_eq hcoe
  filter_upwards [hw, ae_anchorWeight_pos a ha] with ω hω haω
  change (anchorScalarCode a F hF).1 ω = a.1 ω * Real.arctan (F ω) at hω
  rw [hω]
  exact mul_div_cancel_left₀ _ haω.ne'

theorem measurable_tan_for_anchorTransport : Measurable Real.tan := by
  rw [show Real.tan = (fun x : ℝ => Real.sin x / Real.cos x) from
    funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

/-- The constructed target scalar. The zero extension off the target
anchor is harmless modulo its finite weight. -/
def anchoredScalarImage (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (a : p.Space μ) (F : Ω → ℝ) (hF : Measurable F) : Y → ℝ :=
  fun y => Real.tan ((J (anchorScalarCode a F hF)).1 y / (J a).1 y)

theorem measurable_anchoredScalarImage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ)
    (F : Ω → ℝ) (hF : Measurable F) : Measurable (anchoredScalarImage J a F hF) :=
  measurable_tan_for_anchorTransport.comp
    ((J (anchorScalarCode a F hF)).1.measurable.div (J a).1.measurable)

/-- EVERY Borel event of the constructed scalar transports as a literal
native anchor component. No modular preservation or surjectivity is needed. -/
theorem map_anchorPart_scalarPreimage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (F : Ω → ℝ) (hF : Measurable F) {s : Set ℝ} (hs : MeasurableSet s) :
    J (Exponent.Space.indicatorPart p a (F ⁻¹' s) (hF hs)) =
      Exponent.Space.indicatorPart q (J a) (anchoredScalarImage J a F hF ⁻¹' s)
        (measurable_anchoredScalarImage J a F hF hs) := by
  let u : Fin 1 → p.Space μ := fun _ => anchorScalarCode a F hF
  let T : Set (Fin 1 → ℝ) := (fun z => Real.tan (z 0)) ⁻¹' s
  have hT : MeasurableSet T :=
    (measurable_tan_for_anchorTransport.comp (measurable_pi_apply 0)) hs
  have he : F ⁻¹' s =ᵐ[anchorMeasure μ p a.1] anchoredRatios a u ⁻¹' T := by
    filter_upwards [anchorScalarCode_ratio a ha F hF] with ω hω
    apply propext
    change F ω ∈ s ↔ Real.tan ((anchorScalarCode a F hF).1 ω / a.1 ω) ∈ s
    rw [hω, Real.tan_arctan]
  have hpart := (indicatorPart_eq_iff_ae_anchorMeasure a (hF hs)
    (measurable_anchoredRatios a u hT)).mpr he
  rw [hpart, map_anchorPart_ratioPreimage_between J a ha u hT]
  rfl

/-- The SAME constructed scalar transports every actual Boolean event
class through the established complete-lattice embedding. -/
theorem anchorEventMap_scalarPreimage
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)
    (F : Ω → ℝ) (hF : Measurable F) {s : Set ℝ} (hs : MeasurableSet s) :
    anchorEventMap J a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1) (F ⁻¹' s) (hF hs)) =
      MeasureAlgebra.ofSet (anchorMeasure ν q (J a).1) (anchoredScalarImage J a F hF ⁻¹' s)
        (measurable_anchoredScalarImage J a F hF hs) := by
  apply anchorComponentValue_injective (J a) (nakanoIsometry_map_nonneg ha)
  rw [anchorComponentValue_anchorEventMap J a ha, anchorComponentValue_ofSet,
    anchorComponentValue_ofSet]
  exact map_anchorPart_scalarPreimage J a ha F hF hs

end

end ConditionalKernelsNondividing
