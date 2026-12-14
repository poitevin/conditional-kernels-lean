import GurarijBanachLattice.Foundations.OrderUnitGauge
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Realize a positive functional in the existing Kakutani coordinates. -/

namespace Axioms2

open GurarijBanachLattice MeasureTheory
open scoped CompactlySupported

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
  (u : E) (hu : IsStrongOrderUnit u)

private abbrev K := OrderUnitCharacter u hu
private abbrev U := OrderUnitNormed u hu

/-- The canonical continuous-function coordinates of the order-unit space. -/
def orderUnitCoordinates : U u hu →L[ℝ] C(K u hu, ℝ) :=
  (orderUnitCanonicalAlgebraicRepresentation u hu).representation.toLinearIsometry.toContinuousLinearMap

theorem orderUnitCoordinates_denseRange : DenseRange (orderUnitCoordinates u hu) :=
  (orderUnitCanonicalAlgebraicRepresentation u hu).denseRange u hu

theorem orderUnitCoordinates_abs (x : U u hu) :
    orderUnitCoordinates u hu |x| = |orderUnitCoordinates u hu x| :=
  (orderUnitCanonicalAlgebraicRepresentation u hu).representation.map_latticeAbs x

theorem orderUnitCoordinates_unit :
    orderUnitCoordinates u hu (⟨u⟩ : U u hu) = 1 :=
  (orderUnitCanonicalAlgebraicRepresentation u hu).map_orderUnit

private theorem orderUnitCoordinates_isometry : Isometry (orderUnitCoordinates u hu) :=
  (orderUnitCanonicalAlgebraicRepresentation u hu).representation.toLinearIsometry.isometry

private def orderUnitFunctional (φ : E →L[ℝ] ℝ) : U u hu →L[ℝ] ℝ :=
  ({
    toFun := fun x => φ x.toOriginal
    map_add' := by intro x y; exact φ.map_add _ _
    map_smul' := by intro r x; exact φ.map_smul r _
  } : U u hu →ₗ[ℝ] ℝ).mkContinuous (‖φ‖ * ‖u‖) (fun x => by
    calc
      ‖φ x.toOriginal‖ ≤ ‖φ‖ * ‖x.toOriginal‖ := φ.le_opNorm _
      _ ≤ (‖φ‖ * ‖u‖) * ‖x‖ := by
        rw [mul_assoc, OrderUnitNormed.norm_eq]
        exact mul_le_mul_of_nonneg_left (norm_le_norm_unit_mul_orderUnitSeminorm u hu _) (norm_nonneg _))

/-- Extend a continuous real functional through the dense Kakutani map. -/
def orderUnitCoordinateFunctional (φ : E →L[ℝ] ℝ) : C(K u hu, ℝ) →L[ℝ] ℝ :=
  (orderUnitFunctional u hu φ).extend (orderUnitCoordinates u hu)

@[simp]
theorem orderUnitCoordinateFunctional_apply (φ : E →L[ℝ] ℝ) (x : U u hu) :
    orderUnitCoordinateFunctional u hu φ (orderUnitCoordinates u hu x) = φ x.toOriginal := by
  exact ContinuousLinearMap.extend_eq (orderUnitFunctional u hu φ)
    (orderUnitCoordinates_denseRange u hu) (orderUnitCoordinates_isometry u hu).isUniformInducing x

theorem orderUnitCoordinateFunctional_nonneg (φ : E →L[ℝ] ℝ)
    (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) {g : C(K u hu, ℝ)} (hg : 0 ≤ g) :
    0 ≤ orderUnitCoordinateFunctional u hu φ g := by
  let F := orderUnitCoordinateFunctional u hu φ
  have hpos (g : C(K u hu, ℝ)) : 0 ≤ F |g| := by
    refine (orderUnitCoordinates_denseRange u hu).induction_on g ?_ ?_
    · have hlip : LipschitzWith 1 (fun g : C(K u hu, ℝ) => |g|) := by
        apply LipschitzWith.mk_one
        intro f g
        apply (ContinuousMap.dist_le dist_nonneg).mpr
        intro t
        change dist |f t| |g t| ≤ dist f g
        have h : dist |f t| |g t| ≤ dist (f t) (g t) := by
          simpa only [dist_eq_norm] using norm_abs_sub_abs (f t) (g t)
        exact h.trans (ContinuousMap.dist_apply_le_dist t)
      exact isClosed_le continuous_const (F.continuous.comp hlip.continuous)
    · intro x
      change 0 ≤ orderUnitCoordinateFunctional u hu φ |orderUnitCoordinates u hu x|
      rw [← orderUnitCoordinates_abs, orderUnitCoordinateFunctional_apply, OrderUnitNormed.toOriginal_abs]
      exact hφ _ (abs_nonneg _)
  simpa only [abs_of_nonneg hg] using hpos g

variable [MeasurableSpace (K u hu)] [BorelSpace (K u hu)]

private def orderUnitPositiveFunctional (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    C_c(K u hu, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    (orderUnitCoordinateFunctional u hu φ).toLinearMap.comp
      ({ toFun := CompactlySupportedContinuousMap.toContinuousMap
         map_add' := by intros; rfl
         map_smul' := by intros; rfl } : C_c(K u hu, ℝ) →ₗ[ℝ] C(K u hu, ℝ))
  monotone' := by
    intro f g hfg
    let F := orderUnitCoordinateFunctional u hu φ
    change F f.toContinuousMap ≤ F g.toContinuousMap
    apply sub_nonneg.mp
    rw [← map_sub]
    exact orderUnitCoordinateFunctional_nonneg u hu φ hφ (sub_nonneg.mpr hfg)

/-- The finite regular measure induced by the positive functional in the
canonical order-unit coordinates. -/
def orderUnitMeasure (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    Measure (K u hu) :=
  RealRMK.rieszMeasure (orderUnitPositiveFunctional u hu φ hφ)

instance (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    IsFiniteMeasure (orderUnitMeasure u hu φ hφ) := by
  unfold orderUnitMeasure
  infer_instance

instance (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    (orderUnitMeasure u hu φ hφ).Regular := by
  unfold orderUnitMeasure
  infer_instance

theorem integral_orderUnitMeasure (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x)
    (g : C(K u hu, ℝ)) :
    ∫ t, g t ∂orderUnitMeasure u hu φ hφ = orderUnitCoordinateFunctional u hu φ g := by
  exact RealRMK.integral_rieszMeasure (orderUnitPositiveFunctional u hu φ hφ)
    (CompactlySupportedContinuousMap.continuousMapEquiv g)

theorem integral_orderUnitCoordinates (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x)
    (x : U u hu) :
    ∫ t, orderUnitCoordinates u hu x t ∂orderUnitMeasure u hu φ hφ = φ x.toOriginal := by
  rw [integral_orderUnitMeasure, orderUnitCoordinateFunctional_apply]

theorem orderUnitMeasure_real_univ (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    (orderUnitMeasure u hu φ hφ).real Set.univ = φ u := by
  have h := integral_orderUnitCoordinates u hu φ hφ (⟨u⟩ : U u hu)
  rw [orderUnitCoordinates_unit] at h
  simpa [MeasureTheory.integral_const] using h

/-- C(K) coordinates viewed in the finite-measure L¹ space. -/
def orderUnitToL1 (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    U u hu →L[ℝ] Lp ℝ 1 (orderUnitMeasure u hu φ hφ) :=
  (ContinuousMap.toLp 1 (orderUnitMeasure u hu φ hφ) ℝ).comp (orderUnitCoordinates u hu)

theorem orderUnitToL1_denseRange (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    DenseRange (orderUnitToL1 u hu φ hφ) :=
  (ContinuousMap.toLp_denseRange (E := ℝ) (orderUnitMeasure u hu φ hφ) ℝ ENNReal.one_ne_top).comp
    (orderUnitCoordinates_denseRange u hu) (ContinuousLinearMap.continuous _)

theorem orderUnitToL1_abs (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x)
    (x : U u hu) :
    orderUnitToL1 u hu φ hφ |x| = |orderUnitToL1 u hu φ hφ x| := by
  let μ := orderUnitMeasure u hu φ hφ
  change ContinuousMap.toLp 1 μ ℝ (orderUnitCoordinates u hu |x|) =
    |ContinuousMap.toLp 1 μ ℝ (orderUnitCoordinates u hu x)|
  rw [orderUnitCoordinates_abs]
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ |orderUnitCoordinates u hu x|,
    ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ (orderUnitCoordinates u hu x),
    Lp.coeFn_abs (ContinuousMap.toLp 1 μ ℝ (orderUnitCoordinates u hu x))] with t ht ht' habs
  rw [ht, habs, ht']
  rfl

theorem orderUnitToL1_unit (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x) :
    orderUnitToL1 u hu φ hφ (⟨u⟩ : U u hu) = Lp.const 1 (orderUnitMeasure u hu φ hφ) 1 := by
  let μ := orderUnitMeasure u hu φ hφ
  change ContinuousMap.toLp 1 μ ℝ (orderUnitCoordinates u hu (⟨u⟩ : U u hu)) = Lp.const 1 μ 1
  rw [orderUnitCoordinates_unit]
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ (1 : C(K u hu, ℝ)),
    Lp.coeFn_const (p := 1) (μ := μ) (1 : ℝ)] with t ht ht'
  rw [ht, ht']
  rfl

theorem norm_orderUnitToL1 (φ : E →L[ℝ] ℝ) (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x)
    (x : U u hu) :
    ‖orderUnitToL1 u hu φ hφ x‖ = φ |x.toOriginal| := by
  let μ := orderUnitMeasure u hu φ hφ
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ t, |orderUnitCoordinates u hu x| t ∂μ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ
        (orderUnitCoordinates u hu x)] with t ht
      change ‖(ContinuousMap.toLp 1 μ ℝ (orderUnitCoordinates u hu x)) t‖ =
        (|orderUnitCoordinates u hu x| : C(K u hu, ℝ)) t
      rw [ht, Real.norm_eq_abs]
      rfl
    _ = φ |x.toOriginal| := by
      rw [← orderUnitCoordinates_abs, integral_orderUnitCoordinates, OrderUnitNormed.toOriginal_abs]

end
end Axioms2
