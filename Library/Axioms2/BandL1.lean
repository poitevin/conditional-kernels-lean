import Axioms2.OrderUnitMeasure
import Axioms2.PrincipalBandFunctional
import Axioms2.PrincipalIdeal
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Represent a Banach lattice with order-continuous norm and a weak unit
as a solid ideal of a finite-measure L¹. -/

namespace Axioms2

open GurarijBanachLattice MeasureTheory Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

variable (u : E) (hu : 0 ≤ u)

private abbrev unit := principalIdealUnit u
private abbrev strong : IsStrongOrderUnit (principalIdealUnit u) := isStrongOrderUnit_principalIdealUnit hu

/-- The character spectrum of the bounded principal ideal. -/
abbrev BandSpectrum : Type _ := OrderUnitCharacter (unit u) (strong u hu)

variable [MeasurableSpace (BandSpectrum u hu)] [BorelSpace (BandSpectrum u hu)]

variable (φ : StrongDual ℝ E) (hφ : IsPositiveContinuousLinearFunctional φ)

private abbrev incl : PrincipalIdealSpace u →L[ℝ] E := (LatticeIdeal.principal u).toSubmodule.subtypeL
private theorem isometry_incl : Isometry (incl u) := fun _ _ => rfl

local instance : IsUniformAddGroup (PrincipalIdealSpace u) :=
  (isometry_incl u).isUniformInducing.isUniformAddGroup (incl u)

private abbrev φI : PrincipalIdealSpace u →L[ℝ] ℝ := φ.comp (incl u)
include hφ in
private theorem φI_pos (x : PrincipalIdealSpace u) (hx : 0 ≤ x) : 0 ≤ φI u φ x :=
  hφ x.val hx

/-- Control measure obtained from the restriction of the faithful functional
to the bounded principal ideal. -/
def bandControlMeasure : Measure (BandSpectrum u hu) :=
  orderUnitMeasure (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ)

instance : IsFiniteMeasure (bandControlMeasure u hu φ hφ) := by
  unfold bandControlMeasure
  infer_instance

private abbrev L1 := Lp ℝ 1 (bandControlMeasure u hu φ hφ)

private def toGauge : PrincipalIdealSpace u →ₗ[ℝ] OrderUnitNormed (unit u) (strong u hu) where
  toFun x := ⟨x⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

set_option maxHeartbeats 600000 in
private def idealL1 : PrincipalIdealSpace u →L[ℝ] L1 u hu φ hφ :=
  ((orderUnitToL1 (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ)).toLinearMap.comp
    (toGauge u hu)).mkContinuous ‖φ‖ fun x => by
    change ‖orderUnitToL1 (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ) ⟨x⟩‖ ≤ _
    rw [norm_orderUnitToL1]
    change φ |x.val| ≤ ‖φ‖ * ‖x.val‖
    have hop := φ.le_opNorm (|x.val|)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, norm_abs_eq_norm] using hop)

private theorem idealL1_abs (x : PrincipalIdealSpace u) :
    idealL1 u hu φ hφ |x| = |idealL1 u hu φ hφ x| :=
  orderUnitToL1_abs (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ) ⟨x⟩

private theorem idealL1_norm (x : PrincipalIdealSpace u) :
    ‖idealL1 u hu φ hφ x‖ = φ |x.val| :=
  norm_orderUnitToL1 (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ) ⟨x⟩

private theorem idealL1_unit :
    idealL1 u hu φ hφ (unit u) = Lp.const 1 (bandControlMeasure u hu φ hφ) (1 : ℝ) :=
  orderUnitToL1_unit (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ)

private theorem idealL1_denseRange : DenseRange (idealL1 u hu φ hφ) := by
  apply (orderUnitToL1_denseRange (unit u) (strong u hu) (φI u φ) (φI_pos u φ hφ)).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x.toOriginal, rfl⟩

/-- Extend the principal-ideal coordinate map in the original lattice norm. -/
def bandL1 : E →L[ℝ] L1 u hu φ hφ :=
  (idealL1 u hu φ hφ).extend (incl u)

variable {u} (h : DisjointSequencesAreNormNull E) (hband : ∀ x : E, x ∈ principalBand u)

omit [MeasurableSpace (BandSpectrum u hu)] [BorelSpace (BandSpectrum u hu)] in
include hu h hband in
private theorem denseRange_incl : DenseRange (incl u) := by
  intro x
  have hrange : Set.range (incl u) = (LatticeIdeal.principal u : Set E) :=
    Subtype.range_coe
  rw [hrange, closure_principalIdeal_eq_principalBand h hu]
  exact hband x

include h hband in
private theorem bandL1_incl (x : PrincipalIdealSpace u) :
    bandL1 u hu φ hφ x.val = idealL1 u hu φ hφ x := by
  exact ContinuousLinearMap.extend_eq (idealL1 u hu φ hφ) (denseRange_incl hu h hband)
    (isometry_incl u).isUniformInducing x

include h hband in
theorem bandL1_denseRange : DenseRange (bandL1 u hu φ hφ) := by
  apply (idealL1_denseRange u hu φ hφ).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, bandL1_incl hu φ hφ h hband x⟩

include h hband in
theorem bandL1_unit : bandL1 u hu φ hφ u = Lp.const 1 (bandControlMeasure u hu φ hφ) (1 : ℝ) := by
  rw [← idealL1_unit u hu φ hφ]
  exact bandL1_incl hu φ hφ h hband (unit u)

private theorem continuous_latticeAbs {F : Type*} [NormedAddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] : Continuous (fun x : F => |x|) := by
  change Continuous (fun x : F => x ⊔ -x)
  exact continuous_id.sup continuous_neg

include h hband in
theorem bandL1_abs (x : E) : bandL1 u hu φ hφ |x| = |bandL1 u hu φ hφ x| := by
  let J := bandL1 u hu φ hφ
  refine (denseRange_incl hu h hband).induction_on x ?_ ?_
  · exact isClosed_eq (J.continuous.comp continuous_latticeAbs)
      (continuous_latticeAbs.comp J.continuous)
  · intro y
    change J (|y| : PrincipalIdealSpace u).val = |J y.val|
    rw [bandL1_incl hu φ hφ h hband, bandL1_incl hu φ hφ h hband, idealL1_abs]

include h hband in
theorem bandL1_norm (x : E) : ‖bandL1 u hu φ hφ x‖ = φ |x| := by
  let J := bandL1 u hu φ hφ
  refine (denseRange_incl hu h hband).induction_on x ?_ ?_
  · exact isClosed_eq J.continuous.norm (φ.continuous.comp continuous_latticeAbs)
  · intro y
    change ‖J y.val‖ = φ |y.val|
    rw [bandL1_incl hu φ hφ h hband, idealL1_norm]

variable (hfaith : ∀ x : E, 0 ≤ x → x ∈ principalBand u → φ x = 0 → x = 0)

include h hband hfaith in
theorem bandL1_injective : Function.Injective (bandL1 u hu φ hφ) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : bandL1 u hu φ hφ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm := bandL1_norm hu φ hφ h hband (x - y)
  rw [hz, norm_zero] at hnorm
  have hzabs := hfaith _ (abs_nonneg (x - y)) (hband _) hnorm.symm
  exact le_antisymm ((le_abs_self _).trans_eq hzabs)
    (neg_nonpos.mp ((neg_le_abs _).trans_eq hzabs))

include h hband in
/-- The ambient coordinate map preserves the vector-lattice operations. -/
def bandL1LatticeMap : LatticeLinearMap E (L1 u hu φ hφ) where
  toLinearMap := (bandL1 u hu φ hφ).toLinearMap
  map_latticeAbs' := bandL1_abs hu φ hφ h hband

include h hband hfaith in
/-- The full coordinate range is solid in L¹. Clamping approximants in the
source lattice keeps them in the order interval where the control
functional provides uniform norm convergence. -/
theorem bandL1_solid_range {x : E} {g : L1 u hu φ hφ}
    (hg : |g| ≤ |bandL1 u hu φ hφ x|) : g ∈ Set.range (bandL1 u hu φ hφ) := by
  let J := bandL1 u hu φ hφ
  let Jlat := bandL1LatticeMap hu φ hφ h hband
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.mp (bandL1_denseRange hu φ hφ h hband g)
  choose z hz using hf
  have hzlim : Tendsto (fun n => J (z n)) atTop (𝓝 g) := hlim.congr (fun n => (hz n).symm)
  let q (n : ℕ) : E := (z n ⊓ |x|) ⊔ -|x|
  have hq_abs (n : ℕ) : |q n| ≤ |x| := by
    apply abs_le'.mpr
    constructor
    · exact sup_le inf_le_right ((neg_nonpos.mpr (abs_nonneg x)).trans (abs_nonneg x))
    · exact neg_le.mp le_sup_right
  have hJq (n : ℕ) : J (q n) = (J (z n) ⊓ |J x|) ⊔ -|J x| := by
    change Jlat ((z n ⊓ |x|) ⊔ -|x|) = (Jlat (z n) ⊓ |Jlat x|) ⊔ -|Jlat x|
    rw [Jlat.map_sup, Jlat.map_inf, Jlat.map_neg, Jlat.map_latticeAbs]
  have hq_lim : Tendsto (fun n => J (q n)) atTop (𝓝 g) := by
    let clamp (y : L1 u hu φ hφ) := (y ⊓ |J x|) ⊔ -|J x|
    have hcont : Continuous clamp := (continuous_id.inf continuous_const).sup continuous_const
    have h := hcont.continuousAt.tendsto.comp hzlim
    change Tendsto (fun n => (J (z n) ⊓ |J x|) ⊔ -|J x|) atTop (𝓝 ((g ⊓ |J x|) ⊔ -|J x|)) at h
    rw [inf_eq_left.mpr ((le_abs_self g).trans hg),
      sup_eq_left.mpr (neg_le.mp ((neg_le_abs g).trans hg))] at h
    exact h.congr (fun n => (hJq n).symm)
  let v := |x| + |x|
  have hv : 0 ≤ v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hq_cauchy : CauchySeq q := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hcontrol⟩ :=
      norm_small_of_principalBand_functional_small h hφ hfaith hv (hband v) ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hq_lim.cauchySeq δ hδ
    refine ⟨N, fun n hn m hm => ?_⟩
    have hδnm := hN n hn m hm
    change dist (J (q n)) (J (q m)) < δ at hδnm
    rw [dist_eq_norm, ← map_sub, bandL1_norm hu φ hφ h hband] at hδnm
    have hbounded : |q n - q m| ≤ v := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hq_abs n) (hq_abs m))
    simpa only [dist_eq_norm, norm_abs_eq_norm] using
      hcontrol _ (abs_nonneg _) hbounded hδnm
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hq_cauchy
  exact ⟨a, tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp ha) hq_lim⟩

end
end Axioms2
