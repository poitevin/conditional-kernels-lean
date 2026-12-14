import NakanoLattices.MeasureAlgebras.BooleanNakanoPositiveParts
import NakanoLattices.Reconstruction.ModelOrderBandSimpleModular
import NakanoLattices.Reconstruction.OrderBandScalarApproximation

/-! Surjectivity onto the original Boolean scalars of finite modular. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Set
open ContinuousLogic Nakano.ContinuousLogic BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

variable (u : ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)) (hu : 0 ≤ u)
include hM u hu

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "U" => (principalBandSublattice u hu).Space
local notation "Θ" => modelPrincipalBandScalingModular hM u hu
local notation "unit" => principalBandUnit u hu
local notation "ν" => modelOrderBandMeasureData hM u hu
local notation "p" => modelOrderBandExponent hM u hu
local notation "coord" => modelOrderBand_cutScalar hM u hu

local instance : RealBanachLattice U := (principalBandSublattice u hu).spaceRealBanachLattice

local instance : ConditionallyCompleteLattice U :=
  conditionallyCompleteLatticeOfDisjointSequences
    (principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu)

attribute [local instance] BandEvents.orderCompleteBooleanAlgebra

local notation "joinSeq" => fun a : ℕ → BandEvents U => ⨆ i, a i
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "S" => IntrinsicRationalScalar (BandEvents U) ⊥ ⊤
local notation "modular" => fun f => booleanNakanoModular joinSeq joinLUB ν f p
local notation "zero" => booleanScalarConst joinSeq joinLUB 0

private theorem modelOrderBand_modular_add_ge {x y : U} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Θ).value x + (Θ).value y ≤ (Θ).value (x + y) := by
  have hzero {z : U} (hz : 0 ≤ z) : zero ≤ coord z := by
    rw [← modelOrderBand_cutScalar_zero hM u hu]
    exact modelOrderBand_cutScalar_mono hM u hu hz
  have h := booleanNakanoModular_add_ge joinSeq joinLUB ν (coord x) (coord y) p (hzero hx) (hzero hy)
  rw [← modelOrderBand_cutScalar_add hM u hu x y, modelOrderBand_modular hM u hu x,
    modelOrderBand_modular hM u hu y, modelOrderBand_modular hM u hu (x + y),
    ← ENNReal.ofReal_add ((Θ).nonneg x) ((Θ).nonneg y),
    ENNReal.ofReal_le_ofReal_iff ((Θ).nonneg (x + y))] at h
  exact h

private theorem modelOrderBand_cauchySeq_of_modular_limit (x : ℕ → U) (hx : ∀ n, 0 ≤ x n)
    (hmono : Monotone x) {a : ℝ} (hlim : Tendsto (fun n => (Θ).value (x n)) atTop (𝓝 a)) :
    CauchySeq x := by
  have hmodmono : Monotone (fun n => (Θ).value (x n)) := by
    intro i j hij
    apply (Θ).monotone_abs
    rw [abs_of_nonneg (hx i), abs_of_nonneg (hx j)]
    exact hmono hij
  have hub (n : ℕ) : (Θ).value (x n) ≤ a := hmodmono.ge_of_tendsto hlim n
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  let b := max (t⁻¹ ^ I.lower) (t⁻¹ ^ I.upper)
  have hb : 0 < b := (Real.rpow_pos_of_pos (inv_pos.mpr ht) _).trans_le (le_max_left _ _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim b⁻¹ (inv_pos.mpr hb)
  have herr := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hub N)), neg_sub] at herr
  refine ⟨N, fun n hn => ?_⟩
  let v := x n - x N
  have hv : 0 ≤ v := sub_nonneg.mpr (hmono hn)
  have hsum := modelOrderBand_modular_add_ge hM u hu (hx N) hv
  have he : x N + v = x n := by dsimp only [v]; abel
  rw [he] at hsum
  have htail : (Θ).value v ≤ b⁻¹ := by
    have hle : (Θ).value (x N) + (Θ).value v ≤ a := hsum.trans (hub n)
    exact (show (Θ).value v ≤ a - (Θ).value (x N) by linarith).trans herr.le
  have hscaled : (Θ).value (t⁻¹ • v) ≤ 1 := calc
    _ ≤ b * (Θ).value v := ((Θ).power_window t⁻¹ (inv_pos.mpr ht) v).2
    _ ≤ b * b⁻¹ := mul_le_mul_of_nonneg_left htail hb.le
    _ = 1 := mul_inv_cancel₀ hb.ne'
  have hnorm : ‖v‖ ≤ t := by
    apply (modelOrderBand_norm_le_iff_modular_inv_smul_le_one hM u hu v ht).mpr
    rw [← modelOrderBand_cutScalar_smul_of_pos hM u hu v (inv_pos.mpr ht),
      modelOrderBand_modular hM u hu, ENNReal.ofReal_le_one]
    exact hscaled
  have hdist : dist (x n) (x N) = ‖v‖ := by
    change dist (x n).1 (x N).1 = ‖(x n).1 - (x N).1‖
    exact dist_eq_norm _ _
  exact (hdist.trans_le hnorm).trans_lt (half_lt_self hε)

/-- An arbitrary nonnegative scalar of finite modular is the coordinate of
a nonnegative vector in the original principal band. -/
theorem modelOrderBand_exists_cutScalar_eq_of_nonnegative (f : S) (hf : zero ≤ f)
    (hfin : modular f < ∞) : ∃ x : U, 0 ≤ x ∧ coord x = f := by
  obtain ⟨x, hx, hmono, hsup⟩ := BandEvents.exists_monotoneSimple_preimages
    unit hu (modelBandUnit_weak hM u hu) f hf
  have hnonneg (n : ℕ) : 0 ≤ x n := (hx n).nonneg hu
  have hzero (n : ℕ) : zero ≤ coord (x n) := by
    rw [← modelOrderBand_cutScalar_zero hM u hu]
    exact modelOrderBand_cutScalar_mono hM u hu (hnonneg n)
  have hlim := booleanNakanoModular_tendsto_of_monotone joinSeq joinLUB ν p
    (fun n => coord (x n)) hzero ((modelOrderBand_cutScalar_mono hM u hu).comp hmono) hsup
  have hreal := (ENNReal.tendsto_toReal hfin.ne).comp hlim
  change Tendsto (fun n => (modular (coord (x n))).toReal) atTop (𝓝 (modular f).toReal) at hreal
  simp only [modelOrderBand_modular_toReal hM u hu] at hreal
  letI : CompleteSpace U := by
    apply IsComplete.completeSpace_coe
    exact (principalBandSublattice u hu).toClosedSubmodule.isClosed.isComplete
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (modelOrderBand_cauchySeq_of_modular_limit hM u hu x hnonneg hmono hreal)
  have hsup_z := isLUB_of_tendsto_atTop hmono hz
  exact ⟨z, (hnonneg 0).trans (hsup_z.1 (mem_range_self 0)),
    (modelOrderBand_cutScalar_isLUB hM u hu x hsup_z).unique hsup⟩

/-- The original band coordinates have every Boolean scalar of finite modular
in their image, including signed scalars. -/
theorem modelOrderBand_exists_cutScalar_eq (f : S) (hfin : modular f < ∞) :
    ∃ x : U, coord x = f := by
  obtain ⟨g, h, hg, hh, he, hgfin, hhfin⟩ := exists_booleanNakano_nonnegativeParts joinSeq joinLUB ν f p
  obtain ⟨x, _, hx⟩ := modelOrderBand_exists_cutScalar_eq_of_nonnegative hM u hu g hg (hgfin.trans_lt hfin)
  obtain ⟨y, _, hy⟩ := modelOrderBand_exists_cutScalar_eq_of_nonnegative hM u hu h hh (hhfin.trans_lt hfin)
  exact ⟨x - y, (modelOrderBand_cutScalar_sub hM u hu x y).trans ((congrArg₂ _ hx hy).trans he)⟩

/-- The original coordinates preserve scalar multiplication at every real scalar. -/
theorem modelOrderBand_cutScalar_smul (x : U) (t : ℝ) :
    coord (t • x) = booleanScalarSmul joinSeq joinLUB t (coord x) := by
  let a : Fin 1 → S := fun _ => coord x
  let β := intrinsicJointBorel joinSeq joinLUB a
  let X : (Fin 1 → ℝ) → ℝ := Function.eval 0
  have hX : Measurable X := measurable_pi_apply 0
  have hx : (coordinateScalar β joinLUB X hX).toRational = coord x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB a 0)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hvec : t • x = -((-t) • x) := by rw [← neg_smul, neg_neg]
    have hneg : coord (-((-t) • x)) = booleanScalarNeg joinSeq joinLUB (coord ((-t) • x)) :=
      BandEvents.cutScalar_neg unit hu (modelBandUnit_weak hM u hu) ((-t) • x)
    rw [hvec, hneg, modelOrderBand_cutScalar_smul_of_pos hM u hu x (neg_pos.mpr ht), ← hx,
      booleanScalarSmul_coordinate, booleanScalarNeg_coordinate, booleanScalarSmul_coordinate]
    apply IntrinsicRationalScalar.ext
    intro q
    change β.value ((fun z => -((-t) * X z)) ⁻¹' Ioi (q : ℝ)) ((hX.const_mul (-t)).neg measurableSet_Ioi) =
      β.value ((fun z => t * X z) ⁻¹' Ioi (q : ℝ)) ((hX.const_mul t) measurableSet_Ioi)
    congr 1
    ext z
    simp only [mem_preimage, mem_Ioi, neg_mul, neg_neg]
  · rw [zero_smul, modelOrderBand_cutScalar_zero hM u hu, ← hx, booleanScalarSmul_coordinate,
      booleanScalarConst_coordinate joinSeq joinLUB β]
    apply IntrinsicRationalScalar.ext
    intro q
    change β.value ((fun _ => (0 : ℝ)) ⁻¹' Ioi (q : ℝ)) (measurable_const measurableSet_Ioi) =
      β.value ((fun z => 0 * X z) ⁻¹' Ioi (q : ℝ)) ((hX.const_mul 0) measurableSet_Ioi)
    congr 1
    ext z
    simp only [mem_preimage, mem_Ioi, zero_mul]
  · exact modelOrderBand_cutScalar_smul_of_pos hM u hu x ht

/-- The cut coordinates furnish a bijection onto the finite-modular scalars on
the original algebra. Addition, order, modular and distance are the direct cut formulas. -/
def modelOrderBand_finiteModularEquiv : U ≃ {f : S // modular f < ∞} :=
  Equiv.ofBijective (fun x => ⟨coord x, by
      change booleanNakanoModular joinSeq joinLUB ν (coord x) p < ∞
      rw [modelOrderBand_modular hM u hu]
      exact ENNReal.ofReal_lt_top⟩)
    ⟨fun _ _ h => modelOrderBand_cutScalar_injective hM u hu (congrArg Subtype.val h), by
      intro f
      obtain ⟨x, hx⟩ := modelOrderBand_exists_cutScalar_eq hM u hu f.1 f.2
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp] theorem modelOrderBand_finiteModularEquiv_apply (x : U) :
    (modelOrderBand_finiteModularEquiv hM u hu x).1 = coord x := rfl

end
end NakanoLattices
