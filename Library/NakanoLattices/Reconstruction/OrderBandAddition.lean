import NakanoLattices.Reconstruction.OrderBandScalarOperations
import NakanoLattices.Reconstruction.OrderBandPartition

/-! Addition in the rational-cut coordinates of the original bands. -/

namespace NakanoLattices.BandEvents

open Axioms2 ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] orderCompleteBooleanAlgebra

/-- Projecting to a subband of the upper cut bounds the vector below by
the threshold times the projected anchor. -/
theorem smul_projection_le_of_le_upperCut {u x : E} {q : ℚ} {A : BandEvents E}
    (hA : A ≤ upperCut u x q) :
    (q : ℝ) • A.isProjectionBand.projection u ≤ A.isProjectionBand.projection x := by
  let z := x - (q : ℝ) • u
  let P := A.isProjectionBand.projection
  have hzero : P z⁻ = 0 := by
    apply (A.isProjectionBand.projection_eq_zero_iff _).mpr
    intro w hw
    exact ((mem_principalBand_iff.mp (hA hw)) z⁻ (LatticeDisjoint.posPart_negPart z).symm).symm
  have hz : 0 ≤ P z := calc
    0 ≤ P z⁺ := by simpa only [map_zero] using A.projection_monotone (posPart_nonneg z)
    _ = P (z⁺ - z⁻) := by rw [map_sub, hzero, sub_zero]
    _ = _ := congrArg P (posPart_sub_negPart z)
  change 0 ≤ P (x - (q : ℝ) • u) at hz
  rw [map_sub, map_smul, sub_nonneg] at hz
  exact hz

/-- Projecting to a subband of the complement of the upper cut bounds the
vector above by the threshold times the projected anchor. -/
theorem projection_le_smul_of_le_upperCut_compl {u x : E} {q : ℚ} {A : BandEvents E}
    (hA : A ≤ (upperCut u x q)ᶜ) :
    A.isProjectionBand.projection x ≤ (q : ℝ) • A.isProjectionBand.projection u := by
  let z := x - (q : ℝ) • u
  let P := A.isProjectionBand.projection
  have hzero : P z⁺ = 0 := by
    apply (A.isProjectionBand.projection_eq_zero_iff _).mpr
    intro w hw
    exact (hA hw (generator_mem_principalBand z⁺)).symm
  have hz : P z ≤ 0 := (A.projection_monotone (le_posPart z)).trans_eq hzero
  change P (x - (q : ℝ) • u) ≤ 0 at hz
  rw [map_sub, map_smul, sub_nonpos] at hz
  exact hz

private theorem inf_compl_cuts_inf_sum_eq_bot {u : E} (hu : 0 ≤ u)
    (hweak : ∀ w : E, LatticeDisjoint w u → w = 0) (x y : E) {r s t : ℚ} (hst : r + s < t) :
    (upperCut u x r)ᶜ ⊓ (upperCut u y s)ᶜ ⊓ upperCut u (x + y) t = ⊥ := by
  let A := (upperCut u x r)ᶜ ⊓ (upperCut u y s)ᶜ ⊓ upperCut u (x + y) t
  let P := A.isProjectionBand.projection
  have hx : P x ≤ (r : ℝ) • P u :=
    projection_le_smul_of_le_upperCut_compl (inf_le_left.trans inf_le_left)
  have hy : P y ≤ (s : ℝ) • P u :=
    projection_le_smul_of_le_upperCut_compl (inf_le_left.trans inf_le_right)
  have hxy : (t : ℝ) • P u ≤ P (x + y) := smul_projection_le_of_le_upperCut inf_le_right
  have hle : (t : ℝ) • P u ≤ ((r : ℝ) + (s : ℝ)) • P u := by
    rw [map_add] at hxy
    rw [add_smul]
    exact hxy.trans (add_le_add hx hy)
  let δ : ℝ := (t : ℝ) - ((r : ℝ) + (s : ℝ))
  have hδ : 0 < δ := sub_pos.mpr (by exact_mod_cast hst)
  have hPu : 0 ≤ P u := by simpa only [map_zero] using A.projection_monotone hu
  have hzero : δ • P u = 0 := le_antisymm (by
    change ((t : ℝ) - ((r : ℝ) + (s : ℝ))) • P u ≤ 0
    rw [sub_smul, sub_nonpos]
    exact hle) (smul_nonneg hδ.le hPu)
  have hanchor : P u = 0 := (smul_eq_zero.mp hzero).resolve_left hδ.ne'
  exact (positiveProjection_eq_zero_iff hu hweak A).mp
    ((projection_apply_of_nonneg A hu).symm.trans hanchor)

local notation "joins" => fun a : ℕ → BandEvents E => ⨆ n, a n
local notation "joinsLUB" => fun _ => isLUB_iSup

/-- In any joint evaluation of the three cut scalars, the sum coordinate cannot
exceed the sum of the first two coordinates on a nonzero event. -/
private theorem coordinate_sum_violation_eq_bot {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z (BandEvents E) joins) {u : E} (hu : 0 ≤ u)
    (hweak : ∀ w : E, LatticeDisjoint w u → w = 0) (x y : E) (X Y W : Z → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W)
    (hx : (coordinateScalar β joinsLUB X hX).toRational = cutScalar u hu hweak x)
    (hy : (coordinateScalar β joinsLUB Y hY).toRational = cutScalar u hu hweak y)
    (hw : (coordinateScalar β joinsLUB W hW).toRational = cutScalar u hu hweak (x + y)) :
    β.value {z | X z + Y z < W z} (measurableSet_lt (hX.add hY) hW) = ⊥ := by
  let T := {i : ℚ × ℚ × ℚ // i.1 + i.2.1 < i.2.2}
  letI : Nonempty T := ⟨⟨(0, 0, 1), by norm_num⟩⟩
  let R (i : T) := (X ⁻¹' Ioi (i.1.1 : ℝ))ᶜ ∩ (Y ⁻¹' Ioi (i.1.2.1 : ℝ))ᶜ
  let A (i : T) := R i ∩ (W ⁻¹' Ioi (i.1.2.2 : ℝ))
  have hR (i : T) : MeasurableSet (R i) :=
    (hX measurableSet_Ioi).compl.inter (hY measurableSet_Ioi).compl
  have hA (i : T) : MeasurableSet (A i) := (hR i).inter (hW measurableSet_Ioi)
  have hzero (i : T) : β.value (A i) (hA i) = ⊥ := by
    rw [show β.value (A i) (hA i) = β.value (R i) (hR i) ⊓
        β.value (W ⁻¹' Ioi (i.1.2.2 : ℝ)) (hW measurableSet_Ioi) from
      β.map_inter joinsLUB _ _ (hR i) (hW measurableSet_Ioi)]
    rw [show β.value (R i) (hR i) = _ from
      β.map_inter joinsLUB _ _ (hX measurableSet_Ioi).compl (hY measurableSet_Ioi).compl,
      β.map_compl _ (hX measurableSet_Ioi), β.map_compl _ (hY measurableSet_Ioi)]
    change ((coordinateScalar β joinsLUB X hX).toRational.cut i.1.1)ᶜ ⊓
      ((coordinateScalar β joinsLUB Y hY).toRational.cut i.1.2.1)ᶜ ⊓
      (coordinateScalar β joinsLUB W hW).toRational.cut i.1.2.2 = ⊥
    rw [hx, hy, hw]
    exact inf_compl_cuts_inf_sum_eq_bot hu hweak x y i.2
  have hsub : {z | X z + Y z < W z} ⊆ ⋃ i, A i := by
    intro z hz
    change X z + Y z < W z at hz
    let ε := (W z - (X z + Y z)) / 3
    have hε : 0 < ε := div_pos (sub_pos.mpr hz) (by norm_num)
    obtain ⟨r, hxr, hr⟩ := exists_rat_btwn (lt_add_of_pos_right (X z) hε)
    obtain ⟨s, hys, hs⟩ := exists_rat_btwn (lt_add_of_pos_right (Y z) hε)
    have hrs : (r : ℝ) + (s : ℝ) < W z := by dsimp only [ε] at hr hs; linarith
    obtain ⟨t, hrst, htz⟩ := exists_rat_btwn hrs
    exact mem_iUnion.mpr ⟨⟨(r, s, t), by exact_mod_cast hrst⟩,
      ⟨⟨not_lt_of_ge hxr.le, not_lt_of_ge hys.le⟩, htz⟩⟩
  apply le_antisymm _ bot_le
  refine (coordinateValue_mono joins joinsLUB β (measurableSet_lt (hX.add hY) hW)
    (MeasurableSet.iUnion hA) hsub).trans ?_
  exact (coordinate_isLUB_iUnion β joinsLUB A hA).2 (by rintro _ ⟨i, rfl⟩; exact (hzero i).le)

/-- The original rational-cut coordinates preserve addition. A joint evaluation
of the summands and their sum satisfies the additive identity on a Boolean-full event. -/
theorem cutScalar_add (u : E) (hu : 0 ≤ u) (hweak : ∀ w : E, LatticeDisjoint w u → w = 0)
    (x y : E) : cutScalar u hu hweak (x + y) =
      booleanScalarAdd joins joinsLUB (cutScalar u hu hweak x) (cutScalar u hu hweak y) := by
  let a : Fin 3 → IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ :=
    ![cutScalar u hu hweak x, cutScalar u hu hweak y, cutScalar u hu hweak (x + y)]
  let β := intrinsicJointBorel joins joinsLUB a
  let X : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let Y : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let W : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hX : Measurable X := measurable_pi_apply 0
  have hY : Measurable Y := measurable_pi_apply 1
  have hW : Measurable W := measurable_pi_apply 2
  let Q (f : (Fin 3 → ℝ) → ℝ) (hf : Measurable f) := (coordinateScalar β joinsLUB f hf).toRational
  have hx : Q X hX = cutScalar u hu hweak x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 0)
  have hy : Q Y hY = cutScalar u hu hweak y :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 1)
  have hw : Q W hW = cutScalar u hu hweak (x + y) :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 2)
  have h₁ := coordinate_sum_violation_eq_bot β hu hweak x y X Y W hX hY hW hx hy hw
  have hneg (f : (Fin 3 → ℝ) → ℝ) (hf : Measurable f) (v : E)
      (hv : Q f hf = cutScalar u hu hweak v) : Q (fun z => -f z) hf.neg = cutScalar u hu hweak (-v) := by
    calc
      _ = booleanScalarNeg joins joinsLUB (Q f hf) := (booleanScalarNeg_coordinate joins joinsLUB β f hf).symm
      _ = _ := by rw [hv, cutScalar_neg u hu hweak v]
  have h₂ := coordinate_sum_violation_eq_bot β hu hweak (-x) (-y) (fun z => -X z) (fun z => -Y z)
    (fun z => -W z) hX.neg hY.neg hW.neg (hneg X hX x hx) (hneg Y hY y hy)
    (by rw [← neg_add]; exact hneg W hW (x + y) hw)
  rw [← hx, ← hy, ← hw, booleanScalarAdd_coordinate]
  apply le_antisymm
  · exact (coordinateScalar_le_iff joins joinsLUB β W (fun z => X z + Y z) hW (hX.add hY)).mpr h₁
  · apply (coordinateScalar_le_iff joins joinsLUB β (fun z => X z + Y z) W (hX.add hY) hW).mpr
    refine Eq.trans ?_ h₂
    congr 1
    ext z
    simp only [mem_setOf_eq, ← neg_add, neg_lt_neg_iff]

/-- The coordinates of a difference are the Boolean difference of the coordinates. -/
theorem cutScalar_sub (u : E) (hu : 0 ≤ u) (hweak : ∀ w : E, LatticeDisjoint w u → w = 0)
    (x y : E) : cutScalar u hu hweak (x - y) =
      booleanScalarSub joins joinsLUB (cutScalar u hu hweak x) (cutScalar u hu hweak y) := by
  rw [sub_eq_add_neg, cutScalar_add, cutScalar_neg]
  let a : Fin 2 → IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ :=
    ![cutScalar u hu hweak x, cutScalar u hu hweak y]
  let β := intrinsicJointBorel joins joinsLUB a
  let X : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let Y : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hX : Measurable X := measurable_pi_apply 0
  have hY : Measurable Y := measurable_pi_apply 1
  have hx : (coordinateScalar β joinsLUB X hX).toRational = cutScalar u hu hweak x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 0)
  have hy : (coordinateScalar β joinsLUB Y hY).toRational = cutScalar u hu hweak y :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 1)
  rw [← hx, ← hy, booleanScalarNeg_coordinate, booleanScalarAdd_coordinate, booleanScalarSub_coordinate]
  apply IntrinsicRationalScalar.ext
  intro q
  change β.value ((fun z => X z + -Y z) ⁻¹' Ioi (q : ℝ)) ((hX.add hY.neg) measurableSet_Ioi) =
    β.value ((fun z => X z - Y z) ⁻¹' Ioi (q : ℝ)) ((hX.sub hY) measurableSet_Ioi)
  congr 1

/-- The original coordinates reflect order. A comparison of their cuts makes
the positive part of the original difference generate the zero band. -/
theorem cutScalar_le_iff (u : E) (hu : 0 ≤ u) (hweak : ∀ w : E, LatticeDisjoint w u → w = 0)
    (x y : E) : cutScalar u hu hweak x ≤ cutScalar u hu hweak y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => orderCoordinates_mono u hu hweak h⟩
  let a : Fin 2 → IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ :=
    ![cutScalar u hu hweak x, cutScalar u hu hweak y]
  let β := intrinsicJointBorel joins joinsLUB a
  let X : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let Y : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hX : Measurable X := measurable_pi_apply 0
  have hY : Measurable Y := measurable_pi_apply 1
  have hx : (coordinateScalar β joinsLUB X hX).toRational = cutScalar u hu hweak x :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 0)
  have hy : (coordinateScalar β joinsLUB Y hY).toRational = cutScalar u hu hweak y :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joins joinsLUB a 1)
  have hle : (coordinateScalar β joinsLUB X hX).toRational ≤
      (coordinateScalar β joinsLUB Y hY).toRational := by rwa [hx, hy]
  have hzero := (coordinateScalar_le_iff joins joinsLUB β X Y hX hY).mp hle
  have hcut : (cutScalar u hu hweak (x - y)).cut 0 = ⊥ := by
    rw [cutScalar_sub, ← hx, ← hy, booleanScalarSub_coordinate]
    change β.value ((fun z => X z - Y z) ⁻¹' Ioi ((0 : ℚ) : ℝ)) ((hX.sub hY) measurableSet_Ioi) = ⊥
    rw [Rat.cast_zero]
    refine Eq.trans ?_ hzero
    congr 1
    ext z
    change (0 : ℝ) < X z - Y z ↔ Y z < X z
    exact sub_pos
  change upperCut u (x - y) 0 = ⊥ at hcut
  rw [upperCut, Rat.cast_zero, zero_smul, sub_zero] at hcut
  have hmem : (x - y)⁺ ∈ (generated (x - y)⁺).1 := generator_mem_principalBand _
  rw [hcut] at hmem
  exact sub_nonpos.mp (posPart_eq_zero.mp ((mem_zeroBand _).mp hmem))

end
end NakanoLattices.BandEvents
