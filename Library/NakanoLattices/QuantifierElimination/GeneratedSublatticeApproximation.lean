import Axioms2.OrderContinuityModel
import NakanoLattices.QuantifierElimination.SignedDyadicCells
import NakanoLattices.MeasureAlgebras.PartitionedCoordinates
import NakanoLattices.Reconstruction.OrderBandAddition
import NakanoLattices.Reconstruction.OrderBandSublatticeCuts
import Mathlib.Data.Fintype.Pi

/-! Common dyadic refinements in a closed sublattice on the original band algebra. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Set
open scoped Topology

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]
  (horder : DisjointSequencesAreNormNull E) (u : E) (hu : 0 ≤ u)
  (hweak : ∀ y : E, LatticeDisjoint y u → y = 0)

attribute [local instance] BandEvents.orderCompleteBooleanAlgebra

local notation "χ" => (fun A : BandEvents E => BandEvents.positiveProjection A u)
local notation "coord" => BandEvents.cutScalar u hu hweak
local notation "joins" => fun (_ : ℕ → BandEvents E) => isLUB_iSup
local notation "join" => fun s : ℕ → BandEvents E => ⨆ i, s i

private theorem evaluation_congr {m : ℕ}
    (b : SigmaBooleanEvaluation (Fin m → ℝ) (BandEvents E) join)
    {S T : Set (Fin m → ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : S = T) : b.value S hS = b.value T hT := by
  subst T
  rfl

include horder in
private theorem cell_component_mem {m : ℕ} (x : Fin m → E) (D : ClosedBanachSublattice E)
    (hDu : u ∈ D) (hx : ∀ i, x i ∈ D) (i : Fin m) (j : ℕ)
    (k : SignedDyadicCellIndex j) :
    let b := intrinsicJointBorel join joins (fun i => coord (x i))
    (χ (b.value ((fun z : Fin m → ℝ => z i) ⁻¹' signedDyadicCell j k)
      ((measurable_pi_apply i) (measurableSet_signedDyadicCell j k)))) ∈ D := by
  let b := intrinsicJointBorel join joins (fun i => coord (x i))
  let X (z : Fin m → ℝ) := z i
  have hX : Measurable X := measurable_pi_apply i
  have hχ (A B : BandEvents E) (hA : χ A ∈ D) (hB : χ B ∈ D) :
      χ (A ⊓ B) ∈ D := by
    change ((A ⊓ B).positiveProjection u) ∈ D
    rw [BandEvents.positiveProjection_inf _ _ (show 0 ≤ u from hu)]
    exact ((⟨_, hA⟩ : D.Space) ⊓ ⟨_, hB⟩).property
  have hc (A : BandEvents E) (hA : χ A ∈ D) : χ Aᶜ ∈ D := by
    change ((Aᶜ).positiveProjection u) ∈ D
    rw [BandEvents.positiveProjection_compl _ (show 0 ≤ u from hu)]
    exact D.toClosedSubmodule.sub_mem hDu hA
  have hgt (q : ℚ) : (χ (b.value (X ⁻¹' Ioi (q : ℝ)) (hX measurableSet_Ioi))) ∈ D := by
    have hcut : b.value (X ⁻¹' Ioi (q : ℝ)) (hX measurableSet_Ioi) =
        BandEvents.upperCut u (x i) q :=
      intrinsicJointBorel_coordinateCut join joins (fun i => coord (x i)) i q
    rw [hcut]
    exact BandEvents.upperCut_positiveProjection_mem horder D hu hDu (hx i) q
  have hlt (q : ℚ) : (χ (b.value (X ⁻¹' Iio (q : ℝ)) (hX measurableSet_Iio))) ∈ D := by
    have hcoord : (coordinateScalar b joins X hX).toRational = coord (x i) :=
      IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut join joins (fun i => coord (x i)) i)
    have hneg : (coordinateScalar b joins (fun z => -X z) hX.neg).toRational = coord (-x i) :=
      (booleanScalarNeg_coordinate join joins b X hX).symm.trans
        ((congrArg (booleanScalarNeg join joins) hcoord).trans
          (BandEvents.cutScalar_neg u hu hweak (x i)).symm)
    have hpre : (fun z => -X z) ⁻¹' Ioi ((-q : ℚ) : ℝ) = X ⁻¹' Iio (q : ℝ) := by
      ext z
      simp
    have hcut := congrArg (fun f : IntrinsicRationalScalar (BandEvents E) ⊥ ⊤ => f.cut (-q)) hneg
    change b.value ((fun z => -X z) ⁻¹' Ioi ((-q : ℚ) : ℝ)) (hX.neg measurableSet_Ioi) =
      BandEvents.upperCut u (-x i) (-q) at hcut
    rw [← evaluation_congr b (hX.neg measurableSet_Ioi) (hX measurableSet_Iio) hpre, hcut]
    exact BandEvents.upperCut_positiveProjection_mem horder D hu hDu (D.toClosedSubmodule.neg_mem (hx i)) (-q)
  rcases k with _ | ⟨sgn, l⟩
  · let d : ℚ := 1 / (2 : ℚ) ^ j
    have hcast : (d : ℝ) = 1 / (2 : ℝ) ^ j := by simp [d]
    have he : X ⁻¹' signedDyadicCell j none = (X ⁻¹' Ioi ((-d : ℚ) : ℝ)) ∩ (X ⁻¹' Iio (d : ℝ)) := by
      ext z
      simp [signedDyadicCell, hcast]
    change (χ (b.value (X ⁻¹' signedDyadicCell j none) _)) ∈ D
    rw [evaluation_congr b _ ((hX measurableSet_Ioi).inter (hX measurableSet_Iio)) he,
      b.map_inter joins _ _ (hX measurableSet_Ioi) (hX measurableSet_Iio)]
    exact hχ _ _ (hgt (-d)) (hlt d)
  · cases sgn
    · let l₁ := -dyadicEndpoint j (l.1 + 1)
      let l₂ := -dyadicEndpoint j l.1
      have he : X ⁻¹' signedDyadicCell j (some (false, l)) =
          (X ⁻¹' Ioi (l₁ : ℝ)) ∩ (X ⁻¹' Ioi (l₂ : ℝ))ᶜ := by
        ext z
        simp [signedDyadicCell, l₁, l₂]
      change (χ (b.value (X ⁻¹' signedDyadicCell j (some (false, l))) _)) ∈ D
      rw [evaluation_congr b _ ((hX measurableSet_Ioi).inter (hX measurableSet_Ioi).compl) he,
        b.map_inter joins _ _ (hX measurableSet_Ioi) (hX measurableSet_Ioi).compl,
        b.map_compl _ (hX measurableSet_Ioi)]
      exact hχ _ _ (hgt l₁) (hc _ (hgt l₂))
    · let l₁ := dyadicEndpoint j l.1
      let l₂ := dyadicEndpoint j (l.1 + 1)
      have he : X ⁻¹' signedDyadicCell j (some (true, l)) =
          (X ⁻¹' Iio (l₁ : ℝ))ᶜ ∩ (X ⁻¹' Iio (l₂ : ℝ)) := by
        ext z
        simp [signedDyadicCell, l₁, l₂]
      change (χ (b.value (X ⁻¹' signedDyadicCell j (some (true, l))) _)) ∈ D
      rw [evaluation_congr b _ ((hX measurableSet_Iio).compl.inter (hX measurableSet_Iio)) he,
        b.map_inter joins _ _ (hX measurableSet_Iio).compl (hX measurableSet_Iio),
        b.map_compl _ (hX measurableSet_Iio)]
      exact hχ _ _ (hc _ (hlt l₁)) (hlt l₂)

include horder hu hweak in
/-- A common refinement of the signed dyadic cells gives simultaneous
approximants in one original principal band, with the manuscript's order bounds. -/
theorem exists_orderBand_commonDyadicDecomposition {m : ℕ} (x : Fin m → E)
    (D : ClosedBanachSublattice E) (hDu : u ∈ D) (hx : ∀ i, x i ∈ D)
    (hbound : ∀ i, |x i| ≤ u) (j : ℕ) :
    ∃ a : (Fin m → SignedDyadicCellIndex j) → BandEvents E,
      (Pairwise fun k l => a k ⊓ a l = ⊥) ∧ (⨆ k, a k) = ⊤ ∧
      (∀ k, (χ (a k)) ∈ D) ∧ (∑ k, χ (a k)) = u ∧
      ∀ i, let w := ∑ k, signedDyadicCellCoefficient j (k i) • χ (a k)
        |w| ≤ |x i| ∧ |w - x i| ≤ (1 / (2 : ℝ) ^ j) • u := by
  classical
  let β₀ := intrinsicJointBorel join joins (fun i => coord (x i))
  let J := Fin m → SignedDyadicCellIndex j
  let A (k : J) : Set (Fin m → ℝ) := Set.pi univ (fun i => signedDyadicCell j (k i))
  have hA (k : J) : MeasurableSet (A k) :=
    MeasurableSet.univ_pi (fun i => measurableSet_signedDyadicCell j (k i))
  let a (k : J) := β₀.value (A k) (hA k)
  have hd : Pairwise fun k l => Disjoint (a k) (a l) := by
    intro k l hkl
    have he : A k ∩ A l = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hz'⟩
      apply hkl
      funext i
      by_contra hi
      exact (Set.disjoint_left.mp (signedDyadicCell_pairwise j hi))
        (hz i (mem_univ i)) (hz' i (mem_univ i))
    apply disjoint_iff.mpr
    have h := β₀.map_inter joins (A k) (A l) (hA k) (hA l)
    simpa only [he, β₀.map_empty] using h.symm
  let dom : Set (Fin m → ℝ) := Set.pi univ (fun _ => Icc (-1) 1)
  have hdom : MeasurableSet dom := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hx₀ (i : Fin m) : (coordinateScalar β₀ joins (fun z => z i) (measurable_pi_apply i)).toRational =
      coord (x i) := IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut join joins (fun i => coord (x i)) i)
  have hfull : β₀.value dom hdom = ⊤ := by
    have hcoord (i : Fin m) :
        β₀.value ((fun z => z i) ⁻¹' Icc (-1) 1) ((measurable_pi_apply i) measurableSet_Icc) = ⊤ := by
      have hle := (BandEvents.cutScalar_le_iff u hu hweak _ _).mpr (hbound i)
      rw [BandEvents.cutScalar_abs u hu hweak, ← hx₀ i,
        booleanScalarAbs_coordinate join joins β₀, BandEvents.cutScalar_unit u hu hweak,
        booleanScalarConst_coordinate join joins β₀, coordinateScalar_le_iff join joins β₀] at hle
      have he : ((fun z : Fin m → ℝ => z i) ⁻¹' Icc (-1) 1) = {z | (1 : ℝ) < |z i|}ᶜ := by
        ext z
        simp [abs_le]
      have hbad : MeasurableSet {z : Fin m → ℝ | (1 : ℝ) < |z i|} :=
        measurableSet_lt measurable_const (measurable_pi_apply i).abs
      rw [evaluation_congr β₀ _ hbad.compl he, β₀.map_compl _ hbad,
        hle, compl_bot]
    change β₀.value (Set.pi univ (fun _ : Fin m => Icc (-1) 1)) _ = _
    rw [β₀.map_pi joins _ (fun _ => measurableSet_Icc)]
    simp [hcoord]
  have hcover : (⨆ k, a k) = ⊤ := by
    have hsub : dom ⊆ ⋃ k, A k := by
      intro z hz
      have hv (i : Fin m) : ∃ k : SignedDyadicCellIndex j, z i ∈ signedDyadicCell j k :=
        exists_mem_signedDyadicCell j (hz i (mem_univ i))
      choose k hk using hv
      exact mem_iUnion.mpr ⟨k, fun i _ => hk i⟩
    have hbig := coordinateValue_mono join joins β₀ hdom (MeasurableSet.iUnion hA) hsub
    rw [hfull] at hbig
    have htop : β₀.value (⋃ k, A k) (MeasurableSet.iUnion hA) = ⊤ := top_unique hbig
    have h := coordinate_isLUB_iUnion β₀ joins A hA
    exact isLUB_iSup.unique (htop ▸ h)
  have hmem (k : J) : (χ (a k)) ∈ D := by
    let e (i : Fin m) := β₀.value ((fun z : Fin m → ℝ => z i) ⁻¹' signedDyadicCell j (k i))
      ((measurable_pi_apply i) (measurableSet_signedDyadicCell j (k i)))
    have he : a k = Finset.univ.inf e := by
      exact β₀.map_pi joins _ (fun i => measurableSet_signedDyadicCell j (k i))
    rw [he]
    have hinf (s : Finset (Fin m)) : (χ (s.inf e)) ∈ D := by
      induction s using Finset.induction_on with
      | empty =>
        change (((∅ : Finset (Fin m)).inf e).positiveProjection u) ∈ D
        rw [Finset.inf_empty]
        change (BandEvents.wholeBand.positiveProjection u) ∈ D
        rw [BandEvents.positiveProjection_wholeBand (show 0 ≤ u from hu)]
        exact hDu
      | @insert i s hi hs =>
        change (((insert i s).inf e).positiveProjection u) ∈ D
        rw [Finset.inf_insert, BandEvents.positiveProjection_inf _ _ (show 0 ≤ u from hu)]
        exact ((⟨_, cell_component_mem horder u hu hweak x D hDu hx i j (k i)⟩ : D.Space) ⊓
          ⟨_, hs⟩).property
    exact hinf _
  have hunit : 0 ≤ u := hu
  have hsum : (∑ k, χ (a k)) = u := by
    have h := BandEvents.sum_projection_eq_of_iSup_eq_top a hd hcover u
    simpa only [BandEvents.projection_apply_of_nonneg _ hunit] using h
  refine ⟨a, fun _ _ hne => disjoint_iff.mp (hd hne), hcover, hmem, hsum, ?_⟩
  let c (k : J) (i : Fin m) := signedDyadicCellCoefficient j (k i)
  let lift (k : J) (z : Fin m → ℝ) := (z, c k)
  have hlift (k : J) : Measurable (lift k) := measurable_prodMk_right
  let γ := partitionedCoordinateEvaluation β₀ a hd hcover lift hlift
  let X (i : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) := z.1 i
  let R (i : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) := z.2 i
  have hX (i : Fin m) : Measurable (X i) := (measurable_pi_apply i).comp measurable_fst
  have hR (i : Fin m) : Measurable (R i) := (measurable_pi_apply i).comp measurable_snd
  have hcoordX (i : Fin m) : (coordinateScalar γ joins (X i) (hX i)).toRational = coord (x i) := by
    apply IntrinsicRationalScalar.ext
    intro q
    change (⨆ k, a k ⊓ β₀.value ((fun z : Fin m → ℝ => z i) ⁻¹' Ioi (q : ℝ))
      ((measurable_pi_apply i) measurableSet_Ioi)) = (coord (x i)).cut q
    rw [← iSup_inf_eq, hcover, top_inf_eq]
    exact intrinsicJointBorel_coordinateCut join joins (fun i => coord (x i)) i q
  let w (i : Fin m) := ∑ k, c k i • χ (a k)
  have hcoordR (i : Fin m) : (coordinateScalar γ joins (R i) (hR i)).toRational = coord (w i) := by
    apply IntrinsicRationalScalar.ext
    intro q
    have hcut := BandEvents.upperCut_sum_indicator_of_cover hunit
      hweak a hd hcover (fun k => c k i) q
    change (⨆ k, a k ⊓ β₀.value (lift k ⁻¹' (R i ⁻¹' Ioi (q : ℝ))) _) =
      BandEvents.upperCut u (∑ k, c k i • (a k).positiveProjection u) q
    rw [hcut]
    apply iSup_congr
    intro k
    by_cases hk : (q : ℝ) < c k i
    · have he : lift k ⁻¹' (R i ⁻¹' Ioi (q : ℝ)) = univ := eq_univ_of_forall fun _ => hk
      simp only [he, β₀.map_univ, inf_top_eq, if_pos hk]
    · have he : lift k ⁻¹' (R i ⁻¹' Ioi (q : ℝ)) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ => hk
      simp only [he, β₀.map_empty, inf_bot_eq, if_neg hk]
  have hzero {S : Set ((Fin m → ℝ) × (Fin m → ℝ))} (hS : MeasurableSet S)
      (hgood : ∀ k z, z ∈ A k → lift k z ∉ S) : γ.value S hS = ⊥ := by
    change (⨆ k, a k ⊓ β₀.value (lift k ⁻¹' S) (hlift k hS)) = ⊥
    apply iSup_eq_bot.mpr
    intro k
    have he : A k ∩ lift k ⁻¹' S = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z ⟨hz, hz'⟩ => hgood k z hz hz'
    have he' := β₀.map_inter joins (A k) (lift k ⁻¹' S) (hA k) (hlift k hS)
    simpa only [a, he, β₀.map_empty] using he'.symm
  intro i
  have hbound₁ : coord |w i| ≤ coord |x i| := by
    rw [BandEvents.cutScalar_abs u hu hweak, BandEvents.cutScalar_abs u hu hweak,
      ← hcoordR i, ← hcoordX i, booleanScalarAbs_coordinate join joins γ,
      booleanScalarAbs_coordinate join joins γ, coordinateScalar_le_iff join joins γ]
    exact hzero _ (fun k z hz => not_lt_of_ge (signedDyadicCell_bounds j (hz i (mem_univ i))).1)
  let d : ℝ := 1 / (2 : ℝ) ^ j
  have hd' : 0 < d := by dsimp [d]; positivity
  have hscaled : coord (d • u) =
      (coordinateScalar γ joins (fun _ => d) measurable_const).toRational := by
    rw [BandEvents.cutScalar_smul_of_pos u hu hweak u hd',
      BandEvents.cutScalar_unit u hu hweak, booleanScalarConst_coordinate join joins γ,
      booleanScalarSmul_coordinate join joins γ]
    simp only [mul_one]
  have hbound₂ : coord |w i - x i| ≤ coord (d • u) := by
    rw [BandEvents.cutScalar_abs u hu hweak, BandEvents.cutScalar_sub u hu hweak,
      ← hcoordR i, ← hcoordX i, booleanScalarSub_coordinate join joins γ,
      booleanScalarAbs_coordinate join joins γ, hscaled, coordinateScalar_le_iff join joins γ]
    exact hzero _ (fun k z hz => not_lt_of_ge (signedDyadicCell_bounds j (hz i (mem_univ i))).2)
  exact ⟨(BandEvents.cutScalar_le_iff u hu hweak _ _).mp hbound₁,
    (BandEvents.cutScalar_le_iff u hu hweak _ _).mp hbound₂⟩

end

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]

attribute [local instance] BandEvents.orderCompleteBooleanAlgebra

/-- Simultaneous disjoint approximation inside any norm-closed sublattice of
the ambient lattice, using the components of the common dyadic refinement. -/
theorem exists_closedSublattice_disjointApproximation
    (horder : DisjointSequencesAreNormNull E) (D : ClosedBanachSublattice E) {m : ℕ} (x : Fin m → E) (hx : ∀ i, x i ∈ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → E) (c : Fin m → Fin n → ℝ),
      (∀ l, a l ∈ D) ∧ (∀ l, 0 ≤ a l) ∧ (Pairwise fun k l => LatticeDisjoint (a k) (a l)) ∧
      (∑ l, a l) = ∑ i, |x i| ∧
      ∀ i, let w := ∑ l, c i l • a l
        |w| ≤ |x i| ∧ ‖w - x i‖ ≤ δ := by
  classical
  let u := ∑ i, |x i|
  have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hDu : u ∈ D := D.toClosedSubmodule.sum_mem fun i _ => D.latticeAbs_mem (hx i)
  have hbound (i : Fin m) : |x i| ≤ u :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k)) (Finset.mem_univ i)
  by_cases hzero : u = 0
  · have hz (i : Fin m) : x i = 0 := by
      have ha : |x i| ≤ 0 := (hbound i).trans_eq hzero
      exact le_antisymm ((le_abs_self _).trans ha) (neg_nonpos.mp ((neg_le_abs _).trans ha))
    refine ⟨0, Fin.elim0, fun _ => Fin.elim0, (fun i => i.elim0), (fun i => i.elim0),
      (fun i => i.elim0), ?_, fun i => ?_⟩
    · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hzero.symm
    · simp [hz i, hδ.le]
  have hxband (i : Fin m) : x i ∈ principalBand u := by
    apply principalBand_mono_of_abs_le _ (generator_mem_principalBand (x i))
    simpa only [abs_of_nonneg hu] using hbound i
  let X (i : Fin m) : (principalBandSublattice u hu).Space :=
    ⟨x i, by
      change x i ∈ (principalBandSublattice u hu : Set E)
      rw [principalBandSublattice_coe hu]
      exact hxband i⟩
  have hMesh : Tendsto (fun j : ℕ => (1 / (2 : ℝ) ^ j) * ‖u‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_dyadicMesh.mul_const ‖u‖
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hMesh δ hδ
  have hsmall : (1 / (2 : ℝ) ^ j) * ‖u‖ ≤ δ := by
    have h := hj j le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  let S := principalBandSublattice u hu
  let U := S.Space
  letI : RealBanachLattice U := S.spaceRealBanachLattice
  have horderU := principalBand_disjointSequences_normNull horder hu
  letI : ConditionallyCompleteLattice U := conditionallyCompleteLatticeOfDisjointSequences horderU
  let v : U := principalBandUnit u hu
  have hv : 0 ≤ v := hu
  have hweak (y : U) (hy : LatticeDisjoint y v) : y = 0 := by
    have hymem : y.1 ∈ principalBand u := by
      rw [← principalBandSublattice_coe hu]
      exact y.property
    exact Subtype.ext (eq_zero_of_mem_principalBand_of_disjoint hymem (congrArg Subtype.val hy))
  let D' : ClosedBanachSublattice U :=
    { toClosedSubmodule := D.toClosedSubmodule.comap S.inclusion.toLinearIsometry.toContinuousLinearMap
      latticeAbs_mem' := fun {y} hy => show |y.1| ∈ D from D.latticeAbs_mem (show y.1 ∈ D from hy) }
  have hboundU (i : Fin m) : |X i| ≤ v := hbound i
  obtain ⟨A, hA, _, hmem, hsum, herr⟩ :=
    exists_orderBand_commonDyadicDecomposition horderU v hv hweak X D' hDu (fun i => hx i) hboundU j
  let J := Fin m → SignedDyadicCellIndex j
  let e := (Fintype.equivFin J).symm
  let component (k : J) := (A k).positiveProjection v
  let a (l : Fin (Fintype.card J)) := (component (e l)).1
  let c (i : Fin m) (l : Fin (Fintype.card J)) := signedDyadicCellCoefficient j (e l i)
  have ha (l : Fin (Fintype.card J)) : 0 ≤ a l :=
    ((A (e l)).positiveProjection_spec hv).2.1
  refine ⟨Fintype.card J, a, c, fun l => hmem (e l), ha, ?_, ?_, ?_⟩
  · intro k l hkl
    exact congrArg Subtype.val
      (BandEvents.positiveProjection_latticeDisjoint hv
        (disjoint_iff.mpr (hA (e.injective.ne hkl))))
  · calc
      _ = ∑ k : J, (component k).1 := e.sum_comp _
      _ = u := by simpa only [Submodule.coe_sum] using congrArg Subtype.val hsum
  · intro i
    have he : (∑ l, c i l • a l) =
        (∑ k : J, signedDyadicCellCoefficient j (k i) • component k).1 := by
      rw [Submodule.coe_sum]
      simpa only [c, a, Submodule.coe_smul] using
        (e.sum_comp (fun k => signedDyadicCellCoefficient j (k i) • (component k).1))
    rw [he]
    obtain ⟨ha', hb'⟩ := herr i
    refine ⟨ha', ?_⟩
    have hb : |(∑ k : J, signedDyadicCellCoefficient j (k i) • component k).1 -
        x i| ≤ (1 / (2 : ℝ) ^ j) • u := hb'
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ j := by positivity
    calc
      _ ≤ ‖(1 / (2 : ℝ) ^ j) • u‖ :=
        norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg (smul_nonneg hpos hu)])
      _ = (1 / (2 : ℝ) ^ j) * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
      _ ≤ δ := hsmall

end

section Model

open ContinuousLogic Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory

universe v

variable {L : LanguageParameters} {I : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L I) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance approximationAmbientLattice : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

noncomputable local instance approximationAmbientOrder : ConditionallyCompleteLattice E :=
  modelConditionallyCompleteLattice hM

/-- Chapter 4's disjoint approximations inside the closed sublattice generated
by the original model tuple. -/
theorem exists_model_generatedSublatticeApproximation {m : ℕ} (x : Fin m → E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → E) (c : Fin m → Fin n → ℝ),
      (∀ l, a l ∈ ClosedBanachSublattice.generated (Set.range x)) ∧
      (∀ l, 0 ≤ a l) ∧
      (Pairwise fun k l => LatticeDisjoint (a k) (a l)) ∧
      (∑ l, a l) = ∑ i, |x i| ∧
      ∀ i, let w := ∑ l, c i l • a l
        |w| ≤ |x i| ∧ ‖w - x i‖ ≤ δ :=
  exists_closedSublattice_disjointApproximation (model_disjointSequences_normNull hM)
    (ClosedBanachSublattice.generated (Set.range x)) x
    (fun i => ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩) hδ

end Model

end NakanoLattices
