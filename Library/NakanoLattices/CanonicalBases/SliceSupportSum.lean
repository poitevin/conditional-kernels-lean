import NakanoLattices.CanonicalBases.DefinableSliceAnchors
import NakanoLattices.Conditioning.ConditionalExponentHalving
import NakanoLattices.Conditioning.ConditionalQuantileSupports
import NakanoLattices.Nondividing.BandLawCoherence

/-! Coordinate slices recover the supported band and give a positive covering vector. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "proj[" S "]" => eventProjection (parameterSupport S)
local notation "slice[" S "," v "," t "]" =>
  conditionalSlice S v (t.1 : ℝ) t.2.1 t.2.2

local instance sliceSupportSumIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {ι : Type*}

/-- The join in the original algebra of the supports of the rational coordinate slices. -/
def coordinateSliceSupport (S : Set X) (v : ι → X) : C :=
  ⨆ i, ⨆ t : Levels, σ (slice[S,v i,t]).scalar

/-- The series (10.7), using any enumeration of the rational coordinate slices. -/
def coordinateSliceSupportSum (S : Set X) (v : ι → X) (e : ℕ → ι × Levels) : X :=
  positiveSupportSum (fun j => slice[S,v (e j).1,(e j).2])

theorem exists_coordinateSliceEnumeration [Countable ι] [Nonempty ι] :
    ∃ e : ℕ → ι × Levels, Function.Surjective e := by
  letI : Nonempty Levels := ⟨⟨1 / 2, by norm_num⟩⟩
  exact exists_surjective_nat _

theorem support_coordinateSliceSupportSum (S : Set X) (v : ι → X)
    (e : ℕ → ι × Levels) (he : Function.Surjective e) :
    σ (coordinateSliceSupportSum S v e).scalar = coordinateSliceSupport S v := by
  let g j := slice[S,v (e j).1,(e j).2]
  calc
    _ = ⨆ j, σ (g j).scalar :=
      booleanScalarSupport_positiveSupportSum joins joinLUB (fun x : X => x.scalar)
        (fun _ _ h => scalar_le_iff.mpr h) scalar_abs eventProjectionMap
        (fun a x => eventProjection_eq_self_iff a x) g
    _ = _ := by
      apply le_antisymm
      · exact iSup_le fun j => (le_iSup (fun t : Levels => σ (slice[S,v (e j).1,t]).scalar)
          (e j).2).trans (le_iSup (fun i => ⨆ t : Levels, σ (slice[S,v i,t]).scalar) (e j).1)
      · apply iSup_le
        intro i
        apply iSup_le
        intro t
        obtain ⟨j, hj⟩ := he (i, t)
        exact (show g j = slice[S,v i,t] by simp only [g, hj]) ▸
          (le_iSup (fun j => σ (g j).scalar) j)

theorem coordinateSliceSupport_eq_bot_of_zero_projection (S : Set X) (v : ι → X)
    (hv : ∀ i, proj[S] (v i) = 0) : coordinateSliceSupport S v = ⊥ := by
  have hzero : σ (0 : X).scalar = ⊥ := by
    simpa only [top_inf_eq] using (eventProjection_eq_zero_iff (e := (⊤ : C)) (x := (0 : X))).mp
      (eventProjection_zero ⊤)
  exact iSup_eq_bot.mpr fun i => iSup_eq_bot.mpr fun t => by
    rw [conditionalSlice_zero_projection S (v i) (hv i) _ t.2.1 t.2.2, hzero]

variable {Lang : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)

local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local notation "dcl(" A ")" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "S(" A ")" => realBallParameters A

variable (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
  (hM : (atomlessCompactRangeTheory Lang K).Models (originalBallStructure (m := μ) Lang hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) Lang hp).toPrestructure κ)
  (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) Lang hp) κ)
  (hκ : Cardinal.aleph0 < κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) Lang hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) Lang hp) B r) < κ)

include hK hM hfull hsat hhom hκ hB

set_option maxHeartbeats 1000000 in
/-- Lemma 10.3. At every definable covering anchor, the join of the slice
supports is the least conditioning event containing the projected supports. -/
theorem coordinateSliceSupport_isLeast [Countable ι] (v : ι → BooleanNakanoSpace μ p)
    (a : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ dcl(B))
    (hu : ∀ i, σ (proj[S(B)] (v i)).scalar ≤ σ a.scalar) :
    ∃ d : Iic (σ a.scalar), d.val = coordinateSliceSupport S(B) v ∧
      IsLeast {c : Iic (σ a.scalar) | c ∈ supportRatioAlgebra S(B) a ∧
        ∀ i, σ (proj[S(B)] (v i)).scalar ≤ c.val} d := by
  let H := supportRatioAlgebra S(B) a
  let u (i : ι) := proj[S(B)] (v i)
  let Z (i : ι) := supportRatio a (u i)
  let Q (i : ι) (t : Levels) := booleanConditionalLowerQuantile (conditionalScaleSupportMeasure a)
    (conditionalScaleSupportMeasure_finite a) H (supportRatioAlgebra_countablyClosed S(B) a)
    (Z i) (t.1 : ℝ) t.2.1 t.2.2
  let d := ⨆ i, ⨆ t : Levels, booleanScalarSupport (fun f => ⨆ n : ℕ, f n) joinLUB (Q i t)
  have hz (i : ι) : (booleanScalarSupport (fun f => ⨆ n : ℕ, f n) joinLUB (Z i)).val =
      σ (u i).scalar := (supportRatio_spec a (u i) (hu i)).1
  have hq (i : ι) (t : Levels) :
      σ (slice[S(B),v i,t]).scalar =
        (booleanScalarSupport (fun f => ⨆ n : ℕ, f n) joinLUB (Q i t)).val := by
    rw [conditionalSlice_eq_at_definableAnchor hp B hK hM hfull hsat hhom hκ hB
      a (v i) ha₀ ha (hu i) (t.1 : ℝ) t.2.1 t.2.2, conditionalSliceAtAnchor_scalar]
    exact (fromSupportScalar_spec a (Q i t)).1
  have hleast := (booleanConditionalLowerQuantile_tuple_support (conditionalScaleSupportMeasure a)
    (conditionalScaleSupportMeasure_finite a) H (supportRatioAlgebra_countablyClosed S(B) a) Z).2
  refine ⟨d, ?_, ?_⟩
  · simp only [d, Set.Iic.coe_iSup, coordinateSliceSupport, hq]
  · change IsLeast {c : Iic (σ a.scalar) | c ∈ H ∧ ∀ i, σ (u i).scalar ≤ c.val} d
    have hsets : {c : Iic (σ a.scalar) | c ∈ H ∧ ∀ i, σ (u i).scalar ≤ c.val} =
        {c | c ∈ H ∧ (⨆ i, booleanScalarSupport (fun f => ⨆ n : ℕ, f n) joinLUB (Z i)) ≤ c} := by
      ext c
      simp only [Set.mem_setOf_eq, iSup_le_iff, ← hz]
      rfl
    rw [hsets]
    exact hleast

set_option maxHeartbeats 800000 in
/-- The joined slice supports contain each projected coordinate support. -/
theorem support_projection_le_coordinateSliceSupport [Finite ι] (v : ι → BooleanNakanoSpace μ p)
    (i : ι) : σ (proj[S(B)] (v i)).scalar ≤ coordinateSliceSupport S(B) v := by
  obtain ⟨a, ha, ha₀, hu, _⟩ := exists_parameterCoveringAnchor S(B) (fun j => proj[S(B)] (v j))
    (fun j => (support_eventProjection (parameterSupport S(B)) (v j)).trans_le inf_le_left)
  have haD : a ∈ dcl(B) := generated_realBallParameters_subset_realDefinableClosure
    («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le B hB ha
  have hcover (j : ι) : σ (proj[S(B)] (v j)).scalar ≤ σ a.scalar :=
    (mem_principalBand_iff_support_le _ _).mp (hu j)
  obtain ⟨d, hd, hleast⟩ := coordinateSliceSupport_isLeast hp hK hM hfull hsat hhom hκ hB
    v a ha₀ haD hcover
  exact (hleast.1.2 i).trans_eq hd

set_option maxHeartbeats 800000 in
/-- The projections agree exactly when the smaller support contains the
join of coordinate slice supports. This includes the zero-projection case. -/
theorem parameterProjections_eq_iff_coordinateSliceSupport_le [Finite ι]
    (hAB : S(A) ⊆ S(B)) (v : ι → BooleanNakanoSpace μ p) :
    (∀ i, proj[S(A)] (v i) = proj[S(B)] (v i)) ↔
      coordinateSliceSupport S(B) v ≤ parameterSupport S(A) := by
  constructor
  · intro hv
    obtain ⟨a, ha, ha₀, hu, _⟩ := exists_parameterCoveringAnchor S(A) (fun j => proj[S(A)] (v j))
      (fun j => (support_eventProjection (parameterSupport S(A)) (v j)).trans_le inf_le_left)
    have hgen : ClosedBanachSublattice.generated S(A) ≤ ClosedBanachSublattice.generated S(B) :=
      ClosedBanachSublattice.generated_minimal _ fun _ hy =>
        ClosedBanachSublattice.subset_generated _ (hAB hy)
    have haD : a ∈ dcl(B) := generated_realBallParameters_subset_realDefinableClosure
      («Θ» := Θ) (hbound := bound) (hdiff := diffBound) hsat hhom hκ.le B hB (hgen ha)
    have hcover (i : ι) : σ (proj[S(B)] (v i)).scalar ≤ σ a.scalar :=
      hv i ▸ (mem_principalBand_iff_support_le _ _).mp (hu i)
    have haA : σ a.scalar ≤ parameterSupport S(A) :=
      mem_eventBand_iff.mp (generated_le_eventBand S(A) ha)
    apply iSup_le
    intro i
    apply iSup_le
    intro t
    rw [conditionalSlice_eq_at_definableAnchor hp B hK hM hfull hsat hhom hκ hB
      a (v i) ha₀ haD (hcover i) (t.1 : ℝ) t.2.1 t.2.2]
    exact (conditionalSliceAtAnchor_support_le S(B) a _ (hcover i) _ t.2.1 t.2.2).trans haA
  · intro hd i
    have hABsupport : parameterSupport S(A) ≤ parameterSupport S(B) :=
      iSup_le fun x => support_le_parameterSupport (hAB x.2)
    have hu := support_projection_le_coordinateSliceSupport hp hK hM hfull hsat hhom hκ hB v i
    have hproj := (eventProjection_eq_self_iff (parameterSupport S(A)) _).mpr (hu.trans hd)
    rwa [eventProjection_comp_eventProjection, inf_eq_left.mpr hABsupport] at hproj

set_option maxHeartbeats 800000 in
include hA in
/-- Definability of the coordinate slices recovers the common projection
before any choice of enumeration or construction of a positive sum. -/
theorem parameterProjections_eq_of_coordinateSlices_mem_realDefinableClosure [Finite ι]
    (hAB : S(A) ⊆ S(B)) (v : ι → BooleanNakanoSpace μ p)
    (hSlices : ∀ i (t : Levels), slice[S(B),v i,t] ∈ dcl(A)) :
    ∀ i, proj[S(A)] (v i) = proj[S(B)] (v i) := by
  apply (parameterProjections_eq_iff_coordinateSliceSupport_le hp hK hM hfull hsat hhom hκ
    hB hAB v).mpr
  exact iSup_le fun i => iSup_le fun t => mem_eventBand_iff.mp
    (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA (hSlices i t))

set_option maxHeartbeats 1000000 in
include hA in
/-- Lemma 10.3 and its series (10.7). Coordinate slices definable over the
smaller base recover the band projection and supply the positive covering sum. -/
theorem coordinateSliceSupportSum_spec [Finite ι]
    (hAB : S(A) ⊆ S(B)) (v : ι → BooleanNakanoSpace μ p)
    (hSlices : ∀ i (t : Levels), slice[S(B),v i,t] ∈ dcl(A))
    (e : ℕ → ι × Levels) (he : Function.Surjective e)
    (hu : ∃ i, proj[S(B)] (v i) ≠ 0) :
    let g (j : ℕ) := slice[S(B),v (e j).1,(e j).2]
    let b := coordinateSliceSupportSum S(B) v e
    (∀ i, proj[S(A)] (v i) = proj[S(B)] (v i)) ∧
      HasSum (positiveSupportSummand g) b ∧ 0 ≤ b ∧ b ≠ 0 ∧ b ∈ dcl(A) ∧
      b ∈ ClosedBanachSublattice.generated (Set.range g) ∧
      σ b.scalar = coordinateSliceSupport S(B) v ∧
      ∀ i, proj[S(B)] (v i) ∈ principalBand b := by
  intro g b
  have hs : σ b.scalar = coordinateSliceSupport S(B) v := support_coordinateSliceSupportSum S(B) v e he
  have hcover (i : ι) : σ (proj[S(B)] (v i)).scalar ≤ σ b.scalar := hs.symm ▸
    support_projection_le_coordinateSliceSupport hp hK hM hfull hsat hhom hκ hB v i
  have hbD : b ∈ dcl(A) := by
    have hb := positiveSupportSum_mem (ClosedBanachSublattice.generated dcl(A)) g
      (fun j => ClosedBanachSublattice.subset_generated _ (hSlices (e j).1 (e j).2))
    exact (generated_realDefinableClosure_eq hp A hsat hhom hκ.le hA) ▸ hb
  have hb : b ≠ 0 := by
    obtain ⟨i, hi⟩ := hu
    intro hb₀
    have hzero : σ (0 : X).scalar = ⊥ := by
      simpa only [top_inf_eq] using (eventProjection_eq_zero_iff (e := (⊤ : C)) (x := (0 : X))).mp
        (eventProjection_zero ⊤)
    have hle := hcover i
    rw [hb₀, hzero] at hle
    have hz : eventProjection (⊤ : C) (proj[S(B)] (v i)) = 0 :=
      eventProjection_eq_zero_iff.mpr (by simpa only [top_inf_eq] using le_bot_iff.mp hle)
    exact hi (((eventProjection_eq_self_iff (⊤ : C) _).mpr le_top).symm.trans hz)
  exact ⟨parameterProjections_eq_of_coordinateSlices_mem_realDefinableClosure
      hp hK hM hfull hsat hhom hκ hA hB hAB v hSlices, (summable_positiveSupportSummand g).hasSum,
    positiveSupportSum_nonneg g, hb, hbD, positiveSupportSum_mem _ g
      (fun j => ClosedBanachSublattice.subset_generated _ (Set.mem_range_self j)), hs,
    fun i => (mem_principalBand_iff_support_le _ _).mpr (hcover i)⟩

end
end NakanoLattices.BooleanNakanoSpace
