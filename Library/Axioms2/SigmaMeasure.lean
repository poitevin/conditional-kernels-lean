import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Nakano.Analysis.Atomless

/-! Strict localization of the sum of an arbitrary family of finite measures. -/

namespace Axioms2

open MeasureTheory Set Filter
open scoped ENNReal

universe u w

/-- A partition into measurable pieces of finite measure whose sections
determine the measurable sets and their measures. -/
structure StrictLocalization {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) where
  Index : Type u
  piece : Index → Set Ω
  measurableSet_piece : ∀ i, MeasurableSet (piece i)
  measure_piece_lt_top : ∀ i, μ (piece i) < ∞
  pairwise : Pairwise fun i j => Disjoint (piece i) (piece j)
  iUnion_piece : ⋃ i, piece i = univ
  measurableSet_iff {s : Set Ω} : MeasurableSet s ↔ ∀ i, MeasurableSet (s ∩ piece i)
  measure_eq_tsum {s : Set Ω} : MeasurableSet s → μ s = ∑' i, μ (s ∩ piece i)

namespace SigmaMeasure

variable {ι : Type u} {Ω : ι → Type w} [∀ i, MeasurableSpace (Ω i)]

theorem measurableSet_iff {s : Set (Sigma Ω)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

theorem measurable_mk (i : ι) : Measurable (Sigma.mk i : Ω i → Sigma Ω) :=
  fun _ hs => measurableSet_iff.mp hs i

theorem measurable_iff {β : Type*} [MeasurableSpace β] {f : Sigma Ω → β} :
    Measurable f ↔ ∀ i, Measurable (fun ω => f ⟨i, ω⟩) :=
  ⟨fun hf i => hf.comp (measurable_mk i), fun hf _ hs =>
    measurableSet_iff.mpr fun i => hf i hs⟩

def piece (i : ι) : Set (Sigma Ω) := {ω | ω.1 = i}

open scoped Classical in
omit [∀ i, MeasurableSpace (Ω i)] in
private theorem preimage_inter_piece (s : Set (Sigma Ω)) (i j : ι) :
    Sigma.mk j ⁻¹' (s ∩ piece i) =
      if j = i then Sigma.mk j ⁻¹' s else ∅ := by
  classical
  ext ω
  by_cases h : j = i <;> simp [piece, h]

theorem measurableSet_piece (i : ι) : MeasurableSet (piece (Ω := Ω) i) := by
  apply measurableSet_iff.mpr
  intro j
  classical
  have h := preimage_inter_piece (Ω := Ω) univ i j
  rw [univ_inter] at h
  rw [h]
  split_ifs <;> simp

/-- The direct sum of the measures on the fibers of a dependent sum. -/
noncomputable def measure (μ : ∀ i, Measure (Ω i)) : Measure (Sigma Ω) :=
  Measure.sum fun i => Measure.map (Sigma.mk i) (μ i)

theorem measure_apply (μ : ∀ i, Measure (Ω i)) {s : Set (Sigma Ω)}
    (hs : MeasurableSet s) :
    measure μ s = ∑' i, μ i (Sigma.mk i ⁻¹' s) := by
  rw [measure, Measure.sum_apply _ hs]
  congr 1
  funext i
  exact Measure.map_apply (measurable_mk i) hs

theorem measure_inter_piece (μ : ∀ i, Measure (Ω i)) {s : Set (Sigma Ω)}
    (hs : MeasurableSet s) (i : ι) :
    measure μ (s ∩ piece i) = μ i (Sigma.mk i ⁻¹' s) := by
  classical
  rw [measure_apply μ (hs.inter (measurableSet_piece i))]
  simp_rw [preimage_inter_piece]
  rw [tsum_eq_single i]
  · rw [if_pos rfl]
  · intro j hj
    rw [if_neg hj, measure_empty]

/-- The direct sum of finite measures is strictly localizable, even for an
uncountable index type. -/
noncomputable def strictLocalization (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)] :
    StrictLocalization.{u, max u w} (measure μ) where
  Index := ι
  piece := piece
  measurableSet_piece := measurableSet_piece
  measure_piece_lt_top i := by
    rw [← univ_inter (piece i), measure_inter_piece μ MeasurableSet.univ, preimage_univ]
    exact measure_lt_top (μ i) univ
  pairwise i j hij := Set.disjoint_left.mpr fun ω (hi : ω.1 = i) (hj : ω.1 = j) =>
    hij (hi.symm.trans hj)
  iUnion_piece := eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨ω.1, rfl⟩
  measurableSet_iff := by
    intro s
    refine ⟨fun hs i => hs.inter (measurableSet_piece i), fun hs => measurableSet_iff.mpr ?_⟩
    intro i
    have h := measurableSet_iff.mp (hs i) i
    classical
    rwa [preimage_inter_piece, if_pos rfl] at h
  measure_eq_tsum := by
    intro s hs
    simp_rw [measure_inter_piece μ hs]
    exact measure_apply μ hs

private theorem measurableEmbedding_mk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : Ω i → Sigma Ω) := by
  have hinj : Function.Injective (Sigma.mk i : Ω i → Sigma Ω) := fun _ _ h =>
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  refine ⟨hinj, measurable_mk i, fun s hs => measurableSet_iff.mpr fun j => ?_⟩
  by_cases hij : j = i
  · subst j
    rwa [Set.preimage_image_eq _ hinj]
  · have hempty : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨a, _, ha⟩
      exact hij (congrArg Sigma.fst ha).symm
    simp [hempty]

/-- A positive finite-measure set has a positive section, which can be split
within its own fiber. -/
theorem isAtomlessMeasure (μ : ∀ i, Measure (Ω i))
    (hμ : ∀ i, IsAtomlessMeasure (μ i)) : IsAtomlessMeasure (measure μ) := by
  intro s hs hpos hfin
  have hne : measure μ s ≠ 0 := (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  rw [measure_apply μ hs] at hne
  have hsome : ∃ i, μ i (Sigma.mk i ⁻¹' s) ≠ 0 := by
    by_contra! hzero
    exact hne (ENNReal.tsum_eq_zero.mpr hzero)
  obtain ⟨i, hi⟩ := hsome
  have hle : μ i (Sigma.mk i ⁻¹' s) ≤ measure μ s := by
    rw [measure_apply μ hs]
    exact ENNReal.le_tsum i
  have hifin := ne_of_lt (hle.trans_lt (lt_top_iff_ne_top.mpr hfin))
  have hipos : 0 < (μ i).real (Sigma.mk i ⁻¹' s) := ENNReal.toReal_pos hi hifin
  obtain ⟨t, ht, hts, htpos, htlt⟩ :=
    hμ i (measurableSet_iff.mp hs i) hipos hifin
  let b := Sigma.mk i '' t
  have hb : MeasurableSet b := (measurableEmbedding_mk i).measurableSet_image.mpr ht
  have hbpiece : b ⊆ piece i := by
    rintro _ ⟨a, _, rfl⟩
    rfl
  have heq : (measure μ).real b = (μ i).real t := by
    unfold Measure.real
    rw [← Set.inter_eq_left.mpr hbpiece, measure_inter_piece μ hb,
      Set.preimage_image_eq _ (measurableEmbedding_mk i).injective]
  refine ⟨b, hb, Set.image_subset_iff.mpr hts, heq ▸ htpos, ?_⟩
  rw [heq]
  exact htlt.trans_le (ENNReal.toReal_mono hfin hle)

theorem lintegral_eq_tsum (μ : ∀ i, Measure (Ω i)) {f : Sigma Ω → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(measure μ) = ∑' i, ∫⁻ ω, f ⟨i, ω⟩ ∂(μ i) := by
  rw [measure, lintegral_sum_measure]
  congr 1
  funext i
  exact lintegral_map hf (measurable_mk i)

theorem ae_iff (μ : ∀ i, Measure (Ω i)) {p : Sigma Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) :
    (∀ᵐ ω ∂measure μ, p ω) ↔ ∀ i, ∀ᵐ ω ∂μ i, p ⟨i, ω⟩ := by
  rw [measure, Measure.ae_sum_iff' hp]
  exact forall_congr' fun i => ae_map_iff (measurable_mk i).aemeasurable hp

end SigmaMeasure
end Axioms2
