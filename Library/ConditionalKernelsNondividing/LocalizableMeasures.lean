import Axioms2.SigmaMeasure

/-! Strict localizations for restrictions and sums of measures. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set
open scoped ENNReal

universe u

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite measure is strictly localizable with the entire space as its
single piece. -/
def strictLocalizationOfFiniteMeasure (μ : Measure Ω) [IsFiniteMeasure μ] :
    Axioms2.StrictLocalization.{u} μ where
  Index := PUnit
  piece _ := univ
  measurableSet_piece _ := MeasurableSet.univ
  measure_piece_lt_top _ := measure_lt_top μ univ
  pairwise _ _ h := (h (Subsingleton.elim _ _)).elim
  iUnion_piece := eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨PUnit.unit, mem_univ ω⟩
  measurableSet_iff := by simp
  measure_eq_tsum := by simp

/-- Restricting the measure retains the same localization pieces. -/
def strictLocalizationRestrict (D : Axioms2.StrictLocalization μ) {s : Set Ω}
    (hs : MeasurableSet s) : Axioms2.StrictLocalization (μ.restrict s) where
  Index := D.Index
  piece := D.piece
  measurableSet_piece := D.measurableSet_piece
  measure_piece_lt_top i :=
    (Measure.restrict_le_self (μ := μ) (s := s) (D.piece i)).trans_lt (D.measure_piece_lt_top i)
  pairwise := D.pairwise
  iUnion_piece := D.iUnion_piece
  measurableSet_iff := D.measurableSet_iff
  measure_eq_tsum {t} ht := by
    rw [Measure.restrict_apply ht, D.measure_eq_tsum (ht.inter hs)]
    apply tsum_congr
    intro i
    rw [Measure.restrict_apply (ht.inter (D.measurableSet_piece i)), inter_right_comm]

section Sum

variable {ι : Type*} {Y : ι → Type*}

private theorem sigmaMk_injective (i : ι) : Function.Injective (Sigma.mk i : Y i → Sigma Y) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem preimage_mk_image_of_ne {i j : ι} (h : j ≠ i) (s : Set (Y i)) :
    Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨x, _, hxy⟩ := hy
  exact h (congrArg Sigma.fst hxy).symm

variable [∀ i, MeasurableSpace (Y i)]

private theorem measurableSet_image_mk (i : ι) {s : Set (Y i)} (hs : MeasurableSet s) :
    MeasurableSet (Sigma.mk i '' s) := by
  apply Axioms2.SigmaMeasure.measurableSet_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    rwa [preimage_image_eq _ (sigmaMk_injective i)]
  · rw [preimage_mk_image_of_ne h]
    exact MeasurableSet.empty

private theorem measure_inter_image_mk (ρ : ∀ i, Measure (Y i)) (i : ι)
    {s : Set (Sigma Y)} (hs : MeasurableSet s) {t : Set (Y i)} (ht : MeasurableSet t) :
    Axioms2.SigmaMeasure.measure ρ (s ∩ Sigma.mk i '' t) =
      ρ i (Sigma.mk i ⁻¹' s ∩ t) := by
  have hsub : s ∩ Sigma.mk i '' t ⊆ Axioms2.SigmaMeasure.piece i := by
    rintro _ ⟨_, x, _, rfl⟩
    rfl
  rw [← inter_eq_left.mpr hsub,
    Axioms2.SigmaMeasure.measure_inter_piece ρ (hs.inter (measurableSet_image_mk i ht)),
    preimage_inter, preimage_image_eq _ (sigmaMk_injective i)]

/-- Strict localizations of the fibers combine to a strict localization
of their dependent sum. -/
def strictLocalizationSigmaMeasure (ρ : ∀ i, Measure (Y i))
    (D : ∀ i, Axioms2.StrictLocalization.{u} (ρ i)) :
    Axioms2.StrictLocalization (Axioms2.SigmaMeasure.measure ρ) := by
  let t (j : Σ i, (D i).Index) : Set (Sigma Y) := Sigma.mk j.1 '' (D j.1).piece j.2
  have ht (j : Σ i, (D i).Index) : MeasurableSet (t j) :=
    measurableSet_image_mk j.1 ((D j.1).measurableSet_piece j.2)
  refine { Index := Σ i, (D i).Index
           piece := t
           measurableSet_piece := ht
           measure_piece_lt_top := ?_
           pairwise := ?_
           iUnion_piece := ?_
           measurableSet_iff := ?_
           measure_eq_tsum := ?_ }
  · rintro ⟨i, j⟩
    change Axioms2.SigmaMeasure.measure ρ (Sigma.mk i '' (D i).piece j) < ∞
    rw [← univ_inter (Sigma.mk i '' (D i).piece j),
      measure_inter_image_mk ρ i MeasurableSet.univ ((D i).measurableSet_piece j),
      preimage_univ, univ_inter]
    exact (D i).measure_piece_lt_top j
  · rintro ⟨i, j⟩ ⟨k, l⟩ hjl
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hki : k = i := congrArg Sigma.fst hxy
    subst k
    have h : j ≠ l := fun he => hjl (by rw [he])
    exact Set.disjoint_left.mp ((D i).pairwise h) hx ((sigmaMk_injective i hxy) ▸ hy)
  · apply eq_univ_of_forall
    rintro ⟨i, x⟩
    have hx : x ∈ ⋃ j, (D i).piece j := (D i).iUnion_piece.symm ▸ mem_univ x
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i, j⟩, ⟨x, hj, rfl⟩⟩
  · intro s
    refine ⟨fun hs i => hs.inter (ht i), fun hs => Axioms2.SigmaMeasure.measurableSet_iff.mpr ?_⟩
    intro i
    apply (D i).measurableSet_iff.mpr
    intro j
    have h := Axioms2.SigmaMeasure.measurableSet_iff.mp (hs ⟨i, j⟩) i
    change MeasurableSet (Sigma.mk i ⁻¹' (s ∩ Sigma.mk i '' (D i).piece j)) at h
    rwa [preimage_inter, preimage_image_eq _ (sigmaMk_injective i)] at h
  · intro s hs
    rw [Axioms2.SigmaMeasure.measure_apply ρ hs, ENNReal.tsum_sigma']
    apply tsum_congr
    intro i
    rw [(D i).measure_eq_tsum (Axioms2.SigmaMeasure.measurableSet_iff.mp hs i)]
    exact tsum_congr fun j => (measure_inter_image_mk ρ i hs ((D i).measurableSet_piece j)).symm

end Sum

end

end ConditionalKernelsNondividing
