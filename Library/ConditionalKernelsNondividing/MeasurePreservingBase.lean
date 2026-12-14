import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Nakano.Analysis.Atomless
import Nakano.Analysis.EssentialRange

/-! Atomlessness and exponent laws for relative-product bases. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y} {π : Y → Ω}

/-- A measure with a finite atomless measure-preserving image is atomless.
Pull back a countable partition whose cells are smaller than the set to split. -/
theorem isAtomlessMeasure_of_measurePreserving [IsFiniteMeasure μ]
    (hπ : MeasurePreserving π ν μ) (hμ : IsAtomlessMeasure μ) : IsAtomlessMeasure ν := by
  intro s hs hpos hfin
  obtain ⟨D, hD, _, hdata, hrem⟩ := hμ.exists_countable_partition_measureReal_lt
    MeasurableSet.univ (measure_ne_top μ univ) hpos
  have hsmall (t : Set Ω) (ht : t ∈ D) : ν.real (s ∩ π ⁻¹' t) < ν.real s := by
    have htm : NullMeasurableSet t μ := (hdata t ht).1.nullMeasurableSet
    have hfin' : ν (π ⁻¹' t) ≠ ∞ := by
      rw [hπ.measure_preimage htm]
      exact measure_ne_top μ t
    have hlt := (hdata t ht).2.2.2
    rw [← hπ.measureReal_preimage htm] at hlt
    exact (measureReal_mono inter_subset_right hfin').trans_lt hlt
  have hsome : ∃ t ∈ D, 0 < ν.real (s ∩ π ⁻¹' t) := by
    by_contra hnone
    have hnull (t : Set Ω) (ht : t ∈ D) : ν (s ∩ π ⁻¹' t) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top_of_subset inter_subset_left hfin)).mp
      exact le_antisymm (le_of_not_gt fun h => hnone ⟨t, ht, h⟩) measureReal_nonneg
    have hrem₀ : μ (⋃₀ D)ᶜ = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      simpa only [compl_eq_univ_diff] using hrem
    have hremM : MeasurableSet (⋃₀ D)ᶜ := (MeasurableSet.sUnion hD fun t ht => (hdata t ht).1).compl
    have hremν : ν (π ⁻¹' (⋃₀ D)ᶜ) = 0 :=
      (hπ.measure_preimage hremM.nullMeasurableSet).trans hrem₀
    have hcover : s ⊆ (⋃ t ∈ D, s ∩ π ⁻¹' t) ∪ π ⁻¹' (⋃₀ D)ᶜ := by
      intro y hy
      by_cases hy' : π y ∈ ⋃₀ D
      · obtain ⟨t, ht, hyt⟩ := mem_sUnion.mp hy'
        exact Or.inl (mem_iUnion₂.mpr ⟨t, ht, hy, hyt⟩)
      · exact Or.inr hy'
    have hszero := measure_mono_null hcover
      (measure_union_null ((measure_biUnion_null_iff hD).mpr hnull) hremν)
    exact hpos.ne' (by simp only [measureReal_def, hszero, ENNReal.toReal_zero])
  obtain ⟨t, ht, htpos⟩ := hsome
  exact ⟨s ∩ π ⁻¹' t, hs.inter (hπ.measurable (hdata t ht).1), inter_subset_left,
    htpos, hsmall t ht⟩

variable {p : Exponent Ω} {q : Exponent Y}

/-- Measure-preserving pullback retains the entire law of the exponent. -/
theorem map_exponent_eq_of_measurePreserving (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) : ν.map q = μ.map p := by
  rw [Measure.map_congr hq, ← Measure.map_map p.measurable_toFun hπ.measurable, hπ.map_eq]

/-- Measure-preserving pullback retains the points of the essential range. -/
theorem hasEssentialRange_iff_of_measurePreserving (hπ : MeasurePreserving π ν μ)
    (hq : (q : Y → ℝ) =ᵐ[ν] ((p : Ω → ℝ) ∘ π)) (K : Set ℝ) :
    q.HasEssentialRange ν K ↔ p.HasEssentialRange μ K := by
  have hmap := map_exponent_eq_of_measurePreserving hπ hq
  unfold Exponent.HasEssentialRange
  simp_rw [← Measure.map_apply q.measurable_toFun measurableSet_ball,
    ← Measure.map_apply p.measurable_toFun measurableSet_ball, hmap]

end ConditionalKernelsNondividing
