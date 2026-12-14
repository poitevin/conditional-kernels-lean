import Nakano.Analysis.Atomless
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.Lindelof

/-! On a Lindelöf space, outer regularity converts null singletons into
measure-algebra atomlessness. This justifies the stronger atomlessness
notion used by the Nakano model theorem for the concrete interval source. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Set

/-- An outer regular measure with null singletons is atomless in the
measure-algebra sense on a Lindelöf space with measurable open sets. -/
theorem isAtomlessMeasure_of_outerRegular_noAtoms
    {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [Measure.OuterRegular μ] [NoAtoms μ] : IsAtomlessMeasure μ := by
  intro s hs hspos hsfin
  have hpos : 0 < μ s := (ENNReal.toReal_pos_iff.mp hspos).1
  choose U hsub hopen hlt using fun x : X =>
    ({x} : Set X).exists_isOpen_lt_of_lt (μ := μ) (μ s) (by simpa using hpos)
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hsub x (mem_singleton x)⟩
  obtain ⟨D, hD, hcoverD⟩ := isLindelof_univ.elim_countable_subcover U hopen hcover
  have hsome : ∃ x ∈ D, 0 < μ (s ∩ U x) := by
    by_contra hnone
    have hzero (x : X) (hx : x ∈ D) : μ (s ∩ U x) = 0 := by
      exact le_antisymm (le_of_not_gt fun h => hnone ⟨x, hx, h⟩) bot_le
    have hcovers : s ⊆ ⋃ x ∈ D, s ∩ U x := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcoverD (mem_univ x))
      exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩
    exact hpos.ne' (measure_mono_null hcovers ((measure_biUnion_null_iff hD).mpr hzero))
  obtain ⟨x, hx, hxpos⟩ := hsome
  have hfin : μ (s ∩ U x) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hsfin
  refine ⟨s ∩ U x, hs.inter (hopen x).measurableSet, inter_subset_left,
    ENNReal.toReal_pos hxpos.ne' hfin, ?_⟩
  exact (ENNReal.toReal_lt_toReal hfin hsfin).mpr
    ((measure_mono inter_subset_right).trans_lt (hlt x))

end ConditionalKernelsNondividing
