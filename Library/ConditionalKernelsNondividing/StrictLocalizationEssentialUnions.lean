import ConditionalKernelsNondividing.StrictLocalizationNullLocality
import ConditionalKernelsNondividing.StrictLocalizationBooleanAlgebra

/-! Original global event suprema are ACTUAL essential unions even
against nonmeasurable upper bounds. Finite section witnesses and the
proved all-set null locality supply the required general construction. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Axioms2.StrictLocalization μ)

theorem strictLocalizationBoolean_ofSet_essentialUnion {ι : Type*}
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    {u : Set Ω} (hu : MeasurableSet u) (hU : IsEssentialUnion μ s u) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ u hu = ⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i) := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  apply le_antisymm
  · rw [← MeasureAlgebra.ofSet_representative μ (⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i)),
      MeasureAlgebra.ofSet_le_iff]
    apply hU.2
    intro i
    apply (MeasureAlgebra.ofSet_le_iff μ (hs i) (MeasureAlgebra.representative μ _).2).mp
    rw [MeasureAlgebra.ofSet_representative]
    exact le_iSup (fun i => MeasureAlgebra.ofSet μ (s i) (hs i)) i
  · exact iSup_le fun i => (MeasureAlgebra.ofSet_le_iff μ (hs i) hu).mpr (hU.1 i)

/-- The chosen ORIGINAL measurable supremum representative is the
least a.e. upper bound among ALL sets, not only measurable events. -/
theorem strictLocalization_isEssentialUnion_iSup {ι : Type*}
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    IsEssentialUnion μ s (MeasureAlgebra.representative μ
      (⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i))).1 := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  letI : ∀ k : D.Index, IsFiniteMeasure (μ.restrict (D.piece k)) := fun k =>
    ⟨by rw [Measure.restrict_apply_univ]; exact D.measure_piece_lt_top k⟩
  let e : MeasureAlgebra μ := ⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i)
  let u := MeasureAlgebra.representative μ e
  constructor
  · intro i
    apply (MeasureAlgebra.ofSet_le_iff μ (hs i) u.2).mp
    rw [MeasureAlgebra.ofSet_representative]
    exact le_iSup (fun j => MeasureAlgebra.ofSet μ (s j) (hs j)) i
  · intro v hv
    apply (strictLocalization_ae_le_iff_all D u.1 v).mpr
    intro k
    obtain ⟨K, hK, hU⟩ := exists_countable_isEssentialUnion (μ := μ.restrict (D.piece k)) s hs
    have hUm : MeasurableSet (⋃ i ∈ K, s i) := MeasurableSet.biUnion hK (fun i _ => hs i)
    have hclass : MeasureAlgebra.ofSet (μ.restrict (D.piece k)) (⋃ i ∈ K, s i) hUm =
        ⨆ i, MeasureAlgebra.ofSet (μ.restrict (D.piece k)) (s i) (hs i) :=
      MeasureAlgebra.ofSet_essentialUnion _ s hs hUm hU
    have hsection : MeasureAlgebra.ofSet (μ.restrict (D.piece k)) u.1 u.2 =
        ⨆ i, MeasureAlgebra.ofSet (μ.restrict (D.piece k)) (s i) (hs i) := by
      let E := strictLocalizationEventOrderIso D
      calc
        _ = (E e) k := rfl
        _ = ⨆ i, (E (MeasureAlgebra.ofSet μ (s i) (hs i))) k := by
          simpa only [e, iSup_apply] using
            congrArg (fun z => z k) (E.map_iSup (fun i => MeasureAlgebra.ofSet μ (s i) (hs i)))
        _ = ⨆ i, MeasureAlgebra.ofSet (μ.restrict (D.piece k)) (s i) (hs i) :=
          iSup_congr fun i => strictLocalizationEventSection_ofSet D k (s i) (hs i)
    have hue : u.1 =ᵐ[μ.restrict (D.piece k)] (⋃ i ∈ K, s i) :=
      (MeasureAlgebra.ofSet_eq_iff _ u.2 hUm).mp (hsection.trans hclass.symm)
    exact hue.le.trans (hU.2 v (fun i => ae_restrict_of_ae (hv i)))

end
end ConditionalKernelsNondividing
