import ConditionalKernelsNondividing.StrictLocalizationEvents

/-! Null sets and arbitrary a.e. predicates are local on the ACTUAL
strict-localization pieces, without a measurability hypothesis on the
predicate. Measurable null hulls are glued before taking their union. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Axioms2.StrictLocalization μ)

theorem strictLocalization_measure_zero_iff_all (s : Set Ω) :
    μ s = 0 ↔ ∀ i, μ (s ∩ D.piece i) = 0 := by
  constructor
  · intro h i
    exact measure_mono_null inter_subset_left h
  · intro h
    let N (i : D.Index) := toMeasurable μ (s ∩ D.piece i)
    have hN : ∀ i, MeasurableSet (N i) := fun i => measurableSet_toMeasurable μ _
    have hnull : μ (strictLocalizationGlue D N) = 0 := by
      apply (strictLocalization_measure_zero_iff D _ (measurableSet_strictLocalizationGlue D N hN)).mpr
      intro i
      rw [strictLocalizationGlue_inter_piece]
      apply measure_mono_null inter_subset_left
      exact (measure_toMeasurable _).trans (h i)
    apply measure_mono_null _ hnull
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp
      (show x ∈ ⋃ i, D.piece i from D.iUnion_piece.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, (subset_toMeasurable μ _ ⟨hx, hi⟩), hi⟩

/-- ANY predicate, with no measurability premise, is a.e. true iff it
is a.e. true in EVERY actual finite section. -/
theorem strictLocalization_ae_iff_all {P : Ω → Prop} :
    (∀ᵐ x ∂μ, P x) ↔ ∀ i, ∀ᵐ x ∂μ.restrict (D.piece i), P x := by
  constructor
  · intro h i
    exact ae_restrict_of_ae h
  · intro h
    rw [ae_iff, strictLocalization_measure_zero_iff_all D]
    intro i
    have hi := ae_iff.mp (h i)
    rwa [Measure.restrict_apply' (D.measurableSet_piece i)] at hi

theorem strictLocalization_ae_le_iff_all (s t : Set Ω) :
    s ≤ᵐ[μ] t ↔ ∀ i, s ≤ᵐ[μ.restrict (D.piece i)] t :=
  strictLocalization_ae_iff_all D

end
end ConditionalKernelsNondividing
