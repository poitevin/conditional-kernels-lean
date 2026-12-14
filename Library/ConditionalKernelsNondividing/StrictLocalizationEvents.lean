import Axioms2.SigmaMeasure
import ConditionalKernelsNondividing.FiniteMeasureAlgebra

/-! Actual measurable-event gluing along the EXISTING strict
localization. Arbitrary index sets are allowed; no uncountable union
of null sets is taken without the presentation's locality theorem. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Axioms2.StrictLocalization μ)

theorem strictLocalization_measure_zero_iff (s : Set Ω) (hs : MeasurableSet s) :
    μ s = 0 ↔ ∀ i, μ (s ∩ D.piece i) = 0 := by
  rw [D.measure_eq_tsum hs, ENNReal.tsum_eq_zero]

/-- For measurable predicates, local almost-everywhere truth on EVERY
finite section is equivalent to global almost-everywhere truth. -/
theorem strictLocalization_ae_iff {P : Ω → Prop} (hP : MeasurableSet {x | P x}) :
    (∀ᵐ x ∂μ, P x) ↔ ∀ i, ∀ᵐ x ∂μ.restrict (D.piece i), P x := by
  constructor
  · intro h i
    exact ae_restrict_of_ae h
  · intro h
    have hbad : MeasurableSet {x | ¬ P x} := hP.compl
    rw [ae_iff, strictLocalization_measure_zero_iff D _ hbad]
    intro i
    have hi := ae_iff.mp (h i)
    simpa only [Measure.restrict_apply hbad] using hi

theorem strictLocalization_ae_le_iff (s t : Set Ω)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    s ≤ᵐ[μ] t ↔ ∀ i, s ≤ᵐ[μ.restrict (D.piece i)] t := by
  have hset : {x | x ∈ s → x ∈ t} = sᶜ ∪ t := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  apply strictLocalization_ae_iff D
  change MeasurableSet {x | x ∈ s → x ∈ t}
  rw [hset]
  exact hs.compl.union ht

/-- The actual union of sets lying in distinct presentation pieces
has exactly the prescribed section, even for uncountable Index. -/
theorem strictLocalization_iUnion_inter_piece (s : D.Index → Set Ω)
    (hsub : ∀ i, s i ⊆ D.piece i) (i : D.Index) :
    (⋃ j, s j) ∩ D.piece i = s i := by
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · simpa only [hji] using hxj
    · exact False.elim ((Set.disjoint_left.mp (D.pairwise hji)) (hsub j hxj) hxi)
  · intro hx
    exact ⟨mem_iUnion.mpr ⟨i, hx⟩, hsub i hx⟩

def strictLocalizationGlue (s : D.Index → Set Ω) : Set Ω :=
  ⋃ i, s i ∩ D.piece i

theorem strictLocalizationGlue_inter_piece (s : D.Index → Set Ω) (i : D.Index) :
    strictLocalizationGlue D s ∩ D.piece i = s i ∩ D.piece i :=
  strictLocalization_iUnion_inter_piece D (fun j => s j ∩ D.piece j)
    (fun _ => inter_subset_right) i

theorem measurableSet_strictLocalizationGlue (s : D.Index → Set Ω)
    (hs : ∀ i, MeasurableSet (s i)) : MeasurableSet (strictLocalizationGlue D s) := by
  apply D.measurableSet_iff.mpr
  intro i
  rw [strictLocalizationGlue_inter_piece]
  exact (hs i).inter (D.measurableSet_piece i)

theorem strictLocalizationGlue_ae_piece (s : D.Index → Set Ω) (i : D.Index) :
    strictLocalizationGlue D s =ᵐ[μ.restrict (D.piece i)] s i := by
  filter_upwards [ae_restrict_mem (D.measurableSet_piece i)] with x hx
  apply propext
  have h := congrArg (fun t : Set Ω => x ∈ t) (strictLocalizationGlue_inter_piece D s i)
  simpa only [mem_inter_iff, hx, and_true] using Iff.of_eq h

end
end ConditionalKernelsNondividing
