import ConditionalKernelsNondividing.StrictLocalizationEssentialUnions
import ConditionalKernelsNondividing.StrictLocalizationSigmaEvents
import ConditionalKernelsNondividing.BooleanFiniteMassPartition

/-! The ORIGINAL quotient of ANY strictly localizable measure carries
actual strictly positive sigma mass and is semifinite. Global measure
finiteness is absent; all Boolean data uses the constructed original order. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Axioms2.StrictLocalization μ)

theorem strictLocalization_mass_eq_zero_iff (e : MeasureAlgebra μ) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.mass μ e = 0 ↔ e = ⊥ := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  rw [← MeasureAlgebra.ofSet_representative μ e, MeasureAlgebra.mass_ofSet,
    ← strictLocalizationBoolean_ofSet_empty D, MeasureAlgebra.ofSet_eq_iff, ae_eq_empty]

theorem strictLocalization_mass_bot :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.mass μ ⊥ = 0 := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  exact (strictLocalization_mass_eq_zero_iff D ⊥).mpr rfl

theorem strictLocalization_mass_top :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.mass μ ⊤ = μ univ := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  rw [← strictLocalizationBoolean_ofSet_univ D, MeasureAlgebra.mass_ofSet]

/-- Countable additivity on ORIGINAL disjoint quotient events, even when
chosen representatives overlap on null events. -/
theorem strictLocalization_mass_iSup {ι : Type*} [Countable ι]
    (e : ι → MeasureAlgebra μ) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    Pairwise (fun i j => Disjoint (e i) (e j)) →
      MeasureAlgebra.mass μ (⨆ i, e i) = ∑' i, MeasureAlgebra.mass μ (e i) := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  intro hdisj
  let s (i : ι) := MeasureAlgebra.representative μ (e i)
  have hclass (i : ι) : MeasureAlgebra.ofSet μ (s i).1 (s i).2 = e i :=
    MeasureAlgebra.ofSet_representative μ (e i)
  have hsup : MeasureAlgebra.ofSet μ (⋃ i, (s i).1)
      (MeasurableSet.iUnion fun i => (s i).2) = ⨆ i, e i := by
    rw [strictLocalizationBoolean_ofSet_iUnion D (fun i => (s i).1) (fun i => (s i).2)]
    simp only [hclass]
  rw [← hsup, MeasureAlgebra.mass_ofSet]
  have hd : Pairwise fun i j => AEDisjoint μ (s i).1 (s j).1 := by
    intro i j hij
    change μ ((s i).1 ∩ (s j).1) = 0
    rw [← MeasureAlgebra.mass_ofSet μ _ ((s i).2.inter (s j).2),
      strictLocalizationBoolean_ofSet_inter D (s i).1 (s j).1 (s i).2 (s j).2, hclass, hclass,
      disjoint_iff.mp (hdisj hij), strictLocalization_mass_bot D]
  simpa only [MeasureAlgebra.mass, s] using measure_iUnion₀ hd (fun i => (s i).2.nullMeasurableSet)

/-- The ACTUAL quotient sigma-mass data, with EXACT original event mass. -/
def strictLocalizationBooleanSigmaMeasureData :
    letI := strictLocalizationCompleteBooleanAlgebra D
    BooleanSigmaMeasureData (MeasureAlgebra μ) (fun e => ⨆ n : ℕ, e n) := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  exact {
    mass := MeasureAlgebra.mass μ
    mass_eq_zero_iff := strictLocalization_mass_eq_zero_iff D
    mass_disjointSup := fun e he => strictLocalization_mass_iSup D e he }

theorem strictLocalizationBooleanSigmaMeasureData_ofSet (s : Set Ω) (hs : MeasurableSet s) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    (strictLocalizationBooleanSigmaMeasureData D).mass (MeasureAlgebra.ofSet μ s hs) = μ s :=
  MeasureAlgebra.mass_ofSet μ s hs

/-- A nonzero original measurable event meets an ACTUAL localization piece
in positive finite mass; the finite witness is derived from exact mass decomposition. -/
theorem strictLocalization_exists_positive_finite_inter_piece
    (s : Set Ω) (hs : MeasurableSet s) (hpos : μ s ≠ 0) :
    ∃ i : D.Index, 0 < μ (s ∩ D.piece i) ∧ μ (s ∩ D.piece i) < ∞ := by
  have hnot : ¬ ∀ i : D.Index, μ (s ∩ D.piece i) = 0 := by
    intro hall
    apply hpos
    rw [D.measure_eq_tsum hs]
    simp only [hall, tsum_zero]
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  exact ⟨i, bot_lt_iff_ne_bot.mpr hi,
    (measure_mono inter_subset_right).trans_lt (D.measure_piece_lt_top i)⟩

/-- The ORIGINAL complete Boolean quotient is semifinite in the precise
intrinsic sense: EVERY nonzero event contains a nonzero finite-mass event. -/
theorem strictLocalizationBooleanSigmaMeasureData_semifinite :
    letI := strictLocalizationCompleteBooleanAlgebra D
    (strictLocalizationBooleanSigmaMeasureData D).IsSemifinite := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  intro e he
  let s := MeasureAlgebra.representative μ e
  have hpos : μ s.1 ≠ 0 := by
    intro h
    exact he ((strictLocalization_mass_eq_zero_iff D e).mp h)
  obtain ⟨i, hi, hfin⟩ := strictLocalization_exists_positive_finite_inter_piece D s.1 s.2 hpos
  let b := MeasureAlgebra.ofSet μ (s.1 ∩ D.piece i) (s.2.inter (D.measurableSet_piece i))
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [← MeasureAlgebra.ofSet_representative μ e]
    exact (MeasureAlgebra.ofSet_le_iff μ _ _).mpr (Eventually.of_forall fun _ h => h.1)
  · intro hb
    have hzero : MeasureAlgebra.mass μ b = 0 := (strictLocalization_mass_eq_zero_iff D b).mpr hb
    have : μ (s.1 ∩ D.piece i) = 0 := by simpa only [b, MeasureAlgebra.mass_ofSet] using hzero
    exact hi.ne' this
  · change MeasureAlgebra.mass μ b < ∞
    simpa only [b, MeasureAlgebra.mass_ofSet] using hfin

end
end ConditionalKernelsNondividing
