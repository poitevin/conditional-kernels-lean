import ConditionalKernelsNondividing.LocalizableMeasures
import ConditionalKernelsNondividing.RegularAtomlessness
import ContinuousLogic.Elementary.Universe
import NakanoLattices.MeasureAlgebras.CoordinateModel
import NakanoLattices.MeasureAlgebras.DyadicUnitIntervals
import NakanoLattices.Reconstruction.CompactClassification

/-! The exact-range atomless model on the manuscript's dyadic Lebesgue partition. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set TopologicalSpace
open scoped ENNReal

noncomputable section

universe v

set_option autoImplicit false

/-- Lebesgue probability on the half-open unit interval. -/
def compactSourceMeasure : Measure ℝ := volume.restrict (Ico 0 1)

instance compactSourceMeasure_finite : IsFiniteMeasure compactSourceMeasure :=
  ⟨by rw [compactSourceMeasure, Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩

local notation "ρ" => compactSourceMeasure

local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance : BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance : Lattice (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toLattice

/-- The original Boolean event of a dyadic cell. -/
def compactSourceCell (n : ℕ) : MeasureAlgebra ρ :=
  MeasureAlgebra.ofSet ρ (unitDyadicCell n) (measurableSet_unitDyadicCell n)

theorem compactSourceCell_mass (n : ℕ) :
    MeasureAlgebra.mass ρ (compactSourceCell n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [compactSourceCell, MeasureAlgebra.mass_ofSet, compactSourceMeasure,
    Measure.restrict_apply (measurableSet_unitDyadicCell n),
    inter_eq_left.mpr (unitDyadicCell_subset n), volume_unitDyadicCell]

theorem compactSourceCell_iSup : coordinateModelCountableSup ρ compactSourceCell = ⊤ := by
  have h := (canonicalCoordinate ρ).map_iUnion unitDyadicCell measurableSet_unitDyadicCell
  change MeasureAlgebra.ofSet ρ (⋃ n, unitDyadicCell n) (MeasurableSet.iUnion measurableSet_unitDyadicCell) =
    coordinateModelCountableSup ρ compactSourceCell at h
  refine h.symm.trans ?_
  have htop : MeasureAlgebra.ofSet ρ univ MeasurableSet.univ = ⊤ :=
    (canonicalCoordinate ρ).map_univ
  rw [← htop]
  apply (MeasureAlgebra.ofSet_eq_iff ρ _ _).mpr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (show MeasurableSet (Ico 0 1 : Set ℝ) from
      measurableSet_Ico)]
    with x hx
  apply propext
  change x ∈ (⋃ n, unitDyadicCell n) ↔ x ∈ (univ : Set ℝ)
  rw [iUnion_unitDyadicCell]
  exact ⟨fun _ => mem_univ _, fun _ => hx⟩

theorem compactSourceCell_pairwise :
    Pairwise (fun i j => Disjoint (compactSourceCell i) (compactSourceCell j)) := by
  intro i j hij
  have hi := measurableSet_unitDyadicCell i
  have hj := measurableSet_unitDyadicCell j
  have he := Set.disjoint_iff_inter_eq_empty.mp (unitDyadicCell_pairwise hij)
  have h := (canonicalCoordinate ρ).map_inter (coordinateModelCountableSup_isLUB ρ) _ _ hi hj
  apply disjoint_iff.mpr
  change _ = compactSourceCell i ⊓ compactSourceCell j at h
  rw [← h]
  simpa only [he] using (canonicalCoordinate ρ).map_empty

private theorem exists_unitDyadicCell_of_mem {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∃ n, x ∈ unitDyadicCell n := by
  rw [← iUnion_unitDyadicCell] at hx
  exact mem_iUnion.mp hx

private def compactSourceCellIndex (x : ℝ) : ℕ := by
  classical
  exact if hx : x ∈ Ico 0 1 then Classical.choose (exists_unitDyadicCell_of_mem hx) else 0

private theorem compactSourceCellIndex_eq {x : ℝ} {n : ℕ} (hx : x ∈ unitDyadicCell n) :
    compactSourceCellIndex x = n := by
  classical
  unfold compactSourceCellIndex
  rw [dif_pos (unitDyadicCell_subset n hx)]
  by_contra hne
  exact Set.disjoint_left.mp (unitDyadicCell_pairwise hne)
    (Classical.choose_spec (exists_unitDyadicCell_of_mem (unitDyadicCell_subset n hx))) hx

private theorem preimage_compactSourceCellIndex (n : ℕ) :
    compactSourceCellIndex ⁻¹' {n} =
      unitDyadicCell n ∪ (if n = 0 then (Ico (0 : ℝ) 1)ᶜ else ∅) := by
  classical
  ext x
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · obtain ⟨k, hk⟩ := exists_unitDyadicCell_of_mem hx
    have hindex := compactSourceCellIndex_eq hk
    have he : x ∈ unitDyadicCell n ↔ k = n := by
      constructor
      · intro hn
        exact hindex.symm.trans (compactSourceCellIndex_eq hn)
      · rintro rfl
        exact hk
    simp only [mem_preimage, mem_singleton_iff, hindex, mem_union, he]
    by_cases hn : n = 0 <;> simp [hx, hn]
  · have hindex : compactSourceCellIndex x = 0 := by simp [compactSourceCellIndex, hx]
    have hncell : x ∉ unitDyadicCell n := fun h => hx (unitDyadicCell_subset n h)
    by_cases hn : n = 0 <;> simp [hindex, hncell, hx, hn, eq_comm]

private theorem measurable_compactSourceCellIndex : Measurable compactSourceCellIndex := by
  classical
  apply measurable_to_countable'
  intro n
  rw [preimage_compactSourceCellIndex]
  apply (measurableSet_unitDyadicCell n).union
  split_ifs
  · exact measurableSet_Ico.compl
  · exact MeasurableSet.empty

/-- Assign a dense sequence of exponent values to the dyadic cells.
The value outside the full-measure interval is the first sequence value. -/
def compactSourceExponent (K : CompactNakanoRange) : Exponent ℝ := by
  letI : Nonempty K.values := K.nonempty.to_subtype
  exact {
    lower := K.lower
    upper := K.upper
    one_le_lower := K.enclosingInterval.one_le_lower
    lower_le_upper := K.enclosingInterval.lower_le_upper
    toFun := fun x => (denseSeq K.values (compactSourceCellIndex x) : ℝ)
    measurable_toFun :=
      (measurable_of_countable (fun n => (denseSeq K.values n : ℝ))).comp measurable_compactSourceCellIndex
    lower_le := fun x => K.isLeast_lower.2 (denseSeq K.values (compactSourceCellIndex x)).2
    le_upper := fun x => K.isGreatest_upper.2 (denseSeq K.values (compactSourceCellIndex x)).2 }

theorem compactSourceExponent_mem (K : CompactNakanoRange) (x : ℝ) :
    compactSourceExponent K x ∈ K.values := by
  letI : Nonempty K.values := K.nonempty.to_subtype
  exact (denseSeq K.values (compactSourceCellIndex x)).2

theorem compactSourceExponent_hasEssentialRange (K : CompactNakanoRange) :
    (compactSourceExponent K).HasEssentialRange ρ K.values := by
  letI : Nonempty K.values := K.nonempty.to_subtype
  intro q hq ε hε
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq K.values) ⟨q, hq⟩ ε hε
  have hsub : unitDyadicCell n ⊆ compactSourceExponent K ⁻¹' Metric.ball q ε := by
    intro x hx
    change dist ((denseSeq K.values (compactSourceCellIndex x) : ℝ)) q < ε
    rw [compactSourceCellIndex_eq hx, dist_comm]
    exact hn
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [← MeasureAlgebra.mass_ofSet ρ _ (measurableSet_unitDyadicCell n), ← compactSourceCell,
    compactSourceCell_mass]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem compactSourceExponent_essentialRange (K : CompactNakanoRange) :
    essentialExponentRange (compactSourceExponent K) ρ = K.values :=
  subset_antisymm
    ((essentialExponentRange_subset_iff _ _ K.compact.isClosed).mpr
      (Eventually.of_forall (compactSourceExponent_mem K)))
    (compactSourceExponent_hasEssentialRange K)

/-- The exact essential range stated in terms of exponent events on the original algebra. -/
theorem compactSourceExponent_booleanEssentialRange (K : CompactNakanoRange) :
    {q | ∀ ε : ℝ, 0 < ε →
      MeasureAlgebra.ofSet ρ ((compactSourceExponent K) ⁻¹' Metric.ball q ε)
        ((compactSourceExponent K).measurable_toFun measurableSet_ball) ≠ ⊥} = K.values := by
  rw [← compactSourceExponent_essentialRange K]
  ext q
  change (∀ ε : ℝ, 0 < ε → _) ↔ (∀ ε : ℝ, 0 < ε → 0 < ρ ((compactSourceExponent K) ⁻¹' Metric.ball q ε))
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro _
  rw [pos_iff_ne_zero, ← MeasureAlgebra.mass_ofSet ρ _
    ((compactSourceExponent K).measurable_toFun measurableSet_ball)]
  exact not_congr ((coordinateModelMeasureData ρ).mass_eq_zero_iff _).symm

theorem compactSourceMeasure_atomless : IsAtomlessMeasure ρ :=
  (isAtomlessMeasure_of_outerRegular_noAtoms (volume : Measure ℝ)).restrict _ measurableSet_Ico

/-- The modular ball structure on the concrete dyadic Lebesgue source. -/
def compactSourceModel (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞)) :
    Structure (nakanoSignature L) :=
  standardNakanoStructure L (compactSourceExponent K) ρ hL

/-- The concrete dyadic Lebesgue model satisfies all the compact atomless axioms. -/
theorem compactSourceModel_models (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞)) :
    (atomlessCompactRangeTheory L K).Models (compactSourceModel L K hL).toPrestructure := by
  let p := compactSourceExponent K
  let D : StrictLocalization.{0, 0} ρ := strictLocalizationOfFiniteMeasure ρ
  have hp : L.Compatible p := hL
  have hI : K.enclosingInterval.Contains p := ⟨le_rfl, le_rfl⟩
  have hS := standard_models_reconstructionTheory L K.enclosingInterval p ρ hp hI
  have hC := (standard_models_compactContainment_iff p ρ L hp hI D
    (CompactContainmentPolynomials.choose K)).mpr (Eventually.of_forall (compactSourceExponent_mem K))
  have hW := standard_models_compactWindow L K p ρ hp D (compactSourceExponent_hasEssentialRange K)
  have hA := atomless_standard_models_fragmentationTheory L p ρ hp compactSourceMeasure_atomless
  rintro condition (((hc | hc) | hc) | hc)
  · exact hS condition hc
  · exact hC condition hc
  · exact hW condition hc
  · exact hA condition hc

/-- The concrete model yields satisfiability in every carrier universe. -/
theorem atomlessCompact_satisfiable (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞)) :
    Theory.SatisfiableIn.{0, 0, 0, v} (atomlessCompactRangeTheory L K) := by
  let M := (compactSourceModel L K hL).toPrestructure
  let e := Prestructure.universeLiftElementaryEmbedding.{0, 0, 0, 0, v} M
  exact ⟨Prestructure.universeLift.{0, 0, 0, 0, v} M,
    (e.models_iff _).mp (compactSourceModel_models L K hL)⟩

end
end NakanoLattices
