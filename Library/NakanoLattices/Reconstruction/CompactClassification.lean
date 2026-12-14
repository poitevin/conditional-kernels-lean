import NakanoLattices.Reconstruction.Atomlessness
import NakanoLattices.Reconstruction.CompactRange

/-! The containment and atomless rows of Chapter 3's compact-set
elementariness theorem, alongside the exact-range row in `CompactRange`. -/

namespace NakanoLattices

open Axioms2 ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
  Nakano.ContinuousLogic.NakanoTheory Set
open scoped ENNReal

noncomputable section

universe v

/-- The five reconstruction families and the compact-containment sentences. -/
def compactContainmentReconstructionTheory (L : LanguageParameters) (K : CompactNakanoRange) :
    Theory (nakanoSignature L) :=
  reconstructionTheory L K.enclosingInterval ∪
    compactContainmentTheory L (CompactContainmentPolynomials.choose K)

theorem compactContainmentReconstructionTheory_countable (L : LanguageParameters)
    (K : CompactNakanoRange) : (compactContainmentReconstructionTheory L K).Countable :=
  (reconstructionTheory_countable L K.enclosingInterval).union
    (compactContainmentTheory_countable L _)

/-- A strictly localizable Nakano presentation with essential range contained in `K`. -/
def HasCompactContainmentNakanoPresentation (L : LanguageParameters) (K : CompactNakanoRange)
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (p : @Exponent Ω m),
    letI := m
    ∃ (_ : StrictLocalization.{v, v} μ) (hL : L.Compatible p),
      K.enclosingInterval.Contains p ∧ essentialExponentRange p μ ⊆ K.values ∧
        Nonempty (Isomorphism M.toPrestructure (standardNakanoStructure L p μ hL).toPrestructure)

variable {L : LanguageParameters} {K : CompactNakanoRange}

/-- The containment row of the compact-set elementariness theorem. -/
theorem models_compactContainmentReconstructionTheory_iff_hasPresentation
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞))
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) [∀ n, CompleteSpace (M.Carrier n)] :
    Theory.Models (compactContainmentReconstructionTheory L K) M.toPrestructure ↔
      HasCompactContainmentNakanoPresentation L K M := by
  have hsplit : Theory.Models (compactContainmentReconstructionTheory L K) M.toPrestructure ↔
      Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure ∧
      Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
        M.toPrestructure := by
    simp only [compactContainmentReconstructionTheory, Theory.Models]
    aesop
  rw [hsplit]
  constructor
  · rintro ⟨hcore, hc⟩
    let R := modelGlobalNakanoRepresentation hcore
    letI := R.measurable
    have hL : L.Compatible R.exponent := by
      change (2 : ℝ≥0∞) ^ R.exponent.upper ≤ _
      rwa [R.upper_eq]
    have hmem := (modelGlobalNakano_compactContainment_iff hcore hbound _).mp hc
    exact ⟨R.carrier, R.measurable, R.measure, R.exponent, R.localization, hL,
      ⟨R.lower_eq.ge, R.upper_eq.le⟩,
      (essentialExponentRange_subset_iff R.exponent R.measure K.compact.isClosed).mpr hmem,
      ⟨modelCanonicalNakanoIsomorphism hcore hL⟩⟩
  · rintro ⟨Ω, m, μ, p, D, hL, hp, he, ⟨iso⟩⟩
    letI := m
    have hmem := (essentialExponentRange_subset_iff p μ K.compact.isClosed).mp he
    exact ⟨((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        (standard_models_reconstructionTheory L K.enclosingInterval p μ hL hp),
      ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        ((standard_models_compactContainment_iff p μ L hL hp D _).mpr hmem)⟩

/-- The exact compact-range theory with the splitting sentences adjoined. -/
def atomlessCompactRangeTheory (L : LanguageParameters) (K : CompactNakanoRange) :
    Theory (nakanoSignature L) :=
  exactCompactRangeTheory L K ∪ fragmentationTheory L standardFragmentationGuardSchedule

theorem atomlessCompactRangeTheory_countable (L : LanguageParameters) (K : CompactNakanoRange) :
    (atomlessCompactRangeTheory L K).Countable :=
  (exactCompactRangeTheory_countable L K).union (fragmentationTheory_countable L _)

/-- A strictly localizable Nakano presentation of exact essential range `K`
whose original Boolean measure algebra is atomless. -/
def HasAtomlessCompactNakanoPresentation (L : LanguageParameters) (K : CompactNakanoRange)
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (p : @Exponent Ω m),
    letI := m
    ∃ (D : StrictLocalization.{v, v} μ) (hL : L.Compatible p),
      K.enclosingInterval.Contains p ∧ essentialExponentRange p μ = K.values ∧
        AtomlessBooleanPresentation D ∧
        Nonempty (Isomorphism M.toPrestructure (standardNakanoStructure L p μ hL).toPrestructure)

/-- The atomless row of the compact-set elementariness theorem. -/
theorem models_atomlessCompactRangeTheory_iff_hasPresentation
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞))
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) [∀ n, CompleteSpace (M.Carrier n)] :
    Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure ↔
      HasAtomlessCompactNakanoPresentation L K M := by
  have hsplit : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure ↔
      Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure ∧
      Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
        M.toPrestructure ∧
      Theory.Models (compactWindowTheory L K) M.toPrestructure ∧
      Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule) M.toPrestructure := by
    simp only [atomlessCompactRangeTheory, exactCompactRangeTheory, Theory.Models]
    aesop
  rw [hsplit]
  constructor
  · rintro ⟨hcore, hc, hw, hs⟩
    let R := modelGlobalNakanoRepresentation hcore
    letI := R.measurable
    have hL : L.Compatible R.exponent := by
      change (2 : ℝ≥0∞) ^ R.exponent.upper ≤ _
      rwa [R.upper_eq]
    exact ⟨R.carrier, R.measurable, R.measure, R.exponent, R.localization, hL,
      ⟨R.lower_eq.ge, R.upper_eq.le⟩,
      (modelGlobalNakano_essentialRange_eq_compact_iff hcore hbound _).mp ⟨hc, hw⟩,
      (modelGlobalNakano_fragmentation_iff_atomlessBoolean hcore hbound).mp hs,
      ⟨modelCanonicalNakanoIsomorphism hcore hL⟩⟩
  · rintro ⟨Ω, m, μ, p, D, hL, hp, he, hatm, ⟨iso⟩⟩
    letI := m
    have hmem := (essentialExponentRange_subset_iff p μ K.compact.isClosed).mp he.le
    have hμ := (isAtomlessMeasure_iff_atomlessBooleanPresentation D).mpr hatm
    exact ⟨((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        (standard_models_reconstructionTheory L K.enclosingInterval p μ hL hp),
      ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        ((standard_models_compactContainment_iff p μ L hL hp D _).mpr hmem),
      ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        (standard_models_compactWindow L K p μ hL D he.ge),
      ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        (atomless_standard_models_fragmentationTheory L p μ hL hμ)⟩

end
end NakanoLattices
