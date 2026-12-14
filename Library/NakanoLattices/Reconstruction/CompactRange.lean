import Axioms2.Reconstruction
import ConditionalKernelsNondividing.StrictLocalizationMeasureAlgebra
import NakanoLattices.Reconstruction.CompactContainment
import NakanoLattices.Reconstruction.ModelOrderProductRange
import NakanoLattices.Reconstruction.ModelOrderProductCompatibility
import Mathlib.Topology.Compactness.Lindelof

/-! Chapter 3's exact compact exponent range, from containment and the
window sentences indexed by windows meeting the compact set. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
  Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal

noncomputable section

/-- The existing window codes, restricted to rational windows meeting (K). -/
def CompactWindowAxiom (K : CompactNakanoRange) :=
  {a : WindowPinningAxiom K.enclosingInterval //
    match a with
    | .atWindow w _ _ _ => ∃ q ∈ K.values, (w.lower : ℝ) < q ∧ q < (w.upper : ℝ)}

instance (K : CompactNakanoRange) : Countable (CompactWindowAxiom K) :=
  inferInstanceAs (Countable (Subtype _))

/-- The range sentences use every nonempty finite dyadic test family and
exactly the rational windows that meet the compact set. -/
def compactWindowTheory (L : LanguageParameters) (K : CompactNakanoRange) :
    Theory (nakanoSignature L) :=
  Set.range fun a : CompactWindowAxiom K =>
    WindowPinningAxiom.condition L K.enclosingInterval a.1

theorem compactWindowTheory_countable (L : LanguageParameters) (K : CompactNakanoRange) :
    (compactWindowTheory L K).Countable :=
  Set.countable_range _

theorem models_compactWindowTheory_iff (L : LanguageParameters) (K : CompactNakanoRange)
    (M : Prestructure (nakanoSignature L)) :
    Theory.Models (compactWindowTheory L K) M ↔
      ∀ (w : PinningInterval K.enclosingInterval),
        (∃ q ∈ K.values, (w.lower : ℝ) < q ∧ q < (w.upper : ℝ)) →
        ∀ (N : BallRadius) (m : ℕ) (tests : WindowTestFamily N m),
          (pinningCondition L w tests).SatisfiedBy M := by
  constructor
  · intro h w hw N m tests
    exact h _ ⟨⟨.atWindow w N m tests, hw⟩, rfl⟩
  · rintro h _ ⟨⟨⟨w, N, m, tests⟩, hw⟩, rfl⟩
    exact h w hw N m tests

/-- The essential range is the set of points whose every neighborhood has
positive preimage measure. -/
def essentialExponentRange {Ω : Type*} [MeasurableSpace Ω] (p : Exponent Ω) (μ : Measure Ω) : Set ℝ :=
  {q | ∀ ε : ℝ, 0 < ε → 0 < μ (p ⁻¹' Metric.ball q ε)}

theorem essentialExponentRange_subset_iff {Ω : Type*} [MeasurableSpace Ω]
    (p : Exponent Ω) (μ : Measure Ω) {S : Set ℝ} (hS : IsClosed S) :
    essentialExponentRange p μ ⊆ S ↔ ∀ᵐ w ∂μ, p w ∈ S := by
  constructor
  · intro hsub
    let Z := {U : Set ℝ // IsOpen U ∧ μ (p ⁻¹' U) = 0}
    letI : Nonempty Z := ⟨⟨∅, isOpen_empty, by simp⟩⟩
    obtain ⟨f, hf⟩ := eq_open_union_nat (fun U : Z => U.1) (fun U => U.2.1)
    have hcover : Sᶜ ⊆ ⋃ U : Z, U.1 := by
      intro q hq
      have hn : q ∉ essentialExponentRange p μ := fun h => hq (hsub h)
      change ¬ ∀ ε : ℝ, 0 < ε → 0 < μ (p ⁻¹' Metric.ball q ε) at hn
      push Not at hn
      obtain ⟨ε, hε, hnull⟩ := hn
      exact mem_iUnion.mpr ⟨⟨_, Metric.isOpen_ball, nonpos_iff_eq_zero.mp hnull⟩,
        Metric.mem_ball_self hε⟩
    rw [ae_iff]
    apply measure_mono_null (preimage_mono hcover)
    rw [← hf, preimage_iUnion]
    exact measure_iUnion_null fun n => (f n).2.2
  · intro hae q hq
    by_contra hqS
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hS.isOpen_compl q hqS
    have hzero : μ (p ⁻¹' Sᶜ) = 0 := ae_iff.mp hae
    exact (hq ε hε).ne' (measure_mono_null (preimage_mono hb) hzero)

/-- Positive neighborhood measure is the nonzero Boolean value of the
same exponent event in the measure algebra of the reconstructed base. -/
theorem essentialExponentRange_eq_boolean {Ω : Type*} [MeasurableSpace Ω]
    (p : Exponent Ω) (μ : Measure Ω) (D : StrictLocalization μ) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    essentialExponentRange p μ =
      {q | ∀ ε : ℝ, 0 < ε →
        MeasureAlgebra.ofSet μ (p ⁻¹' Metric.ball q ε)
          (measurableSet_ball.preimage p.measurable_toFun) ≠ ⊥} := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  ext q
  change (∀ ε : ℝ, 0 < ε → 0 < μ (p ⁻¹' Metric.ball q ε)) ↔ _
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro _
  rw [pos_iff_ne_zero, ← MeasureAlgebra.mass_ofSet μ _
    (measurableSet_ball.preimage p.measurable_toFun)]
  exact not_congr (strictLocalization_mass_eq_zero_iff D _)

/-- Canonical models satisfy the compact window family when all points of
the compact set are essential. The exact witnesses can be taken on finite pieces. -/
theorem standard_models_compactWindow {Ω : Type*} [MeasurableSpace Ω]
    (L : LanguageParameters) (K : CompactNakanoRange) (p : Exponent Ω) (μ : Measure Ω)
    (hL : L.Compatible p) (D : StrictLocalization μ)
    (hessential : p.HasEssentialRange μ K.values) :
    Theory.Models (compactWindowTheory L K) (standardNakanoStructure L p μ hL).toPrestructure := by
  rw [models_compactWindowTheory_iff]
  rintro w ⟨q, hq, hlo, hhi⟩ N m tests
  exact strictlyLocalizable_standard_satisfies_window L p μ hL D hessential w tests hq hlo hhi

universe v

variable {L : LanguageParameters} {K : CompactNakanoRange}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

set_option quotPrecheck false in
local notation "R" => modelGlobalNakanoRepresentation hM

attribute [local instance] modelOrderProductBandAlgebra

/-- The compact window clauses make every neighborhood of a point of `K`
nonzero in the original product algebra of principal bands. -/
theorem modelOrderProductExponent_ne_bot_of_compactWindow
    (C : PrincipalBandCover (ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)))
    (hpin : Theory.Models (compactWindowTheory L K) M.toPrestructure)
    {t : ℝ} (ht : t ∈ K.values) {ε : ℝ} (hε : 0 < ε) :
    modelOrderProductExponentValue hM C (Metric.ball t ε) measurableSet_ball ≠ ⊥ :=
  modelOrderProductExponent_ne_bot_of_windowPinning hM C K.subset_enclosingInterval
    ((models_compactWindowTheory_iff L K M.toPrestructure).mp hpin) ht hε

/-- On the recovered exponent of a complete model of the five families,
the compact window clauses give positive preimage measure at every point of (K). -/
theorem modelGlobalNakano_hasEssentialRange_of_compactWindow
    (hpin : Theory.Models (compactWindowTheory L K) M.toPrestructure) :
    @Exponent.HasEssentialRange _ (R).measurable (R).exponent (R).measure K.values := by
  letI := (R).measurable
  letI := strictLocalizationCompleteBooleanAlgebra (R).localization
  intro t ht ε hε
  have hne := modelOrderProductExponent_ne_bot_of_compactWindow hM
    (modelOrderProductMaximalCover hM) hpin ht hε
  apply pos_iff_ne_zero.mpr
  intro hzero
  let A := Metric.ball t ε
  have hA : MeasurableSet A := measurableSet_ball
  have hevent : MeasureAlgebra.ofSet (R).measure ((R).exponent ⁻¹' A)
      ((R).exponent.measurable_toFun hA) = ⊥ := by
    apply (strictLocalization_mass_eq_zero_iff (R).localization _).mp
    rw [MeasureAlgebra.mass_ofSet]
    exact hzero
  apply hne
  rw [← modelGlobalNakanoOrderProductEventIso_exponent hM A hA, hevent,
    (modelGlobalNakanoOrderProductEventIso hM).map_bot]

/-- The compact-containment clauses on the original complete model are
equivalent to full measure of the compact set in the reconstructed exponent. -/
theorem modelGlobalNakano_compactContainment_iff_of_orderProduct
    (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) M.toPrestructure ↔
      ∀ᵐ w ∂(R).measure, (R).exponent w ∈ K.values := by
  letI := (R).measurable
  letI := strictLocalizationCompleteBooleanAlgebra (R).localization
  let e := modelGlobalNakanoOrderProductEventIso hM
  let hK := K.compact.isClosed.measurableSet
  refine (modelOrderProduct_models_compactContainment_iff hM (modelOrderProductMaximalCover hM) P).trans ?_
  rw [← modelGlobalNakanoOrderProductEventIso_exponent hM K.values hK]
  change e (MeasureAlgebra.ofSet (R).measure ((R).exponent ⁻¹' K.values)
    ((R).exponent.measurable_toFun hK)) = ⊤ ↔ _
  rw [← e.map_top, e.injective.eq_iff, ← strictLocalizationBoolean_ofSet_univ (R).localization,
    MeasureAlgebra.ofSet_eq_iff]
  change (∀ᵐ w ∂(R).measure, ((R).exponent w ∈ K.values) = (w ∈ Set.univ)) ↔ _
  exact Filter.eventually_congr (ae_of_all _ fun w =>
    ⟨fun h => h.mpr (mem_univ w), fun h => propext ⟨fun _ => mem_univ w, fun _ => h⟩⟩)

/-- The original containment comparison with the language bound used in the classification. -/
theorem modelGlobalNakano_compactContainment_iff
    (_hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞))
    (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) M.toPrestructure ↔
      ∀ᵐ w ∂(R).measure, (R).exponent w ∈ K.values :=
  modelGlobalNakano_compactContainment_iff_of_orderProduct hM P

/-- The two additional families are equivalent to essential range exactly
(K) on the exponent reconstructed from the five families. -/
theorem modelGlobalNakano_essentialRange_eq_compact_iff
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞))
    (P : CompactContainmentPolynomials K) :
    (Theory.Models (compactContainmentTheory L P) M.toPrestructure ∧
      Theory.Models (compactWindowTheory L K) M.toPrestructure) ↔
      @essentialExponentRange _ (R).measurable (R).exponent (R).measure = K.values := by
  letI := (R).measurable
  have hK := essentialExponentRange_subset_iff (R).exponent (R).measure K.compact.isClosed
  have hC := modelGlobalNakano_compactContainment_iff hM hbound P
  constructor
  · rintro ⟨hc, hw⟩
    exact Subset.antisymm (hK.mpr (hC.mp hc))
      (modelGlobalNakano_hasEssentialRange_of_compactWindow hM hw)
  · intro he
    have hL : L.Compatible (R).exponent := by
      change (2 : ℝ≥0∞) ^ (R).exponent.upper ≤ _
      rwa [(R).upper_eq]
    refine ⟨hC.mpr (hK.mp he.le), ?_⟩
    have hh : (R).exponent.HasEssentialRange (R).measure K.values := he.ge
    exact ((ElementaryEmbedding.ofIsomorphism (modelCanonicalNakanoIsomorphism hM hL)).models_iff _).mpr
      (standard_models_compactWindow L K (R).exponent (R).measure hL (R).localization hh)

/-- The chapter's countable theory for the class with exact compact range. -/
def exactCompactRangeTheory (L : LanguageParameters) (K : CompactNakanoRange) :
    Theory (nakanoSignature L) :=
  reconstructionTheory L K.enclosingInterval ∪
    compactContainmentTheory L (CompactContainmentPolynomials.choose K) ∪ compactWindowTheory L K

theorem exactCompactRangeTheory_countable (L : LanguageParameters) (K : CompactNakanoRange) :
    (exactCompactRangeTheory L K).Countable :=
  ((reconstructionTheory_countable L K.enclosingInterval).union
    (compactContainmentTheory_countable L _)).union (compactWindowTheory_countable L K)

/-- A strictly localizable Nakano presentation with essential range exactly `K`. -/
def HasExactCompactNakanoPresentation (L : LanguageParameters) (K : CompactNakanoRange)
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) : Prop :=
  ∃ (Ω : Type v) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (p : @Exponent Ω m),
    letI := m
    ∃ (_ : StrictLocalization.{v, v} μ) (hL : L.Compatible p),
      K.enclosingInterval.Contains p ∧ essentialExponentRange p μ = K.values ∧
        Nonempty (Isomorphism M.toPrestructure (standardNakanoStructure L p μ hL).toPrestructure)

/-- The exact-range row of the chapter's compact-set elementariness theorem. -/
theorem models_exactCompactRangeTheory_iff_hasPresentation
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (L.k₀ : ℝ≥0∞))
    (M : Structure.{0, 0, 0, v} (nakanoSignature L)) [∀ n, CompleteSpace (M.Carrier n)] :
    Theory.Models (exactCompactRangeTheory L K) M.toPrestructure ↔
      HasExactCompactNakanoPresentation L K M := by
  have hsplit : Theory.Models (exactCompactRangeTheory L K) M.toPrestructure ↔
      Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure ∧
      Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K)) M.toPrestructure ∧
      Theory.Models (compactWindowTheory L K) M.toPrestructure := by
    simp only [exactCompactRangeTheory, Theory.Models]
    aesop
  rw [hsplit]
  constructor
  · rintro ⟨hcore, hc, hw⟩
    let T := modelGlobalNakanoRepresentation hcore
    letI := T.measurable
    have hL : L.Compatible T.exponent := by
      change (2 : ℝ≥0∞) ^ T.exponent.upper ≤ _
      rwa [T.upper_eq]
    exact ⟨T.carrier, T.measurable, T.measure, T.exponent, T.localization, hL,
      ⟨T.lower_eq.ge, T.upper_eq.le⟩,
      (modelGlobalNakano_essentialRange_eq_compact_iff hcore hbound _).mp ⟨hc, hw⟩,
      ⟨modelCanonicalNakanoIsomorphism hcore hL⟩⟩
  · rintro ⟨Ω, m, μ, p, D, hL, hp, he, ⟨iso⟩⟩
    letI := m
    have hmem := (essentialExponentRange_subset_iff p μ K.compact.isClosed).mp he.le
    exact ⟨((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        (standard_models_reconstructionTheory L K.enclosingInterval p μ hL hp),
      ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        ((standard_models_compactContainment_iff p μ L hL hp D _).mpr hmem),
      ((ElementaryEmbedding.ofIsomorphism iso).models_iff _).mpr
        (standard_models_compactWindow L K p μ hL D he.ge)⟩

end
end NakanoLattices
