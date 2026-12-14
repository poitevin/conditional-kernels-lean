import NakanoLattices.QuantifierElimination.CompactAtomlessSource
import NakanoLattices.MeasureAlgebras.ProductIntegral
import NakanoLattices.Signatures.BooleanNakanoFragmentation
import NakanoLattices.Signatures.BooleanNakanoGuards
import NakanoLattices.Signatures.BooleanNakanoRange
import ConditionalKernelsNondividing.AtomlessMeasureAlgebra

/-! The dyadic source with one adjoined atom, on the original Boolean product. -/

namespace NakanoLattices.CompactSourceWithAtom

open Axioms2 ConditionalKernelsNondividing ContinuousLogic MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

/-- The second coordinate is the one-point probability algebra, realized by
the point mass at zero. The first coordinate is the original dyadic algebra. -/
def fiberMeasure : Bool → Measure ℝ
  | false => compactSourceMeasure
  | true => Measure.dirac 0

instance fiberMeasure_finite (i : Bool) : IsFiniteMeasure (fiberMeasure i) := by
  cases i
  · exact compactSourceMeasure_finite
  · exact inferInstanceAs (IsFiniteMeasure (Measure.dirac (0 : ℝ)))

local instance adjoinedSourceCompleteBoolean (ρ : Measure ℝ) [SigmaFinite ρ] :
    CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance adjoinedSourceBoolean (ρ : Measure ℝ) [SigmaFinite ρ] :
    BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra

abbrev FiberEvents (i : Bool) := MeasureAlgebra (fiberMeasure i)
abbrev Events := ∀ i, FiberEvents i

abbrev joins := fun i => coordinateModelCountableSup (fiberMeasure i)
abbrev joinsLUB := fun i => coordinateModelCountableSup_isLUB (fiberMeasure i)
abbrev productJoin := booleanProductSup (C := FiberEvents) joins
abbrev productLUB := isLUB_booleanProductSup (C := FiberEvents) joinsLUB

def massData : BooleanSigmaMeasureData Events productJoin :=
  booleanProductMeasure (C := FiberEvents) (fun i => coordinateModelMeasureData (fiberMeasure i))

theorem mass_eq_sum (a : Events) :
    massData.mass a = (coordinateModelMeasureData (fiberMeasure false)).mass (a false) +
      (coordinateModelMeasureData (fiberMeasure true)).mass (a true) := by
  change (∑' i, (coordinateModelMeasureData (fiberMeasure i)).mass (a i)) = _
  rw [tsum_fintype, Fintype.sum_bool, add_comm]

private theorem fiber_top_mass (i : Bool) :
    (coordinateModelMeasureData (fiberMeasure i)).mass ⊤ = 1 := by
  change MeasureAlgebra.mass (fiberMeasure i) ⊤ = 1
  rw [← (canonicalCoordinate (fiberMeasure i)).map_univ, canonicalCoordinate_value, MeasureAlgebra.mass_ofSet]
  cases i
  · simp [fiberMeasure, compactSourceMeasure, Real.volume_Ico]
  · simp [fiberMeasure]

theorem total_mass : massData.mass ⊤ = 2 := by
  rw [mass_eq_sum]
  change (coordinateModelMeasureData (fiberMeasure false)).mass ⊤ +
    (coordinateModelMeasureData (fiberMeasure true)).mass ⊤ = 2
  rw [fiber_top_mass, fiber_top_mass, one_add_one_eq_two]

def atom : Events
  | false => ⊥
  | true => ⊤

theorem atom_mass : massData.mass atom = 1 := by
  rw [mass_eq_sum]
  change (coordinateModelMeasureData (fiberMeasure false)).mass ⊥ +
    (coordinateModelMeasureData (fiberMeasure true)).mass ⊤ = 1
  rw [fiber_top_mass, ((coordinateModelMeasureData (fiberMeasure false)).mass_eq_zero_iff ⊥).mpr rfl,
    zero_add]

private theorem atomFiber_eq_bot_or_top (a : FiberEvents true) : a = ⊥ ∨ a = ⊤ := by
  obtain ⟨s, hs, rfl⟩ := canonicalCoordinate_generates (fiberMeasure true) a
  by_cases h : (0 : ℝ) ∈ s
  · right
    rw [← (canonicalCoordinate (fiberMeasure true)).map_univ, canonicalCoordinate_value,
      canonicalCoordinate_value]
    apply (MeasureAlgebra.ofSet_eq_iff _ hs MeasurableSet.univ).mpr
    change s =ᵐ[Measure.dirac (0 : ℝ)] univ
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
    change ((0 : ℝ) ∈ s) = ((0 : ℝ) ∈ univ)
    simp [h]
  · left
    rw [← (canonicalCoordinate (fiberMeasure true)).map_empty, canonicalCoordinate_value,
      canonicalCoordinate_value]
    apply (MeasureAlgebra.ofSet_eq_iff _ hs MeasurableSet.empty).mpr
    change s =ᵐ[Measure.dirac (0 : ℝ)] (∅ : Set ℝ)
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
    change ((0 : ℝ) ∈ s) = ((0 : ℝ) ∈ (∅ : Set ℝ))
    simp [h]

theorem atom_isAtom : IsAtom atom := by
  have hne : atom ≠ ⊥ := fun h => by
    have hz := (massData.mass_eq_zero_iff atom).mpr h
    rw [atom_mass] at hz
    exact one_ne_zero hz
  refine ⟨hne, fun a ha => ?_⟩
  have hfalse : a false = ⊥ := le_bot_iff.mp (ha.le false)
  rcases atomFiber_eq_bot_or_top (a true) with htrue | htrue
  · funext i
    cases i
    · exact hfalse
    · exact htrue
  · exact (ha.ne (funext fun i => by
      cases i
      · exact hfalse
      · exact htrue)).elim

def fiberExponent (K : CompactNakanoRange) : Bool → ℝ → ℝ
  | false => compactSourceExponent K
  | true => fun _ => K.lower

theorem measurable_fiberExponent (K : CompactNakanoRange) (i : Bool) :
    Measurable (fiberExponent K i) := by
  cases i
  · exact (compactSourceExponent K).measurable_toFun
  · exact measurable_const

theorem fiberExponent_mem (K : CompactNakanoRange) (i : Bool) (x : ℝ) :
    fiberExponent K i x ∈ K.values := by
  cases i
  · exact compactSourceExponent_mem K x
  · exact K.isLeast_lower.1

private theorem coordinate_borelValue (ρ : Measure ℝ) [SigmaFinite ρ]
    (f : ℝ → ℝ) (hf : Measurable f) {U : Set ℝ} (hU : MeasurableSet U) :
    (booleanScalarEvaluation (coordinateModelCountableSup ρ) (coordinateModelCountableSup_isLUB ρ)
      (coordinateModelScalar ρ f hf).toRational).value U hU =
        MeasureAlgebra.ofSet ρ (f ⁻¹' U) (hf hU) := by
  change _ = ((canonicalCoordinate ρ).comap f hf).value U hU
  apply SigmaBooleanEvaluation.value_eq_of_ratUpperCuts _ _ _ hU
  intro q
  rw [booleanScalarEvaluation_cut]
  rfl

def exponentScalar (K : CompactNakanoRange) : IntrinsicRationalScalar Events ⊥ ⊤ :=
  booleanProductScalar (C := FiberEvents) fun i =>
    (coordinateModelScalar (fiberMeasure i) (fiberExponent K i) (measurable_fiberExponent K i)).toRational

abbrev exponentEvaluation (K : CompactNakanoRange) :=
  booleanScalarEvaluation productJoin productLUB (exponentScalar K)

theorem exponentEvent_coordinate (K : CompactNakanoRange) (i : Bool)
    {U : Set ℝ} (hU : MeasurableSet U) :
    (exponentEvaluation K).value U hU i =
      MeasureAlgebra.ofSet (fiberMeasure i) (fiberExponent K i ⁻¹' U)
        (measurable_fiberExponent K i hU) := by
  rw [exponentEvaluation, booleanProductScalar_value joinsLUB, exponentScalar,
    booleanProductScalarCoordinate_product, coordinate_borelValue]

open scoped Classical in
theorem exponentEvent_atom (K : CompactNakanoRange) {U : Set ℝ} (hU : MeasurableSet U) :
    (exponentEvaluation K).value U hU true =
      if K.lower ∈ U then (⊤ : FiberEvents true) else ⊥ := by
  classical
  rw [exponentEvent_coordinate]
  by_cases h : K.lower ∈ U
  · have he : fiberExponent K true ⁻¹' U = univ := eq_univ_of_forall (fun _ => h)
    simp only [h, if_true, he]
    exact (canonicalCoordinate (fiberMeasure true)).map_univ
  · have he : fiberExponent K true ⁻¹' U = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ => h)
    simp only [h, if_false, he]
    exact (canonicalCoordinate (fiberMeasure true)).map_empty

theorem exponentEvent_full (K : CompactNakanoRange) :
    (exponentEvaluation K).value K.values K.compact.isClosed.measurableSet = ⊤ := by
  funext i
  rw [exponentEvent_coordinate]
  have he : fiberExponent K i ⁻¹' K.values = univ :=
    eq_univ_of_forall (fiberExponent_mem K i)
  simp only [he]
  exact (canonicalCoordinate (fiberMeasure i)).map_univ

/-- Every neighborhood of a point of K still has a nonzero event in the first
coordinate. Outside K a neighborhood misses the exponent in both coordinates. -/
theorem essentialRange (K : CompactNakanoRange) :
    {q | ∀ ε : ℝ, 0 < ε → (exponentEvaluation K).value (Metric.ball q ε) measurableSet_ball ≠ ⊥} =
      K.values := by
  ext q
  constructor
  · intro hq
    by_contra hn
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp K.compact.isClosed.isOpen_compl q hn
    apply hq ε hε
    funext i
    rw [exponentEvent_coordinate]
    have he : fiberExponent K i ⁻¹' Metric.ball q ε = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => hsub hx (fiberExponent_mem K i x)
    simp only [he]
    exact (canonicalCoordinate (fiberMeasure i)).map_empty
  · intro hq ε hε hzero
    have hOld : q ∈ {q | ∀ ε : ℝ, 0 < ε →
      MeasureAlgebra.ofSet compactSourceMeasure (compactSourceExponent K ⁻¹' Metric.ball q ε)
        ((compactSourceExponent K).measurable_toFun measurableSet_ball) ≠ ⊥} :=
      (compactSourceExponent_booleanEssentialRange K).symm ▸ hq
    apply hOld ε hε
    have hz := congrFun hzero false
    rw [exponentEvent_coordinate] at hz
    exact hz

def exponent (K : CompactNakanoRange) : BooleanNakanoExponent productJoin productLUB where
  scalar := exponentScalar K
  lower := K.lower
  upper := K.upper
  one_le_lower := K.enclosingInterval.one_le_lower
  lower_le_upper := K.enclosingInterval.lower_le_upper
  full := top_unique ((exponentEvent_full K) ▸
    coordinateValue_mono productJoin productLUB (exponentEvaluation K)
      K.compact.isClosed.measurableSet measurableSet_Icc K.subset_enclosingInterval)

/-- The original closed-ball structure of the Boolean product with the adjoined atom. -/
def model (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) : Structure (nakanoSignature L) :=
  BooleanNakanoSpace.originalBallStructure (m := massData) (p := exponent K) L hL

/-- Boolean-full containment and nonzero exponent windows give the exact-range
sentences on the original balls of a finite Boolean measure algebra. -/
theorem models_exact_of_exponentEvents {C : Type*} [BooleanAlgebra C] {join : (ℕ → C) → C}
    {hjoin : ∀ a, IsLUB (range a) (join a)} {m : BooleanSigmaMeasureData C join}
    {p : BooleanNakanoExponent join hjoin} (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
    (hI : (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ : WeightedDefect.ExponentInterval) =
      K.enclosingInterval)
    (hfull : (booleanScalarEvaluation join hjoin p.scalar).value K.values
      K.compact.isClosed.measurableSet = ⊤)
    (hessential : K.values ⊆ sigmaBooleanEssentialRange (booleanScalarEvaluation join hjoin p.scalar) K.values)
    (hfin : m.mass ⊤ < ∞) :
    Theory.Models (exactCompactRangeTheory L K)
      (BooleanNakanoSpace.originalBallStructure (m := m) (p := p) L hL).toPrestructure := by
  have hcore := BooleanNakanoSpace.originalBallStructure_models_orliczCore (m := m) (p := p) L hL
  have hlog := BooleanNakanoSpace.originalBallStructure_models_logConvexityTheory (m := m) (p := p) L hL
  have hpart := BooleanNakanoSpace.originalBallStructure_models_partitionTheory (m := m) (p := p) L hL
  rw [hI] at hcore
  rw [show BooleanNakanoSpace.cutExponentInterval p = K.enclosingInterval from hI] at hpart
  have hsemi (e : C) (he : e ≠ ⊥) : ∃ b : C, b ≤ e ∧ b ≠ ⊥ ∧ m.mass b < ∞ :=
    ⟨e, le_rfl, he, (booleanMeasureMass_mono join hjoin m le_top).trans_lt hfin⟩
  have hcontain := BooleanNakanoSpace.originalBallStructure_models_compactContainmentTheory
    (m := m) (p := p) L hL hfull (CompactContainmentPolynomials.choose K)
  have hwindow := BooleanNakanoSpace.originalBallStructure_models_compactWindowTheory
    (m := m) (p := p) L hL K hsemi hessential
  rintro φ ((hφ | hφ) | hφ)
  · exact (models_reconstructionTheory_iff.mpr ⟨hcore, hlog, hpart⟩) φ hφ
  · exact hcontain φ hφ
  · exact hwindow φ hφ

theorem model_models_exactCompactRangeTheory (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) :
    Theory.Models (exactCompactRangeTheory L K) (model L K hL).toPrestructure := by
  have hessential : K.values ⊆ sigmaBooleanEssentialRange (exponentEvaluation K) K.values := by
    intro q hq
    refine ⟨hq, ?_⟩
    change q ∈ {t | ∀ ε : ℝ, 0 < ε → (exponentEvaluation K).value (Metric.ball t ε) measurableSet_ball ≠ ⊥}
    rwa [essentialRange]
  exact models_exact_of_exponentEvents (m := massData) (p := exponent K) L K hL rfl
    (exponentEvent_full K) hessential (total_mass ▸ ENNReal.ofNat_lt_top)

theorem model_not_models_fragmentationTheory (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) :
    ¬ Theory.Models (fragmentationTheory L standardFragmentationGuardSchedule)
      (model L K hL).toPrestructure :=
  BooleanNakanoSpace.originalBallStructure_not_models_fragmentationTheory_of_unit_atom
    (m := massData) (p := exponent K) L hL atom_isAtom atom_mass

private abbrev dyadicEval (K : CompactNakanoRange) :=
  booleanScalarEvaluation (coordinateModelCountableSup compactSourceMeasure)
    (coordinateModelCountableSup_isLUB compactSourceMeasure)
    (coordinateModelScalar compactSourceMeasure (compactSourceExponent K)
      (compactSourceExponent K).measurable_toFun).toRational

private theorem dyadicEval_full (K : CompactNakanoRange) :
    (dyadicEval K).value K.values K.compact.isClosed.measurableSet = ⊤ := by
  rw [dyadicEval, coordinate_borelValue]
  have hpre : compactSourceExponent K ⁻¹' K.values = univ := eq_univ_of_forall (compactSourceExponent_mem K)
  simp only [hpre]
  exact (canonicalCoordinate compactSourceMeasure).map_univ

private def dyadicExponent (K : CompactNakanoRange) :
    BooleanNakanoExponent (coordinateModelCountableSup compactSourceMeasure)
      (coordinateModelCountableSup_isLUB compactSourceMeasure) where
  scalar := (coordinateModelScalar compactSourceMeasure (compactSourceExponent K)
    (compactSourceExponent K).measurable_toFun).toRational
  lower := K.lower
  upper := K.upper
  one_le_lower := K.enclosingInterval.one_le_lower
  lower_le_upper := K.enclosingInterval.lower_le_upper
  full := by
    change (dyadicEval K).value (Icc K.lower K.upper) measurableSet_Icc = ⊤
    apply top_unique
    rw [← dyadicEval_full K]
    exact coordinateValue_mono (coordinateModelCountableSup compactSourceMeasure)
      (coordinateModelCountableSup_isLUB compactSourceMeasure) (dyadicEval K)
      K.compact.isClosed.measurableSet measurableSet_Icc K.subset_enclosingInterval

/-- The original dyadic Boolean model before the atom is adjoined. -/
def dyadicModel (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) : Structure (nakanoSignature L) :=
  BooleanNakanoSpace.originalBallStructure (m := coordinateModelMeasureData compactSourceMeasure)
    (p := dyadicExponent K) L hL

theorem dyadicModel_models (L : LanguageParameters) (K : CompactNakanoRange)
    (hL : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀) :
    Theory.Models (atomlessCompactRangeTheory L K) (dyadicModel L K hL).toPrestructure := by
  have hessential : K.values ⊆ sigmaBooleanEssentialRange (dyadicEval K) K.values := by
    intro q hq
    refine ⟨hq, fun ε hε => ?_⟩
    rw [dyadicEval, coordinate_borelValue]
    have hq' := (compactSourceExponent_booleanEssentialRange K).symm ▸ hq
    exact hq' ε hε
  have hfin : (coordinateModelMeasureData compactSourceMeasure).mass ⊤ < ∞ :=
    fiber_top_mass false ▸ ENNReal.one_lt_top
  have hexact := models_exact_of_exponentEvents (m := coordinateModelMeasureData compactSourceMeasure)
    (p := dyadicExponent K) L K hL rfl (dyadicEval_full K) hessential hfin
  have hbot : (⊥ : MeasureAlgebra compactSourceMeasure) =
      @Bot.bot _ (MeasureAlgebra.instBooleanAlgebra compactSourceMeasure).toBot :=
    (canonicalCoordinate compactSourceMeasure).map_empty.symm.trans
      (MeasureAlgebra.ofSet_empty compactSourceMeasure)
  have hfrag := BooleanNakanoSpace.originalBallStructure_models_fragmentationTheory
    (m := coordinateModelMeasureData compactSourceMeasure) (p := dyadicExponent K) L hL
    (fun e he => by
      rw [hbot] at he ⊢
      exact measureAlgebra_exists_between compactSourceMeasure_atomless e he)
  rintro φ (hφ | hφ)
  · exact hexact φ hφ
  · exact hfrag φ hφ

end
end NakanoLattices.CompactSourceWithAtom
