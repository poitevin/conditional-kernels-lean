import ConditionalKernelsNondividing.DiffuseIntervalLebesgue
import NakanoLattices.Conditioning.ConditionalScale
import NakanoLattices.MeasureAlgebras.BooleanNakanoCompleteness
import NakanoLattices.ParameterBands.FirstCoordinateProduct
import NakanoLattices.ParameterBands.MeasurePreservingCutEmbedding
import NakanoLattices.ParameterBands.PositiveGeneratorExponent
import NakanoLattices.ParameterBands.TwoEventScalar
import NakanoLattices.ParameterBands.SupportExponentLawTransport
import ConditionalKernelsNondividing.ClosureCardinalBounds
import NakanoLattices.QuantifierElimination.CompactCompleteness
import NakanoLattices.QuantifierElimination.CompactSourceWithAtom
import NakanoLattices.Reconstruction

/-! The normalized Lebesgue first-coordinate example of §7.6. -/

namespace NakanoLattices.NormalizedLebesgueProduct

open Axioms2 BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

section CoordinateModel

variable {Z : Type} [MeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]
  (I : WeightedDefect.ExponentInterval) (z : Z → Icc I.lower I.upper) (hz : Measurable z)

local instance coordinateComplete : CompleteBooleanAlgebra (MeasureAlgebra ρ) :=
  coordinateModelBooleanAlgebra ρ
local instance coordinateBoolean : BooleanAlgebra (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra

local notation "β" => canonicalCoordinate ρ
local notation "jr" => coordinateModelCountableSup ρ
local notation "hr" => coordinateModelCountableSup_isLUB ρ
local notation "v" => fun x => (z x : ℝ)
local notation "hv" => measurable_subtype_coe.comp hz

/-- The exponent is the given interval coordinate, read on its original measure algebra. -/
def exponent : BooleanNakanoExponent jr hr where
  scalar := (coordinateModelScalar ρ v hv).toRational
  lower := I.lower
  upper := I.upper
  one_le_lower := I.one_le_lower
  lower_le_upper := I.lower_le_upper
  full := by
    rw [booleanScalarEvaluation_coordinate β v hv]
    change (β).value (v ⁻¹' Icc I.lower I.upper) (hv measurableSet_Icc) = ⊤
    have hpre : v ⁻¹' Icc I.lower I.upper = univ := eq_univ_of_forall fun x => (z x).property
    simpa only [hpre] using (β).map_univ

local notation "P₀" => exponent ρ I z hz

set_option maxHeartbeats 1200000 in
/-- An atomless coordinate model with full interval range satisfies the compact-range theory. -/
theorem coordinateStructure_models (L : LanguageParameters)
    (hL : (2 : ℝ≥0∞) ^ I.upper ≤ L.k₀)
    (ha : IsAtomlessMeasure ρ)
    (hessential : ∀ t ∈ Icc I.lower I.upper, ∀ ε > 0, ρ (v ⁻¹' Metric.ball t ε) ≠ 0) :
    (atomlessCompactRangeTheory L (intervalRange I)).Models
      (originalBallStructure (m := coordinateModelMeasureData ρ) (p := P₀) L hL).toPrestructure := by
  have hrange : (intervalRange I).values ⊆
      sigmaBooleanEssentialRange (booleanScalarEvaluation jr hr (P₀).scalar) (intervalRange I).values := by
    intro t ht
    refine ⟨ht, fun ε hε => ?_⟩
    change (booleanScalarEvaluation jr hr
      (coordinateModelScalar ρ v hv).toRational).value (Metric.ball t ε) measurableSet_ball ≠ ⊥
    rw [booleanScalarEvaluation_coordinate β v hv]
    intro hbot
    have hzero := ((coordinateModelMeasureData ρ).mass_eq_zero_iff _).mpr hbot
    change MeasureAlgebra.mass ρ
      (MeasureAlgebra.ofSet ρ (v ⁻¹' Metric.ball t ε) (hv measurableSet_ball)) = 0 at hzero
    rw [MeasureAlgebra.mass_ofSet] at hzero
    exact hessential t ht ε hε hzero
  have hI : I = (intervalRange I).enclosingInterval := by
    cases I
    simp only [CompactNakanoRange.enclosingInterval, intervalRange_lower, intervalRange_upper]
  have hexact := CompactSourceWithAtom.models_exact_of_exponentEvents
    (m := coordinateModelMeasureData ρ) (p := P₀) L (intervalRange I) hL hI (P₀).full hrange
      (MeasureAlgebra.mass_ne_top ρ _).lt_top
  have hbot : (⊥ : MeasureAlgebra ρ) =
      @Bot.bot _ (MeasureAlgebra.instBooleanAlgebra ρ).toBot :=
    (β).map_empty.symm.trans (MeasureAlgebra.ofSet_empty ρ)
  have hfrag := originalBallStructure_models_fragmentationTheory
    (m := coordinateModelMeasureData ρ) (p := P₀) L hL (by
      intro e he
      rw [hbot] at he ⊢
      exact measureAlgebra_exists_between ha e he)
  rintro φ (hφ | hφ)
  · exact hexact φ hφ
  · exact hfrag φ hφ

end CoordinateModel

variable (I : WeightedDefect.ExponentInterval) (hne : I.lower < I.upper)

local notation "K" => Icc I.lower I.upper
local notation "η" => diffuseIntervalMeasure I hne
local notation "ρ" => (η).prod (volume : Measure unitInterval)
local notation "baseMass" => coordinateModelMeasureData η
local notation "productMass" => coordinateModelMeasureData ρ

local instance intervalEventsComplete : CompleteBooleanAlgebra (MeasureAlgebra η) :=
  coordinateModelBooleanAlgebra η
local instance intervalEventsCompleteLattice : CompleteLattice (MeasureAlgebra η) :=
  (coordinateModelBooleanAlgebra η).toCompleteLattice
local instance intervalEventsBoolean : BooleanAlgebra (MeasureAlgebra η) :=
  (coordinateModelBooleanAlgebra η).toBooleanAlgebra
local instance intervalEventsInf : SemilatticeInf (MeasureAlgebra η) :=
  (coordinateModelBooleanAlgebra η).toBooleanAlgebra.toLattice.toSemilatticeInf
local instance intervalEventsMin : Min (MeasureAlgebra η) :=
  (coordinateModelBooleanAlgebra η).toBooleanAlgebra.toLattice.toSemilatticeInf.toMin
local instance productEventsComplete : CompleteBooleanAlgebra (MeasureAlgebra ρ) :=
  coordinateModelBooleanAlgebra ρ
local instance productEventsBoolean : BooleanAlgebra (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra

local notation "P₀" => exponent η I id measurable_id
local notation "P₁" => exponent ρ I Prod.fst measurable_fst
local notation "hμ" => (measurePreserving_fst (μ := η) (ν := volume)).map_eq
local notation "j" => firstCoordinateEventHom ρ η hμ
local notation "hj" => firstCoordinateEventHom_leftOrdContinuous ρ η hμ
local notation "X" => BooleanNakanoSpace baseMass P₀
local notation "Y" => BooleanNakanoSpace productMass P₁

/-- The actual first-coordinate cylinder has the exact marginal mass. -/
theorem cylinder_mass (B : Set K) (hB : MeasurableSet B) :
    (productMass).mass ((j) (MeasureAlgebra.ofSet η B hB)) =
      (η) B * (volume : Measure unitInterval) univ := by
  rw [firstCoordinateEventHom_mass, measure_univ, mul_one]
  exact MeasureAlgebra.mass_ofSet _ _ _

private theorem exponent_pullback :
    intrinsicScalarMap (j) (hj) (P₀).scalar = (P₁).scalar :=
  firstCoordinateEventHom_scalar ρ η hμ (Subtype.val : K → ℝ) measurable_subtype_coe

/-- Pullback of the original rational cuts gives a lattice-linear isometry. -/
def firstIsometry : LatticeLinearIsometry X Y :=
  latticeIsometryOfMeasurePreserving (j) (hj) (firstCoordinateEventHom_mass ρ η hμ)
    (exponent_pullback I hne)

theorem firstIsometry_modular (x : X) : cutModular (firstIsometry I hne x) = cutModular x :=
  latticeIsometryOfMeasurePreserving_modular _ _ _ _ x

/-- The first-coordinate inclusion sends the scalar of a Borel function to
the scalar of the same function of the first product coordinate. -/
theorem firstIsometry_scalar (x : X) (g : K → ℝ) (hg : Measurable g)
    (hx : x.scalar = (coordinateModelScalar η g hg).toRational) :
    (firstIsometry I hne x).scalar =
      (coordinateModelScalar ρ (g ∘ Prod.fst) (hg.comp measurable_fst)).toRational := by
  rw [firstIsometry, latticeIsometryOfMeasurePreserving_scalar, hx, firstCoordinateEventHom_scalar]

local notation "joins" => coordinateModelCountableSup η
local notation "hjoins" => coordinateModelCountableSup_isLUB η
local notation "β₀" => canonicalCoordinate η
local instance sourceRelative (a : MeasureAlgebra η) : CompleteBooleanAlgebra (Iic a) :=
  principalIdealCompleteBooleanAlgebra a
local instance sourceRelativeLattice (a : MeasureAlgebra η) : CompleteLattice (Iic a) :=
  (principalIdealCompleteBooleanAlgebra a).toCompleteLattice

/-- The constant one in the original first-coordinate lattice. -/
def unitVector : X :=
  ⟨booleanScalarIndicator joins hjoins ⊤, by
    rw [booleanNakanoModular_indicator]
    exact (MeasureAlgebra.mass_ne_top η _).lt_top⟩

local notation "u" => unitVector I hne

theorem unitVector_nonneg : (0 : X) ≤ u := by
  apply scalar_le_iff.mp
  intro r
  rw [scalar_zero, booleanScalarConst_cut]
  change (if (r : ℝ) < 0 then ⊤ else ⊥) ≤ (booleanScalarIndicator joins hjoins ⊤).cut r
  rw [booleanScalarIndicator_cut]
  by_cases hr : r < 0
  · simp [hr, Rat.cast_lt_zero.mpr hr]
  · simp [hr]

theorem unitVector_support : booleanScalarSupport joins hjoins (u).scalar = ⊤ :=
  booleanScalarSupport_indicator joins hjoins ⊤

private theorem unitVector_coordinate :
    (coordinateModelScalar η (fun _ => (1 : ℝ)) measurable_const).toRational = (u).scalar := by
  have h := coordinateScalar_indicator_one (β₀) univ MeasurableSet.univ
  simpa only [indicator_univ, (β₀).map_univ] using h

/-- The weight of the unit induces exactly the normalized interval law. -/
theorem unitVector_exponentLaw :
    booleanExponentDistribution joins hjoins (baseMass) (u).scalar (P₀).scalar K = η := by
  ext B hB
  change booleanExponentDistribution joins hjoins (baseMass)
    (booleanScalarIndicator joins hjoins ⊤) (P₀).scalar K B = _
  rw [booleanExponentDistribution_indicator_apply _ _ _ _ _ measurableSet_Icc hB, top_inf_eq]
  change (baseMass).mass ((booleanScalarEvaluation joins hjoins
    (coordinateModelScalar η (Subtype.val : K → ℝ) measurable_subtype_coe).toRational).value
    (Subtype.val '' B) _) = _
  rw [booleanScalarEvaluation_coordinate (β₀) (Subtype.val : K → ℝ) measurable_subtype_coe]
  have hImage := (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet K)).measurableSet_image.mpr hB
  change MeasureAlgebra.mass η (MeasureAlgebra.ofSet η (Subtype.val ⁻¹' (Subtype.val '' B))
    (measurable_subtype_coe hImage)) = η B
  rw [MeasureAlgebra.mass_ofSet, Set.preimage_image_eq _ Subtype.val_injective]

local notation "exponentCoordinate" =>
  positiveGeneratorExponentCoordinate u measurableSet_Icc (P₀).full

/-- Dividing by the unit leaves every original scalar as a Borel function of
the exponent on the unit's support. -/
theorem unitVector_ratio_exponentCuts (x : X) :
    ∃ g : K → ℝ, ∃ hg : Measurable g, ∀ r : ℚ,
      (supportRatio u x).cut r =
        (exponentCoordinate).value (g ⁻¹' Ioi (r : ℝ)) (hg measurableSet_Ioi) := by
  obtain ⟨g, hg, hx⟩ := exists_coordinateModelScalar_toRational_eq η x.scalar
  refine ⟨g, hg, fun r => ?_⟩
  rw [supportRatio_coordinate u (β₀) (fun _ => 1) g measurable_const hg x
    (unitVector_coordinate I hne) hx]
  apply Subtype.ext
  rw [IntrinsicRealScalar.toRational_cut]
  let U : Set K := g ⁻¹' Ioi (r : ℝ)
  let e := booleanScalarSupport joins hjoins (u).scalar
  have hU : MeasurableSet U := hg measurableSet_Ioi
  have hB := (MeasurableEmbedding.subtype_coe (measurableSet_Icc : MeasurableSet K)).measurableSet_image.mpr hU
  have hleft :
      (((coordinateScalar (supportEvaluation u (β₀)) (fun _ => isLUB_iSup)
        (fun z => g z / 1) (hg.div measurable_const)).cut (r : ℝ)) : MeasureAlgebra η) =
      e ⊓ (β₀).value U hU := by
    change e ⊓ (β₀).value ((fun z => g z / 1) ⁻¹' Ioi (r : ℝ))
      ((hg.div measurable_const) measurableSet_Ioi) = _
    simp only [div_one, U]
  rw [hleft]
  change _ = ((booleanScalarEvaluation (fun f : ℕ → Iic e => ⨆ n, f n) (fun _ => isLUB_iSup)
    (booleanScalarRestrict e (P₀).scalar)).value (Subtype.val '' U) hB : MeasureAlgebra η)
  rw [booleanScalarEvaluation_restrict_value joins hjoins e (P₀).scalar _ _ hB]
  change _ = e ⊓ (booleanScalarEvaluation joins hjoins
    (coordinateModelScalar η (Subtype.val : K → ℝ) measurable_subtype_coe).toRational).value
      (Subtype.val '' U) hB
  rw [booleanScalarEvaluation_coordinate (β₀) (Subtype.val : K → ℝ) measurable_subtype_coe]
  change _ = e ⊓ (β₀).value (Subtype.val ⁻¹' (Subtype.val '' U)) (measurable_subtype_coe hB)
  simp only [Set.preimage_image_eq _ Subtype.val_injective]

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ I.upper ≤ L.k₀)

local notation "S" => originalBallStructure (m := baseMass) (p := P₀) L hL
local notation "T" => originalBallStructure (m := productMass) (p := P₁) L hL

theorem source_models : (atomlessCompactRangeTheory L (intervalRange I)).Models (S).toPrestructure :=
  coordinateStructure_models η I id measurable_id L hL (diffuseIntervalMeasure_atomless I hne)
    (fun t ht ε hε => (intervalCoordinateExponent_hasEssentialRange_diffuse I hne t ht ε hε).ne')

theorem product_models : (atomlessCompactRangeTheory L (intervalRange I)).Models (T).toPrestructure := by
  apply coordinateStructure_models ρ I Prod.fst measurable_fst L hL
    (isAtomlessMeasure_of_measurePreserving measurePreserving_fst (diffuseIntervalMeasure_atomless I hne))
  intro t ht ε hε
  change (ρ) (Prod.fst ⁻¹' (Subtype.val ⁻¹' Metric.ball t ε : Set K)) ≠ 0
  rw [measurePreserving_fst.measure_preimage
    (measurable_subtype_coe measurableSet_ball).nullMeasurableSet]
  exact (intervalCoordinateExponent_hasEssentialRange_diffuse I hne t ht ε hε).ne'

/-- Compact-range model completeness makes the original first-coordinate
map elementary. -/
def firstElementaryEmbedding : ElementaryEmbedding (S).toPrestructure (T).toPrestructure :=
  let f := modularBallEmbedding (cutModular (m := baseMass) (p := P₀)) (cutModular (m := productMass) (p := P₁))
    (cutModular_toReal_le_modularBound (m := baseMass) (p := P₀) L hL)
    (cutModular_toReal_le_modularBound (m := productMass) (p := P₁) L hL)
    (abs_cutModular_toReal_sub_le_on_ball (m := baseMass) (p := P₀) L hL)
    (abs_cutModular_toReal_sub_le_on_ball (m := productMass) (p := P₁) L hL)
    (firstIsometry I hne) (firstIsometry_modular I hne)
  ⟨f, atomlessCompact_embedding_isElementary (source_models I hne L hL) (product_models I hne L hL) f⟩

section Monster

variable {C : Type} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (ht : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "W" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) (p := p) L ht
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) (p := p) L ht
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) (p := p) L ht
local notation "Θ₀" => cutModular (m := baseMass) (p := P₀)
local notation "hb₀" => cutModular_toReal_le_modularBound (m := baseMass) (p := P₀) L hL
local notation "hd₀" => abs_cutModular_toReal_sub_le_on_ball (m := baseMass) (p := P₀) L hL

variable (eM : ElementaryEmbedding
  (originalBallStructure (m := coordinateModelMeasureData (diffuseIntervalMeasure I hne))
    (p := exponent (diffuseIntervalMeasure I hne) I id measurable_id) L hL).toPrestructure
  (originalBallStructure (m := μ) (p := p) L ht).toPrestructure)

local notation "J" => latticeIsometryOfModularBallEmbedding (Θ₀) (Θ) (hb₀) (hb) (hd₀) (hd) eM.toEmbedding
local notation "a" => (J) u

include eM in
set_option maxHeartbeats 1700000 in
/-- In a monster containing the original normalized interval structure, its
elementary image in each ball is exactly definable closure of the unit. -/
theorem source_image_eq_definableClosure
    (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
      p.scalar).value K measurableSet_Icc = ⊤)
    (A : ∀ r, Set (ClosedBall W r)) (hAreal : realBallParameters A = {a})
    {κ : Cardinal.{0}} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous (M) κ) (hκ : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames (M) A r) < κ) (r : BallRadius) :
    range (eM r) = definableClosure (M) A r := by
  have happly (s : BallRadius) (x : (S).Carrier s) : (J) x.1 = (eM s x).1 :=
    latticeIsometryOfModularBallEmbedding_apply_ball (Θ₀) (Θ) (hb₀) (hb) (hd₀) (hd)
      eM.toEmbedding s x
  have hJ (x : X) : Θ ((J) x) = Θ₀ x :=
    modular_latticeIsometryOfModularBallEmbedding (Θ₀) (Θ) (hb₀) (hb) (hd₀) (hd)
      eM.toEmbedding (fun x => x.finite_modular.ne) (fun x => x.finite_modular.ne) x
  have hu := unitVector_nonneg I hne
  have ha : (0 : W) ≤ a := (J).map_zero.symm.le.trans ((J).toLatticeLinearMap.monotone hu)
  have haGen : a ∈ ClosedBanachSublattice.generated (realBallParameters A) :=
    ClosedBanachSublattice.subset_generated _ (hAreal.symm ▸ mem_singleton a)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hxproj : eventProjection (booleanScalarSupport joins hjoins (u).scalar) x.1 = x.1 := by
      rw [unitVector_support I hne]
      exact (eventProjection_eq_self_iff _ _).mpr le_top
    have hband : (J) x.1 ∈ principalBand a := by
      rw [principalBand_eq_supportBand, mem_eventBand_iff, ← eventProjection_eq_self_iff]
      exact (map_principalProjection (J) u x.1 hu).symm.trans (congrArg (J) hxproj)
    have htrace := (parameterRatioAlgebra_restrictions (realBallParameters A)
      (measurableSet_Icc : MeasurableSet K) hfull a haGen ha).1
    obtain ⟨g, hg, hcuts⟩ := unitVector_ratio_exponentCuts I hne x.1
    have htarget (z : ℚ) :
        (supportRatio a ((J) x.1)).cut z ∈ supportRatioAlgebra ({a} : Set W) a := by
      apply (mem_supportRatioAlgebra_singleton_iff_exponentEvent a measurableSet_Icc hfull _).mpr
      refine ⟨g ⁻¹' Ioi (z : ℝ), hg measurableSet_Ioi, ?_⟩
      have hgz : MeasurableSet (g ⁻¹' Ioi (z : ℝ)) := hg measurableSet_Ioi
      have he := supportEventHom_exponentCoordinateValue (J) u hu hJ
        (isCompact_Icc : IsCompact K) (P₀).full hfull hgz
      exact he.symm.trans ((congrArg (supportEventHom (J) u hu) (hcuts z).symm).trans
        (supportEventHom_ratioCut (J) u x.1 hu z))
    have hf := realDefinableClosure_of_measurable_supportRatio ht hsat hhom hκ.le A hA
      (measurableSet_Icc : MeasurableSet K) hfull a ((J) x.1) ha haGen hband (by
        intro z
        rw [htrace, hAreal]
        exact htarget z)
    apply (ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ.le A hA (eM r x)).mpr
    rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA] at hf
    rw [← happly r x]
    exact hf
  · letI : ∀ s, CompleteSpace ((S).Carrier s) := fun s => by
      change CompleteSpace (ClosedBall X s)
      exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
    apply eM.definableClosure_subset_range A _ r
    intro s y hy
    have hyreal : y.1 = a := mem_singleton_iff.mp (hAreal ▸ ⟨⟨s, ⟨y, hy⟩⟩, rfl⟩)
    let x : (S).Carrier s := ⟨u, by rw [← (J).norm_map u, ← hyreal]; exact y.2⟩
    exact ⟨x, Subtype.ext ((happly s x).symm.trans hyreal.symm)⟩

end Monster

end
end NakanoLattices.NormalizedLebesgueProduct
