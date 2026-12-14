import NakanoLattices.CanonicalBases.ExponentRegionBases
import NakanoLattices.CanonicalBases.NormalizedLebesgueQuantiles
import NakanoLattices.ParameterBands.PositiveGeneratorConverse

/-! Which exponent-region bases in the interval example are models of the compact-range theory. -/

namespace NakanoLattices.NormalizedLebesgueProduct

open Axioms2 BooleanNakanoSpace ConditionalKernelsNondividing ContinuousLogic
  GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

variable (I : WeightedDefect.ExponentInterval) (hne : I.lower < I.upper)

local notation "K" => Icc I.lower I.upper
local notation "η" => diffuseIntervalMeasure I hne
local notation "ρ" => (η).prod (volume : Measure unitInterval)
local notation "P₁" => exponent ρ I Prod.fst measurable_fst
local notation "β" => canonicalCoordinate ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "hj" => coordinateModelCountableSup_isLUB ρ
local notation "s" => productUnit I hne

local instance regionProductComplete : CompleteBooleanAlgebra (MeasureAlgebra ρ) :=
  coordinateModelBooleanAlgebra ρ
local instance regionProductBoolean : BooleanAlgebra (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance regionProductMin : Min (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toLattice.toSemilatticeInf.toMin

theorem cylinderVector_nonneg {U : Set K} (hU : MeasurableSet U) :
    0 ≤ cylinderVector I hne U hU := by
  let e := (firstCoordinate ρ).value U hU
  have he : e ≤ booleanScalarSupport j hj (s).scalar :=
    (le_top : e ≤ ⊤).trans_eq (productUnit_support I hne).symm
  rw [cylinderVector_eq_projection]
  exact (supportComponent s (productUnit_nonneg I hne) ⟨e, he⟩).2.1

/-- The exponent law of the region component is the restriction of the
normalized interval measure to the region. -/
theorem cylinderVector_exponentLaw {U : Set K} (hU : MeasurableSet U) :
    booleanExponentDistribution j hj (coordinateModelMeasureData ρ)
      (cylinderVector I hne U hU).scalar (P₁).scalar K = (η).restrict U := by
  ext V hV
  change booleanExponentDistribution j hj (coordinateModelMeasureData ρ)
    (booleanScalarIndicator j hj ((β).value (Prod.fst ⁻¹' U) (measurable_fst hU)))
    (P₁).scalar K V = _
  rw [booleanExponentDistribution_indicator_apply _ _ _ _ _ measurableSet_Icc hV]
  have hv : Measurable (fun x : K × unitInterval => (x.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hImage := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hV
  change (coordinateModelMeasureData ρ).mass ((β).value (Prod.fst ⁻¹' U) (measurable_fst hU) ⊓
    (booleanScalarEvaluation j hj (coordinateModelScalar ρ _ hv).toRational).value
      (Subtype.val '' V) hImage) = _
  rw [booleanScalarEvaluation_coordinate (β) _ hv]
  have hpre : (fun x : K × unitInterval => (x.1 : ℝ)) ⁻¹' (Subtype.val '' V) = Prod.fst ⁻¹' V := by
    change Prod.fst ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' V)) = Prod.fst ⁻¹' V
    rw [preimage_image_eq _ Subtype.val_injective]
  have hval :
      (β).value ((fun x : K × unitInterval => (x.1 : ℝ)) ⁻¹' (Subtype.val '' V))
        (hv hImage) =
      (β).value (Prod.fst ⁻¹' V) (measurable_fst hV) := by
    congr 1
  change (coordinateModelMeasureData ρ).mass ((β).value (Prod.fst ⁻¹' U) (measurable_fst hU) ⊓
    (β).value ((fun x : K × unitInterval => (x.1 : ℝ)) ⁻¹' (Subtype.val '' V)) (hv hImage)) = _
  rw [hval, ← (β).map_inter hj]
  change MeasureAlgebra.mass ρ
    (MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' (U ∩ V)) (measurable_fst (hU.inter hV))) = _
  rw [MeasureAlgebra.mass_ofSet, (measurePreserving_fst (μ := η) (ν := volume)).measure_preimage
    (hU.inter hV).nullMeasurableSet, Measure.restrict_apply hV, inter_comm]

variable {C : Type} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "Q" => compactCoordinateExponent (intervalRange I)

variable (J : LatticeLinearIsometry
    (BooleanNakanoSpace (coordinateModelMeasureData
      ((diffuseIntervalMeasure I hne).prod (volume : Measure unitInterval)))
      (exponent ((diffuseIntervalMeasure I hne).prod (volume : Measure unitInterval))
        I Prod.fst measurable_fst))
    (BooleanNakanoSpace μ p))
  (hJ : ∀ x, cutModular (J x) = cutModular x)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    (Icc I.lower I.upper) measurableSet_Icc = ⊤)

local notation "b[" U ", " hU "]" => J (cylinderVector I hne U hU)
local notation "Law[" U ", " hU "]" => booleanExponentDistribution joins joinLUB μ
  (BooleanNakanoSpace.scalar (J (cylinderVector I hne U hU))) p.scalar K

include hJ hfull in
/-- The same restricted law is computed on the image's original support. -/
theorem imageCylinder_exponentLaw {U : Set K} (hU : MeasurableSet U) :
    Law[U, hU] = (η).restrict U := by
  exact (supportEventHom_exponentDistribution J (cylinderVector I hne U hU)
    (cylinderVector_nonneg I hne hU) hJ isCompact_Icc (P₁).full hfull).trans
    (cylinderVector_exponentLaw I hne hU)

variable {L : LanguageParameters}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (hK : (2 : ℝ≥0∞) ^ (intervalRange I).upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := μ) (p := p) L hp

include hJ hfull in
theorem imageCylinderBallStructure_models_iff {U : Set K} (hU : MeasurableSet U) :
    (atomlessCompactRangeTheory L (intervalRange I)).Models
        (standardNakanoStructure L Q Law[U, hU] hK).toPrestructure ↔
      ((η).restrict U).support = univ := by
  refine (positiveGeneratorBallStructure_models_iff («K» := intervalRange I)
    (b[U, hU]) hfull hK).trans ?_
  change IsAtomlessMeasure Law[U, hU] ∧ (Law[U, hU]).support = univ ↔ _
  rw [imageCylinder_exponentLaw I hne J hJ hfull hU]
  exact ⟨And.right, fun hs => ⟨(diffuseIntervalMeasure_atomless I hne).restrict U hU, hs⟩⟩

variable (hM : (atomlessCompactRangeTheory L (intervalRange I)).Models
    (originalBallStructure (m := μ) (p := p) L hp).toPrestructure)
  {κ : Cardinal.{0}}
  (hsat : IsSaturated (originalBallStructure (m := μ) (p := p) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ)
  (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) (p := p) L hp) κ)

include hJ hfull hp hK hM hsat hκ hhom in
set_option maxHeartbeats 800000 in
/-- The coordinate presentation is onto each sort of the actual region
base, and satisfies the theory exactly when the restricted law has full support. -/
theorem imageCylinderDefinableBase_models_iff {U : Set K} (hU : MeasurableSet U) :
    ∃ f : Embedding (standardNakanoStructure L Q Law[U, hU] hK).toPrestructure (M).toPrestructure,
      (∀ r, range (f r) =
        definableClosure (M) (ballParametersOfVectors ({b[U, hU]} : Set X)) r) ∧
      ((atomlessCompactRangeTheory L (intervalRange I)).Models
          (standardNakanoStructure L Q Law[U, hU] hK).toPrestructure ↔
        ((η).restrict U).support = univ) := by
  have hb : 0 ≤ b[U, hU] :=
    J.map_zero.symm.le.trans (J.toLatticeLinearMap.monotone (cylinderVector_nonneg I hne hU))
  refine ⟨positiveGeneratorBallEmbedding (b[U, hU]) hfull hp hK hb, ?_,
    imageCylinderBallStructure_models_iff I hne J hJ hfull hK hU⟩
  intro r
  exact range_positiveGeneratorBallEmbedding_eq_definableClosure (b[U, hU]) hfull hp hK hb
    (ballParametersOfVectors {b[U, hU]}) (realBallParameters_ballParametersOfVectors {b[U, hU]})
    hM hsat hhom hκ (singletonBallParameters_small hp hκ (b[U, hU])) r

end
end NakanoLattices.NormalizedLebesgueProduct
