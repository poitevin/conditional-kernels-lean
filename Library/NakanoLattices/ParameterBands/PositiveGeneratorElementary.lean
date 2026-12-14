import NakanoLattices.ParameterBands.PositiveGeneratorIsometry
import NakanoLattices.QuantifierElimination.CompactCompleteness
import ConditionalKernelsNondividing.LocalizableMeasures
import Mathlib.MeasureTheory.Measure.Support

/-! The elementary inclusion of the one-generator exponent model (Proposition 7.17). -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice
  MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

/-- The essential range of the identity exponent is the image of the
topological support of the measure on the compact value space. -/
theorem essentialExponentRange_compactCoordinateExponent (K : CompactNakanoRange)
    (ρ : Measure K.values) :
    essentialExponentRange (compactCoordinateExponent K) ρ =
      (Subtype.val : K.values → ℝ) '' ρ.support := by
  have hsub : essentialExponentRange (compactCoordinateExponent K) ρ ⊆ K.values :=
    (essentialExponentRange_subset_iff _ _ K.compact.isClosed).mpr
      (Filter.Eventually.of_forall Subtype.property)
  ext t
  constructor
  · intro ht
    let q : K.values := ⟨t, hsub ht⟩
    exact ⟨q, Metric.nhds_basis_ball.mem_measureSupport.mpr ht, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact Metric.nhds_basis_ball.mem_measureSupport.mp hq

namespace BooleanNakanoSpace

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p) {K : CompactNakanoRange} {L : LanguageParameters}
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "Q" => compactCoordinateExponent K
local notation "law" => booleanExponentDistribution joins joinLUB μ a.scalar p.scalar K.values
local notation "Θ" => cutModular (m := μ) (p := p)
local instance generatorElementaryIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

include hfull in
theorem positiveGeneratorExponentLaw_finite : IsFiniteMeasure law := by
  have hdist := positiveGeneratorExponentCoordinate_distribution a K.compact.measurableSet hfull
  refine ⟨?_⟩
  rw [← hdist, coordinateDistribution_univ]
  exact lt_top_iff_ne_top.mpr (conditionalScaleSupportMeasure_finite a)

variable (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)

local notation "N" => standardNakanoStructure L Q law hK
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp

local instance generatorCoordinateBanachLattice : RealBanachLattice ((Q).Space law) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The many-ball map of the exponent-coordinate isometry. -/
def positiveGeneratorBallEmbedding (ha : 0 ≤ a) :
    Embedding (N).toPrestructure P :=
  modularBallEmbedding (fun x : (Q).Space law => (Q).modular law x.1) Θ
    (fun n x => (Q).realModular_le_modularBound_of_norm_le law L hK n x.1 x.2) hb
    (fun n x y => (Q).abs_realModular_sub_le law L hK n x.1 y.1 x.2 y.2) hd
    (positiveGeneratorIsometry a hfull ha) (positiveGeneratorIsometry_modular a hfull ha)

include hfull in
/-- Full support and atomlessness give the exact compact-range theory for
the ordinary Nakano space on the weighted exponent law. -/
theorem positiveGeneratorBallStructure_models
    (hatomless : IsAtomlessMeasure law) (hsupport : (law).support = univ) :
    (atomlessCompactRangeTheory L K).Models (N).toPrestructure := by
  letI := positiveGeneratorExponentLaw_finite a hfull
  let D : StrictLocalization.{0} law := strictLocalizationOfFiniteMeasure law
  have hinterval : K.enclosingInterval.Contains Q := ⟨le_rfl, le_rfl⟩
  have hcore := standard_models_reconstructionTheory L K.enclosingInterval Q law hK hinterval
  have hcontain := (standard_models_compactContainment_iff Q law L hK hinterval D
    (CompactContainmentPolynomials.choose K)).mpr
      (Filter.Eventually.of_forall Subtype.property)
  have hrange : (Q).HasEssentialRange law K.values := by
    intro t ht r hr
    have h : (⟨t, ht⟩ : K.values) ∈ (law).support := by rw [hsupport]; trivial
    exact Metric.nhds_basis_ball.mem_measureSupport.mp h r hr
  have hwindow := standard_models_compactWindow L K Q law hK D hrange
  have hfrag := atomless_standard_models_fragmentationTheory L Q law hK hatomless
  rintro φ (((hφ | hφ) | hφ) | hφ)
  · exact hcore _ hφ
  · exact hcontain _ hφ
  · exact hwindow _ hφ
  · exact hfrag _ hφ

/-- The exponent-coordinate embedding is elementary under the hypotheses
on the weighted law in the manuscript. -/
theorem positiveGeneratorBallEmbedding_isElementary (ha : 0 ≤ a)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hatomless : IsAtomlessMeasure law) (hsupport : (law).support = univ) :
    (positiveGeneratorBallEmbedding a hfull hp hK ha).IsElementary := by
  let i := Prestructure.universeLiftIsomorphism.{0, 0, 0, 0, u} (N).toPrestructure
  let j := (positiveGeneratorBallEmbedding a hfull hp hK ha).comp i.symm.toEmbedding
  have hN := ((ElementaryEmbedding.ofIsomorphism i).models_iff _).mp
    (positiveGeneratorBallStructure_models a hfull hK hatomless hsupport)
  have hj : j.IsElementary := atomlessCompact_embedding_isElementary hN hM j
  let e : ElementaryEmbedding _ _ := ⟨j, hj⟩
  intro n Γ φ x
  let f := e.comp (ElementaryEmbedding.ofIsomorphism i)
  have hx : f.mapAssignment x = (positiveGeneratorBallEmbedding a hfull hp hK ha).mapAssignment x := by
    funext k
    change (positiveGeneratorBallEmbedding a hfull hp hK ha) (Γ k)
        (i.symm (Γ k) (i (Γ k) (x k))) =
      (positiveGeneratorBallEmbedding a hfull hp hK ha) (Γ k) (x k)
    exact congrArg (positiveGeneratorBallEmbedding a hfull hp hK ha (Γ k))
      ((i.toEquiv (Γ k)).symm_apply_apply (x k))
  rw [← hx]
  exact f.map_formula φ x

include hK in
/-- Every complete elementary submodel containing the named generator
contains the real image of the exponent-coordinate model. -/
theorem range_positiveGeneratorIsometry_subset_elementaryImage (ha : 0 ≤ a)
    (A : ∀ r, Set (ClosedBall X r)) (hsingle : realBallParameters A = {a})
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {N₀ : Structure (nakanoSignature L)} [∀ r, CompleteSpace (N₀.Carrier r)]
    (j : ElementaryEmbedding N₀.toPrestructure P) (hsub : ∀ r, A r ⊆ range (j r)) :
    range (positiveGeneratorIsometry a hfull ha) ⊆ realBallParameters (fun r => range (j r)) := by
  rw [range_positiveGeneratorIsometry_eq_realDefinableClosure a hfull hp A ha hsingle hK hM
    hsat hhom hκ hA]
  exact realDefinableClosure_subset_elementaryImage j A hsub

include hK in
/-- The elementary image contains the named generator. -/
theorem mem_range_positiveGeneratorIsometry (ha : 0 ≤ a)
    (A : ∀ r, Set (ClosedBall X r)) (hsingle : realBallParameters A = {a})
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ) :
    a ∈ range (positiveGeneratorIsometry a hfull ha) := by
  rw [range_positiveGeneratorIsometry_eq_realDefinableClosure a hfull hp A ha hsingle hK hM
    hsat hhom hκ hA]
  apply generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA
  exact ClosedBanachSublattice.subset_generated (realBallParameters A)
    (hsingle.symm ▸ mem_singleton a)

end BooleanNakanoSpace
end
end NakanoLattices
