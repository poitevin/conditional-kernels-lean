import NakanoLattices.ParameterBands.PositiveGeneratorElementary
import NakanoLattices.ParameterBands.StandardFragmentationNecessity
import NakanoLattices.ParameterBands.StandardWindowNecessity
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! The converse of the elementary one-generator criterion (Proposition 7.17). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p) {K : CompactNakanoRange} {L : LanguageParameters}
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)

local notation "Q" => compactCoordinateExponent K
local notation "law" => booleanExponentDistribution (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) μ a.scalar p.scalar K.values
local notation "N" => standardNakanoStructure L Q law hK
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp

include hfull in
/-- The splitting tests force atomlessness and the reciprocal window tests
force full support in the weighted exponent law. -/
theorem positiveGeneratorBallStructure_models_iff :
    (atomlessCompactRangeTheory L K).Models (N).toPrestructure ↔
      IsAtomlessMeasure law ∧ (law).support = univ := by
  constructor
  · intro hN
    letI := positiveGeneratorExponentLaw_finite a hfull
    have hfrag : (fragmentationTheory L standardFragmentationGuardSchedule).Models
        (N).toPrestructure := fun φ hφ => hN φ (Or.inr hφ)
    have hwin : (compactWindowTheory L K).Models (N).toPrestructure :=
      fun φ hφ => hN φ (Or.inl (Or.inr hφ))
    refine ⟨standard_atomlessMeasure_of_models_fragmentationTheory Q law L hK hfrag, ?_⟩
    have hessential := standard_hasEssentialRange_of_models_compactWindow Q law L hK K hwin
    exact eq_univ_of_forall fun q =>
      Metric.nhds_basis_ball.mem_measureSupport.mpr (hessential (q : ℝ) q.2)
  · rintro ⟨hatomless, hsupport⟩
    exact positiveGeneratorBallStructure_models a hfull hK hatomless hsupport

/-- The lattice over one named generator is elementary exactly when its
weighted exponent law is atomless and has full topological support. -/
theorem positiveGeneratorBallEmbedding_isElementary_iff (ha : 0 ≤ a)
    (hM : (atomlessCompactRangeTheory L K).Models P) :
    (positiveGeneratorBallEmbedding a hfull hp hK ha).IsElementary ↔
      IsAtomlessMeasure law ∧ (law).support = univ := by
  constructor
  · intro he
    let j : ElementaryEmbedding (N).toPrestructure P :=
      ⟨positiveGeneratorBallEmbedding a hfull hp hK ha, he⟩
    exact (positiveGeneratorBallStructure_models_iff a hfull hK).mp ((j.models_iff _).mpr hM)
  · rintro ⟨hatomless, hsupport⟩
    exact positiveGeneratorBallEmbedding_isElementary a hfull hp hK ha hM hatomless hsupport

set_option maxHeartbeats 1000000 in
/-- In each ball, the image of the exponent-coordinate embedding is exactly
the definable closure in that sort. -/
theorem range_positiveGeneratorBallEmbedding_eq_definableClosure (ha : 0 ≤ a)
    (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))
    (hsingle : realBallParameters A = {a})
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (r : BallRadius) :
    range (positiveGeneratorBallEmbedding a hfull hp hK ha r) = definableClosure M A r := by
  let J := positiveGeneratorIsometry a hfull ha
  let f := positiveGeneratorBallEmbedding a hfull hp hK ha
  have hJ := range_positiveGeneratorIsometry_eq_realDefinableClosure a hfull hp A ha hsingle hK
    hM hsat hhom hκ hA
  have hfixed := realDefinableClosure_eq_fixedRealSublattice («Θ» := Θ) (hbound := hb) (hdiff := hd)
    hsat hhom hκ.le A hA
  ext x
  have hx : x ∈ definableClosure M A r ↔ x.1 ∈ range J := by
    change _ ↔ x.1 ∈ range (positiveGeneratorIsometry a hfull ha)
    rw [hJ, hfixed]
    exact ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ.le A hA x
  rw [hx]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    have hyball : ‖y‖ ≤ (r : ℕ) := by
      rw [← J.norm_map, hy]
      exact x.2
    let yball : (N).Carrier r := ⟨y, hyball⟩
    exact ⟨yball, Subtype.ext hy⟩

end
end NakanoLattices.BooleanNakanoSpace
