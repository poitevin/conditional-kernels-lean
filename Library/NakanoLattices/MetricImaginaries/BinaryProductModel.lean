import NakanoLattices.MetricImaginaries.BinaryProductCuts
import NakanoLattices.QuantifierElimination.CompactSourceWithAtom
import NakanoLattices.QuantifierElimination.CompactCompleteness
import NakanoLattices.MeasureAlgebras.CoordinateNakanoSeparability
import ConditionalKernelsNondividing.DenseElementaryReturn

/-! Proposition 11.9. The elementary copy of the product model over K
in a sufficiently saturated monster. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Axioms2 BooleanNakanoSpace ContinuousLogic Nakano.ContinuousLogic

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

abbrev Space := BooleanNakanoSpace massData (exponent K)

variable {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := massData) (p := exponent K) L hK

theorem models :
    (atomlessCompactRangeTheory L K).Models (M).toPrestructure := by
  have hexact := CompactSourceWithAtom.models_exact_of_exponentEvents
    (m := massData) (p := exponent K) L K hK rfl (exponent_full K)
    (essential_range K).ge (finite K ⊤).lt_top
  have hfrag := originalBallStructure_models_fragmentationTheory
    (m := massData) (p := exponent K) L hK (atomless K)
  rintro φ (hφ | hφ)
  · exact hexact φ hφ
  · exact hfrag φ hφ

theorem separable : TopologicalSpace.SeparableSpace (Space K) :=
  (⟨exponent K, p K, measurable_p K, rfl, p_bounds K⟩ :
    FiniteCoordinateExponent (μ K)).cutSpace_separable

local instance ballSeparable (r : BallRadius) : TopologicalSpace.SeparableSpace ((M).Carrier r) := by
  letI := separable K
  letI : SecondCountableTopology (Space K) := UniformSpace.secondCountable_of_separable _
  change TopologicalSpace.SeparableSpace (ClosedBall (Space K) r)
  infer_instance

local instance ballNonempty (r : BallRadius) : Nonempty ((M).Carrier r) :=
  ⟨⟨0, by simp⟩⟩

def denseBalls (r : BallRadius) : ℕ → (M).Carrier r := TopologicalSpace.denseSeq _

theorem dense_balls (r : BallRadius) : DenseRange (denseBalls K hK r) :=
  TopologicalSpace.denseRange_denseSeq _

/-- Completeness gives the empty elementary map. Saturation on countably
many dense names suffices to embed all the original balls. -/
theorem exists_embedding {N : Structure.{0,0,0,0} (nakanoSignature L)}
    [∀ r, CompleteSpace (N.Carrier r)] {κ : Cardinal.{0}}
    (hN : (atomlessCompactRangeTheory L K).Models N.toPrestructure)
    (hsat : IsSaturated N.toPrestructure κ) (hκ : Cardinal.aleph0 < κ) :
    Nonempty (ElementaryEmbedding (M).toPrestructure N.toPrestructure) := by
  let f := InjectivelyNamedPartialMap.empty
    (atomlessCompact_elementarilyEquivalent (models K hK) hN)
  have hnames : Cardinal.mk (Σ r, f.Names r) < κ := by
    change Cardinal.mk (Σ _ : BallRadius, ULift.{0} Empty) < κ
    exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ
  have hsmall : Cardinal.mk (Σ _ : BallRadius, ℕ) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt hκ
  obtain ⟨e, _⟩ := CarrierSubsetPartialMap.exists_elementaryEmbedding_of_small_dense_presentation
    hsat hκ.le f.source f.target f.sameType hnames (denseBalls K hK) (dense_balls K hK) hsmall
  exact ⟨e⟩

end
end NakanoLattices.MetricImaginaries.BinaryProduct
