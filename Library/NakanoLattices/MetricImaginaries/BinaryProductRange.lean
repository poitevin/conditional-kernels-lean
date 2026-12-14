import NakanoLattices.MetricImaginaries.BinaryProductLaw
import NakanoLattices.MeasureAlgebras.CoordinateModel
import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice
import NakanoLattices.Conditioning.ConditionalScale
import NakanoFoundations.EssentialRange

/-! Proposition 11.9. The first coordinate is the exponent. Its law is
the dense atomic probability, including for singleton compact sets. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable (K : CompactNakanoRange)

abbrev Events := MeasureAlgebra (μ K)

local instance productComplete : CompleteBooleanAlgebra (Events K) := coordinateModelBooleanAlgebra (μ K)
local instance productBoolean : BooleanAlgebra (Events K) := (productComplete K).toBooleanAlgebra
local instance productLattice : Lattice (Events K) := (productBoolean K).toLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

def exponentEvents : SigmaBooleanEvaluation K.values (Events K) joins :=
  (β).comap (exponentCoord K) (exponent_preserving K).measurable

theorem exponent_distribution :
    coordinateDistribution (exponentEvents K) hj massData = ρ K := by
  ext U hU
  rw [coordinateDistribution_apply _ _ _ hU]
  change MeasureAlgebra.mass (μ K) (MeasureAlgebra.ofSet (μ K) _
    ((exponent_preserving K).measurable hU)) = _
  rw [MeasureAlgebra.mass_ofSet]
  exact (exponent_preserving K).measure_preimage hU.nullMeasurableSet

def p (x : Sample K) : ℝ := exponentCoord K x

theorem measurable_p : Measurable (p K) :=
  measurable_subtype_coe.comp (exponent_preserving K).measurable

theorem p_bounds (x : Sample K) : p K x ∈ Icc K.lower K.upper :=
  ⟨K.isLeast_lower.2 (exponentCoord K x).property,
   K.isGreatest_upper.2 (exponentCoord K x).property⟩

local notation "scalarP" => (coordinateModelScalar (μ K) (p K) (measurable_p K)).toRational

theorem evaluation :
    booleanScalarEvaluation joins hj scalarP =
      (exponentEvents K).comap Subtype.val measurable_subtype_coe :=
  booleanScalarEvaluation_coordinate (β) (p K) (measurable_p K)

private theorem full_of_contains {U : Set ℝ} (hU : MeasurableSet U) (h : K.values ⊆ U) :
    (booleanScalarEvaluation joins hj scalarP).value U hU = ⊤ := by
  rw [evaluation]
  change (exponentEvents K).value (Subtype.val ⁻¹' U) (measurable_subtype_coe hU) = _
  have he : (Subtype.val : K.values → ℝ) ⁻¹' U = univ :=
    eq_univ_of_forall fun z => h z.property
  simpa only [he] using (exponentEvents K).map_univ

def exponent : BooleanNakanoExponent joins hj where
  scalar := scalarP
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le K.isLeast_lower.1
  lower_le_upper := K.isGreatest_upper.2 K.isLeast_lower.1
  full := full_of_contains K measurableSet_Icc fun _ hx =>
    ⟨K.isLeast_lower.2 hx, K.isGreatest_upper.2 hx⟩

local notation "P" => booleanScalarEvaluation joins hj (exponent K).scalar

theorem exponent_full : (P).value K.values K.compact.measurableSet = ⊤ :=
  full_of_contains K _ Subset.rfl

theorem scalar_distribution :
    coordinateDistribution P hj massData = (ρ K).map Subtype.val := by
  change coordinateDistribution (booleanScalarEvaluation joins hj scalarP) hj massData = _
  ext U hU
  rw [evaluation, coordinateDistribution_apply _ _ _ hU, Measure.map_apply measurable_subtype_coe hU,
    ← exponent_distribution, coordinateDistribution_apply _ _ _ (measurable_subtype_coe hU)]
  rfl

/-- Every relative neighborhood of a point of K contains a term of the
dense sequence and therefore has nonzero Boolean value. -/
theorem essential_range : sigmaBooleanEssentialRange P K.values = K.values := by
  ext x
  refine ⟨And.left, fun hx => ⟨hx, fun ε hε hz => ?_⟩⟩
  have h : (ρ K).map Subtype.val (Metric.ball x ε) = 0 := by
    rw [← scalar_distribution, coordinateDistribution_apply _ _ _ measurableSet_ball, hz]
    exact ((massData).mass_eq_zero_iff _).mpr rfl
  rw [Measure.map_apply measurable_subtype_coe measurableSet_ball] at h
  exact (positive_open K (Metric.isOpen_ball.preimage continuous_subtype_val)
    ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩).ne' h

end
end NakanoLattices.MetricImaginaries.BinaryProduct
