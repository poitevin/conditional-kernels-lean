import ConditionalKernelsNondividing.DiffuseIntervalLebesgue
import ConditionalKernelsNondividing.MeasurePreservingNakano
import ConditionalKernelsNondividing.ScheduledQuantifierElimination

/-! The actual elementary independent-interval extension of the diffuse
positive-generator source, with its original coordinate exponent. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable (K : WeightedDefect.ExponentInterval) (hK : K.lower < K.upper)

abbrev diffuseProductMeasure : Measure (↥(Icc K.lower K.upper) × unitInterval) :=
  (diffuseIntervalMeasure K hK).prod (volume : Measure unitInterval)

def diffuseProductExponent : Exponent (↥(Icc K.lower K.upper) × unitInterval) :=
  pullbackExponent (intervalCoordinateExponent K) measurable_fst

theorem diffuseProductMeasure_atomless : IsAtomlessMeasure (diffuseProductMeasure K hK) :=
  isAtomlessMeasure_of_measurePreserving measurePreserving_fst (diffuseIntervalMeasure_atomless K hK)

theorem diffuseProductExponent_hasEssentialRange :
    (diffuseProductExponent K).HasEssentialRange (diffuseProductMeasure K hK) (Icc K.lower K.upper) :=
  (hasEssentialRange_iff_of_measurePreserving measurePreserving_fst
    (Eventually.of_forall fun _ => rfl) _).mpr
      (intervalCoordinateExponent_hasEssentialRange_diffuse K hK)

def diffuseProductIsometry :=
  pullbackNakano (p := intervalCoordinateExponent K) (q := diffuseProductExponent K)
    (μ := diffuseIntervalMeasure K hK) (ν := diffuseProductMeasure K hK)
    measurePreserving_fst (Eventually.of_forall fun _ => rfl)

variable (parameters : LanguageParameters)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

abbrev diffuseProductStructure :=
  standardNakanoStructure parameters (diffuseProductExponent K) (diffuseProductMeasure K hK) hbound

theorem diffuseProductStructure_models :
    Theory.Models (Axioms2.theory parameters K)
      (diffuseProductStructure K hK parameters hbound).toPrestructure :=
  Axioms2.finite_standard_models parameters K (diffuseProductExponent K)
    (diffuseProductMeasure K hK) (diffuseProductMeasure_atomless K hK) hbound ⟨le_rfl, le_rfl⟩
    (diffuseProductExponent_hasEssentialRange K hK)

def diffuseProductEmbedding :
    Embedding (diffuseIntervalStructure K hK parameters hbound).toPrestructure
      (diffuseProductStructure K hK parameters hbound).toPrestructure :=
  standardNakanoEmbedding
    (show parameters.Compatible (intervalCoordinateExponent K) from hbound)
    (show parameters.Compatible (diffuseProductExponent K) from hbound)
    (diffuseProductIsometry K hK)
    (modular_pullbackNakano measurePreserving_fst (Eventually.of_forall fun _ => rfl))

def diffuseProductElementaryEmbedding :
    ElementaryEmbedding (diffuseIntervalStructure K hK parameters hbound).toPrestructure
      (diffuseProductStructure K hK parameters hbound).toPrestructure :=
  ⟨diffuseProductEmbedding K hK parameters hbound,
    scheduled_embedding_isElementary (diffuseIntervalStructure_models K hK parameters hbound)
      (diffuseProductStructure_models K hK parameters hbound) hbound _⟩

def diffuseProductOneName :=
  diffuseProductEmbedding K hK parameters hbound (1 : BallRadius) (diffuseIntervalOneName K hK)

theorem diffuseProductOneName_ae :
    ((diffuseProductOneName K hK parameters hbound).1.1 :
        ↥(Icc K.lower K.upper) × unitInterval → ℝ)
      =ᵐ[diffuseProductMeasure K hK] fun _ => 1 :=
  (ae_pullbackNakano measurePreserving_fst (Eventually.of_forall fun _ => rfl)
    (diffuseIntervalOne K hK)).trans
      (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (diffuseIntervalOne_ae K hK))

theorem diffuseProduct_dcl_one_eq_source_range (s : BallRadius) :
    definableClosure (diffuseProductStructure K hK parameters hbound)
        (singletonVectorParameters (diffuseProductOneName K hK parameters hbound)) s =
      range (diffuseProductEmbedding K hK parameters hbound s) := by
  letI : CompleteSpace ((diffuseIntervalStructure K hK parameters hbound).Carrier s) := by
    change CompleteSpace (ClosedBall
      ((intervalCoordinateExponent K).Space (diffuseIntervalMeasure K hK)) s)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  let e := diffuseProductElementaryEmbedding K hK parameters hbound
  have himage : e.parameterImage (singletonVectorParameters (diffuseIntervalOneName K hK)) =
      singletonVectorParameters (diffuseProductOneName K hK parameters hbound) := by
    funext r
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      cases hy
      rfl
    · intro hx
      cases hx
      exact ⟨diffuseIntervalOneName K hK, rfl, rfl⟩
  have h := e.parameterImage_definableClosure
    (singletonVectorParameters (diffuseIntervalOneName K hK)) s
  simp only [diffuseIntervalSource_dcl_one, himage] at h
  rw [← h]
  ext x
  change (∃ y, y ∈ (univ : Set _) ∧ e s y = x) ↔ ∃ y, e s y = x
  simp only [mem_univ, true_and]

end
end ConditionalKernelsNondividing
