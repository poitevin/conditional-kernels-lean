import ConditionalKernelsNondividing.DiffuseEventKernel
import Mathlib.Probability.ProductMeasure

/-! The actual countable independent interval extension, with elementary
coordinate inclusions of the original product fixing the whole source. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

abbrev independentIntervalMeasure : Measure (ℕ → unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

variable (K : WeightedDefect.ExponentInterval) (hK : K.lower < K.upper)

abbrev diffuseCountableMeasure : Measure (↥(Icc K.lower K.upper) × (ℕ → unitInterval)) :=
  (diffuseIntervalMeasure K hK).prod independentIntervalMeasure

def diffuseCountableExponent : Exponent (↥(Icc K.lower K.upper) × (ℕ → unitInterval)) :=
  pullbackExponent (intervalCoordinateExponent K) measurable_fst

def diffuseCoordinate (j : ℕ) :
    ↥(Icc K.lower K.upper) × (ℕ → unitInterval) → ↥(Icc K.lower K.upper) × unitInterval :=
  fun x => (x.1, x.2 j)

theorem measurePreserving_diffuseCoordinate (j : ℕ) :
    MeasurePreserving (diffuseCoordinate K j) (diffuseCountableMeasure K hK)
      (diffuseProductMeasure K hK) :=
  (MeasurePreserving.id (diffuseIntervalMeasure K hK)).prod
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) j)

theorem diffuseCountableMeasure_atomless : IsAtomlessMeasure (diffuseCountableMeasure K hK) :=
  isAtomlessMeasure_of_measurePreserving measurePreserving_fst (diffuseIntervalMeasure_atomless K hK)

theorem diffuseCountableExponent_hasEssentialRange :
    (diffuseCountableExponent K).HasEssentialRange (diffuseCountableMeasure K hK)
      (Icc K.lower K.upper) :=
  (hasEssentialRange_iff_of_measurePreserving measurePreserving_fst
    (Eventually.of_forall fun _ => rfl) _).mpr
      (intervalCoordinateExponent_hasEssentialRange_diffuse K hK)

def diffuseCountableSourceIsometry :=
  pullbackNakano (p := intervalCoordinateExponent K) (q := diffuseCountableExponent K)
    (μ := diffuseIntervalMeasure K hK) (ν := diffuseCountableMeasure K hK)
    measurePreserving_fst (Eventually.of_forall fun _ => rfl)

theorem diffuseCountableSourceIsometry_ae
    (f : (intervalCoordinateExponent K).Space (diffuseIntervalMeasure K hK)) :
    ((diffuseCountableSourceIsometry K hK f).1 :
      ↥(Icc K.lower K.upper) × (ℕ → unitInterval) → ℝ)
      =ᵐ[diffuseCountableMeasure K hK] fun x => f.1 x.1 :=
  ae_pullbackNakano measurePreserving_fst (Eventually.of_forall fun _ => rfl) f

def diffuseCoordinateIsometry (j : ℕ) :=
  pullbackNakano (p := diffuseProductExponent K) (q := diffuseCountableExponent K)
    (measurePreserving_diffuseCoordinate K hK j) (Eventually.of_forall fun _ => rfl)

theorem diffuseCoordinateIsometry_ae (j : ℕ)
    (f : (diffuseProductExponent K).Space (diffuseProductMeasure K hK)) :
    ((diffuseCoordinateIsometry K hK j f).1 :
      ↥(Icc K.lower K.upper) × (ℕ → unitInterval) → ℝ)
      =ᵐ[diffuseCountableMeasure K hK] fun x => f.1 (diffuseCoordinate K j x) :=
  ae_pullbackNakano (measurePreserving_diffuseCoordinate K hK j)
    (Eventually.of_forall fun _ => rfl) f

theorem diffuseCoordinateIsometry_source (j : ℕ)
    (f : (intervalCoordinateExponent K).Space (diffuseIntervalMeasure K hK)) :
    diffuseCoordinateIsometry K hK j (diffuseProductIsometry K hK f) =
      diffuseCountableSourceIsometry K hK f := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [diffuseCoordinateIsometry_ae K hK j (diffuseProductIsometry K hK f),
    (measurePreserving_diffuseCoordinate K hK j).quasiMeasurePreserving.ae_eq_comp
      (ae_pullbackNakano (p := intervalCoordinateExponent K) (q := diffuseProductExponent K)
        (μ := diffuseIntervalMeasure K hK) (ν := diffuseProductMeasure K hK)
        measurePreserving_fst (Eventually.of_forall fun _ => rfl) f),
    diffuseCountableSourceIsometry_ae K hK f] with x hj hp hs
  exact hj.trans (hp.trans hs.symm)

variable (parameters : LanguageParameters)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

abbrev diffuseCountableStructure :=
  standardNakanoStructure parameters (diffuseCountableExponent K) (diffuseCountableMeasure K hK) hbound

theorem diffuseCountableStructure_models :
    Theory.Models (Axioms2.theory parameters K)
      (diffuseCountableStructure K hK parameters hbound).toPrestructure :=
  Axioms2.finite_standard_models parameters K (diffuseCountableExponent K)
    (diffuseCountableMeasure K hK) (diffuseCountableMeasure_atomless K hK) hbound ⟨le_rfl, le_rfl⟩
    (diffuseCountableExponent_hasEssentialRange K hK)

def diffuseCountableSourceEmbedding :
    Embedding (diffuseIntervalStructure K hK parameters hbound).toPrestructure
      (diffuseCountableStructure K hK parameters hbound).toPrestructure :=
  standardNakanoEmbedding
    (show parameters.Compatible (intervalCoordinateExponent K) from hbound)
    (show parameters.Compatible (diffuseCountableExponent K) from hbound)
    (diffuseCountableSourceIsometry K hK)
    (modular_pullbackNakano measurePreserving_fst (Eventually.of_forall fun _ => rfl))

def diffuseCountableSourceElementaryEmbedding :
    ElementaryEmbedding (diffuseIntervalStructure K hK parameters hbound).toPrestructure
      (diffuseCountableStructure K hK parameters hbound).toPrestructure :=
  ⟨diffuseCountableSourceEmbedding K hK parameters hbound,
    scheduled_embedding_isElementary (diffuseIntervalStructure_models K hK parameters hbound)
      (diffuseCountableStructure_models K hK parameters hbound) hbound _⟩

def diffuseCoordinateEmbedding (j : ℕ) :
    Embedding (diffuseProductStructure K hK parameters hbound).toPrestructure
      (diffuseCountableStructure K hK parameters hbound).toPrestructure :=
  standardNakanoEmbedding
    (show parameters.Compatible (diffuseProductExponent K) from hbound)
    (show parameters.Compatible (diffuseCountableExponent K) from hbound)
    (diffuseCoordinateIsometry K hK j)
    (modular_pullbackNakano (measurePreserving_diffuseCoordinate K hK j)
      (Eventually.of_forall fun _ => rfl))

def diffuseCoordinateElementaryEmbedding (j : ℕ) :
    ElementaryEmbedding (diffuseProductStructure K hK parameters hbound).toPrestructure
      (diffuseCountableStructure K hK parameters hbound).toPrestructure :=
  ⟨diffuseCoordinateEmbedding K hK parameters hbound j,
    scheduled_embedding_isElementary (diffuseProductStructure_models K hK parameters hbound)
      (diffuseCountableStructure_models K hK parameters hbound) hbound _⟩

theorem diffuseCoordinateEmbedding_source (j : ℕ) (s : BallRadius)
    (f : ClosedBall ((intervalCoordinateExponent K).Space (diffuseIntervalMeasure K hK)) s) :
    diffuseCoordinateEmbedding K hK parameters hbound j s
        (diffuseProductEmbedding K hK parameters hbound s f) =
      diffuseCountableSourceEmbedding K hK parameters hbound s f :=
  Subtype.ext (diffuseCoordinateIsometry_source K hK j f.1)

variable {E : Set ↥(Icc K.lower K.upper)} (hE : MeasurableSet E)

def diffuseCountableEventName (j : ℕ) :=
  diffuseCoordinateEmbedding K hK parameters hbound j (1 : BallRadius) (diffuseEventName K hK hE)

theorem diffuseCountableEventName_ae (j : ℕ) :
    ((diffuseCountableEventName K hK parameters hbound hE j).1.1 :
      ↥(Icc K.lower K.upper) × (ℕ → unitInterval) → ℝ)
      =ᵐ[diffuseCountableMeasure K hK] fun x => eventIntervalBit E (x.1, x.2 j) :=
  (diffuseCoordinateIsometry_ae K hK j (diffuseEventVector K hK hE)).trans
    ((measurePreserving_diffuseCoordinate K hK j).quasiMeasurePreserving.ae_eq_comp
      (diffuseEventVector_ae K hK hE))

end
end ConditionalKernelsNondividing
