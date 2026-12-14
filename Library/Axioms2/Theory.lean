import Nakano.ContinuousLogic.PartitionModelTheory

/-! The seven-fragment theory from Definition `def:full-theory`, with the
guard schedules proved for the canonical finite models in the Nakano library. -/

namespace Axioms2

open MeasureTheory
open Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory

/-- The five reconstruction families: the Banach lattice, modular,
power bounds, logarithmic convexity, and disjoint partitions. -/
def reconstructionTheory (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :=
  (sigmaNakanoScheduledOrliczCore parameters interval
    (standardMonotonicityGuardSchedule parameters)
    (standardDisjointAdditivityGuardSchedule parameters)
    (standardLuxemburgGuardSchedule parameters) ∪
    logConvexityTheory parameters standardLogConvexityGuardSchedule) ∪
    partitionTheory parameters interval (standardPartitionGuardSchedule parameters interval)

theorem reconstructionTheory_countable (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) :
    Set.Countable (reconstructionTheory parameters interval) :=
  ((sigmaNakanoScheduledOrliczCore_countable parameters interval
    (standardMonotonicityGuardSchedule parameters)
    (standardDisjointAdditivityGuardSchedule parameters)
    (standardLuxemburgGuardSchedule parameters)).union
    (logConvexityTheory_countable parameters standardLogConvexityGuardSchedule)).union
    (partitionTheory_countable parameters interval (standardPartitionGuardSchedule parameters interval))

theorem models_reconstructionTheory_iff {parameters : LanguageParameters}
    {interval : WeightedDefect.ExponentInterval}
    {M : ContinuousLogic.Prestructure (nakanoSignature parameters)} :
    ContinuousLogic.Theory.Models (reconstructionTheory parameters interval) M ↔
      ContinuousLogic.Theory.Models (sigmaNakanoScheduledOrliczCore parameters interval
        (standardMonotonicityGuardSchedule parameters)
        (standardDisjointAdditivityGuardSchedule parameters)
        (standardLuxemburgGuardSchedule parameters)) M ∧
      ContinuousLogic.Theory.Models
        (logConvexityTheory parameters standardLogConvexityGuardSchedule) M ∧
      ContinuousLogic.Theory.Models
        (partitionTheory parameters interval (standardPartitionGuardSchedule parameters interval)) M := by
  simp only [reconstructionTheory, ContinuousLogic.Theory.Models]
  aesop

/-- The manuscript's scheduled theory in the normalized many-ball language. -/
def theory (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval) :=
  sigmaNakanoScheduledCore parameters interval
    (standardMonotonicityGuardSchedule parameters)
    (standardDisjointAdditivityGuardSchedule parameters)
    (standardLuxemburgGuardSchedule parameters)
    standardFragmentationGuardSchedule
    standardLogConvexityGuardSchedule
    (standardPartitionGuardSchedule parameters interval)

theorem models_reconstructionTheory_of_models {parameters : LanguageParameters}
    {interval : WeightedDefect.ExponentInterval}
    {M : ContinuousLogic.Prestructure (nakanoSignature parameters)}
    (hM : ContinuousLogic.Theory.Models (theory parameters interval) M) :
    ContinuousLogic.Theory.Models (reconstructionTheory parameters interval) M := by
  simp only [theory, models_sigmaNakanoScheduledCore_iff,
    models_sigmaNakanoScheduledLogConvexityCore_iff, models_sigmaNakanoScheduledWindowPinningCore_iff,
    models_sigmaNakanoScheduledFragmentationCore_iff] at hM
  exact models_reconstructionTheory_iff.mpr ⟨hM.1.1.1.1, hM.1.2, hM.2⟩

/-- The five reconstruction families hold on any canonical Nakano space
whose exponent lies in the enclosing interval. -/
theorem standard_models_reconstructionTheory {Ω : Type*} [MeasurableSpace Ω]
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Nakano.Analysis.Exponent Ω) (μ : Measure Ω)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p) :
    ContinuousLogic.Theory.Models (reconstructionTheory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure :=
  models_reconstructionTheory_iff.mpr
    ⟨standard_models_sigmaNakanoScheduledOrliczCore parameters interval p μ hparameters hinterval,
      standard_models_logConvexityTheory parameters p μ hparameters,
      standard_models_partitionTheory parameters interval p μ hparameters hinterval⟩

/-- The scheduled theory is countable. -/
theorem theory_countable (parameters : LanguageParameters)
    (interval : WeightedDefect.ExponentInterval) : Set.Countable (theory parameters interval) :=
  sigmaNakanoScheduledCore_countable parameters interval
    (standardMonotonicityGuardSchedule parameters)
    (standardDisjointAdditivityGuardSchedule parameters)
    (standardLuxemburgGuardSchedule parameters)
    standardFragmentationGuardSchedule
    standardLogConvexityGuardSchedule
    (standardPartitionGuardSchedule parameters interval)

/-- The finite-measure canonical case of Proposition `prop:necessity`. -/
theorem finite_standard_models {Ω : Type*} [MeasurableSpace Ω]
    (parameters : LanguageParameters) (interval : WeightedDefect.ExponentInterval)
    (p : Nakano.Analysis.Exponent Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hμ : IsAtomlessMeasure μ)
    (hparameters : parameters.Compatible p) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper)) :
    ContinuousLogic.Theory.Models (theory parameters interval)
      (standardNakanoStructure parameters p μ hparameters).toPrestructure :=
  standard_models_sigmaNakanoScheduledCore parameters interval p μ hμ hparameters
    hinterval hessential

end Axioms2
