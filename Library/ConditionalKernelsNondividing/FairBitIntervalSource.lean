import ConditionalKernelsNondividing.FairBitAnchoredKernels
import ConditionalKernelsNondividing.FairBitTypeSeparation
import ConditionalKernelsNondividing.UnitIntervalExponentSource
import ConditionalKernelsNondividing.MeasurePreservingNakano
import Axioms2.Theory

/-! An explicit atomless probability source for the fair-bit example,
with every prescribed exponent interval on the independent first factor. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

abbrev fairBitIntervalMeasure : Measure (unitInterval × Bool) :=
  (volume : Measure unitInterval).prod fairBitMeasure

def fairBitIntervalExponent (K : WeightedDefect.ExponentInterval) :
    Exponent (unitInterval × Bool) :=
  pullbackExponent (unitIntervalExponent K) measurable_fst

theorem fairBitIntervalMeasure_atomless : IsAtomlessMeasure fairBitIntervalMeasure :=
  fairBitProduct_atomless isAtomlessMeasure_unitInterval_volume

theorem fairBitIntervalExponent_firstFactor (K : WeightedDefect.ExponentInterval) :
    Measurable[(inferInstance : MeasurableSpace unitInterval).comap
      (Prod.fst : unitInterval × Bool → unitInterval)]
      (fairBitIntervalExponent K : unitInterval × Bool → ℝ) :=
  (unitIntervalExponent K).measurable_toFun.comp (Measurable.of_comap_le le_rfl)

theorem fairBitIntervalExponent_hasEssentialRange (K : WeightedDefect.ExponentInterval) :
    (fairBitIntervalExponent K).HasEssentialRange fairBitIntervalMeasure (Icc K.lower K.upper) :=
  (hasEssentialRange_iff_of_measurePreserving measurePreserving_fst
    (Eventually.of_forall fun _ => rfl) _).mpr (unitIntervalExponent_hasEssentialRange K)

theorem fairBitIntervalExponent_not_ae_constant (K : WeightedDefect.ExponentInterval)
    (hK : K.lower < K.upper) (c : ℝ) :
    ¬ ((fairBitIntervalExponent K : unitInterval × Bool → ℝ)
      =ᵐ[fairBitIntervalMeasure] fun _ => c) := by
  intro hc
  have hct (t : ℝ) (ht : t ∈ Icc K.lower K.upper) : c = t := by
    by_contra hne
    have hpos := fairBitIntervalExponent_hasEssentialRange K t ht (dist c t)
      (dist_pos.mpr hne)
    have heq : (fairBitIntervalExponent K) ⁻¹' Metric.ball t (dist c t)
        =ᵐ[fairBitIntervalMeasure] (∅ : Set (unitInterval × Bool)) := by
      filter_upwards [hc] with x hx
      change ((fairBitIntervalExponent K x) ∈ Metric.ball t (dist c t)) = False
      simp [Metric.mem_ball, hx]
    have hz : fairBitIntervalMeasure ((fairBitIntervalExponent K) ⁻¹' Metric.ball t (dist c t)) = 0 :=
      (measure_congr heq).trans (measure_empty)
    exact hpos.ne' hz
  exact hK.ne ((hct K.lower ⟨le_rfl, K.lower_le_upper⟩).symm.trans
    (hct K.upper ⟨K.lower_le_upper, le_rfl⟩))

variable (parameters : LanguageParameters) (K : WeightedDefect.ExponentInterval)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

abbrev fairBitIntervalStructure :=
  standardNakanoStructure parameters (fairBitIntervalExponent K) fairBitIntervalMeasure
    (show parameters.Compatible (fairBitIntervalExponent K) from hbound)

theorem fairBitIntervalStructure_models :
    Theory.Models (Axioms2.theory parameters K)
      (fairBitIntervalStructure parameters K hbound).toPrestructure :=
  Axioms2.finite_standard_models parameters K (fairBitIntervalExponent K)
    fairBitIntervalMeasure fairBitIntervalMeasure_atomless hbound ⟨le_rfl, le_rfl⟩
    (fairBitIntervalExponent_hasEssentialRange K)

theorem fairBitIntervalSource_joint_kernels_ne :
    ¬ (concreteAnchoredKernel (parameters := parameters) (Γ := fun _ : Fin 2 => (1 : BallRadius))
        (fairBitAnchorConditioning volume (fairBitIntervalExponent K))
        (fairBitAnchor volume (fairBitIntervalExponent K))
        (diagonalBitNames volume (fairBitIntervalExponent K))
      =ᵐ[fairBitIntervalMeasure]
        concreteAnchoredKernel (parameters := parameters) (Γ := fun _ : Fin 2 => (1 : BallRadius))
          (fairBitAnchorConditioning volume (fairBitIntervalExponent K))
          (fairBitAnchor volume (fairBitIntervalExponent K))
          (oppositeBitNames volume (fairBitIntervalExponent K))) := by
  have h := fairBitNames_concreteAnchoredKernels_ne volume (fairBitIntervalExponent K)
    (fairBitIntervalExponent_firstFactor K) parameters
  rwa [anchorMeasure_fairBitAnchor] at h

theorem fairBitIntervalSource_marginal_kernels_eq (i : Fin 2) :
    conditionalKernel (fairBitAnchorConditioning volume (fairBitIntervalExponent K))
        fairBitIntervalMeasure
        (fun x => fairBitNormalizedNames volume (fairBitIntervalExponent K)
          (diagonalBitNames volume (fairBitIntervalExponent K)) x i)
      =ᵐ[fairBitIntervalMeasure]
        conditionalKernel (fairBitAnchorConditioning volume (fairBitIntervalExponent K))
          fairBitIntervalMeasure
          (fun x => fairBitNormalizedNames volume (fairBitIntervalExponent K)
            (oppositeBitNames volume (fairBitIntervalExponent K)) x i) :=
  fairBitNames_conditional_marginals volume (fairBitIntervalExponent K)
    (fairBitIntervalExponent_firstFactor K) i

end
end ConditionalKernelsNondividing
