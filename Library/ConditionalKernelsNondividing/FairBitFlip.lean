import ConditionalKernelsNondividing.FairBitIntervalSource
import ConditionalKernelsNondividing.FreshCopy

/-! A genuine source automorphism interchanges the two fair-bit coordinates
while fixing the independent exponent factor. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

theorem measurePreserving_fairBit_not : MeasurePreserving Bool.not fairBitMeasure fairBitMeasure := by
  refine ⟨measurable_of_countable _, ?_⟩
  rw [fairBitMeasure_map]
  simp [fairBitMeasure, add_comm]

def fairBitFlip {Ω : Type*} : Ω × Bool → Ω × Bool := Prod.map id Bool.not

theorem fairBitFlip_involutive {Ω : Type*} : Function.Involutive (fairBitFlip (Ω := Ω)) := by
  rintro ⟨x, b⟩
  cases b <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (q : Exponent Ω)

def fairBitFactorExponent : Exponent (Ω × Bool) := pullbackExponent q measurable_fst

theorem measurePreserving_fairBitFlip :
    MeasurePreserving (fairBitFlip (Ω := Ω)) (μ.prod fairBitMeasure) (μ.prod fairBitMeasure) :=
  (MeasurePreserving.id μ).prod measurePreserving_fairBit_not

omit [IsProbabilityMeasure μ] in
private theorem fairBitFactorExponent_flip :
    (fairBitFactorExponent q : Ω × Bool → ℝ) =ᵐ[μ.prod fairBitMeasure]
      (fairBitFactorExponent q : Ω × Bool → ℝ) ∘ fairBitFlip :=
  Eventually.of_forall fun _ => rfl

def fairBitFlipVector :
    LatticeLinearIsometry ((fairBitFactorExponent q).Space (μ.prod fairBitMeasure))
      ((fairBitFactorExponent q).Space (μ.prod fairBitMeasure)) :=
  pullbackNakano (measurePreserving_fairBitFlip μ) (fairBitFactorExponent_flip μ q)

theorem fairBitFlipVector_ae (f : (fairBitFactorExponent q).Space (μ.prod fairBitMeasure)) :
    ((fairBitFlipVector μ q f).1 : Ω × Bool → ℝ) =ᵐ[μ.prod fairBitMeasure]
      (f.1 : Ω × Bool → ℝ) ∘ fairBitFlip :=
  ae_pullbackNakano (measurePreserving_fairBitFlip μ) (fairBitFactorExponent_flip μ q) f

theorem fairBitFlipVector_involutive : Function.Involutive (fairBitFlipVector μ q) := by
  intro f
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [fairBitFlipVector_ae μ q (fairBitFlipVector μ q f),
    (measurePreserving_fairBitFlip μ).quasiMeasurePreserving.ae_eq_comp
      (fairBitFlipVector_ae μ q f)] with x hx hy
  exact hx.trans (hy.trans (congrArg (f.1 : Ω × Bool → ℝ) (fairBitFlip_involutive x)))

theorem fairBitFlipVector_coordinate (b : Bool) :
    fairBitFlipVector μ q (fairBitVector μ (fairBitFactorExponent q) b) =
      fairBitVector μ (fairBitFactorExponent q) (!b) := by
  apply Subtype.ext
  apply AEEqFun.ext
  filter_upwards [fairBitFlipVector_ae μ q (fairBitVector μ (fairBitFactorExponent q) b),
    (measurePreserving_fairBitFlip μ).quasiMeasurePreserving.ae_eq_comp
      (fairBitVector_ae μ (fairBitFactorExponent q) b),
    fairBitVector_ae μ (fairBitFactorExponent q) (!b)] with x hJ hx hy
  rw [hJ, hx, hy]
  cases b <;> cases hbit : x.2 <;> simp [fairBitFlip, fairBitReal, hbit]

variable {parameters : LanguageParameters} (hq : parameters.Compatible q)

def fairBitFlipIsomorphism :
    Isomorphism
      (standardNakanoStructure parameters (fairBitFactorExponent q) (μ.prod fairBitMeasure) hq).toPrestructure
      (standardNakanoStructure parameters (fairBitFactorExponent q) (μ.prod fairBitMeasure) hq).toPrestructure := by
  let J := fairBitFlipVector μ q
  let e := standardNakanoEmbedding
    (show parameters.Compatible (fairBitFactorExponent q) from hq)
    (show parameters.Compatible (fairBitFactorExponent q) from hq) J
    (modular_pullbackNakano (measurePreserving_fairBitFlip μ) (fairBitFactorExponent_flip μ q))
  refine ⟨e, fun r => ?_⟩
  have hi : Function.Involutive (e r) :=
    fun f => Subtype.ext (fairBitFlipVector_involutive μ q f.1)
  exact hi.bijective

theorem fairBitFlipIsomorphism_coordinate (b : Bool) :
    fairBitFlipIsomorphism μ q hq (1 : BallRadius) (fairBitVectorName μ (fairBitFactorExponent q) b) =
      fairBitVectorName μ (fairBitFactorExponent q) (!b) :=
  Subtype.ext (fairBitFlipVector_coordinate μ q b)

theorem fairBitCoordinates_parameterFreeProfile_eq :
    realizedCompleteTypeProfile
        (standardNakanoStructure parameters (fairBitFactorExponent q) (μ.prod fairBitMeasure) hq).toPrestructure
        (parameterFreeInterpretation _)
        (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) false) =
      realizedCompleteTypeProfile
        (standardNakanoStructure parameters (fairBitFactorExponent q) (μ.prod fairBitMeasure) hq).toPrestructure
        (parameterFreeInterpretation _)
        (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) true) := by
  let σ := fairBitFlipIsomorphism μ q hq
  have h := parameterFreeProfile_mapAssignment (ElementaryEmbedding.ofIsomorphism σ)
    (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) false)
  have ha : σ.toEmbedding.mapAssignment
      (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) false) =
      (fun _ : Fin 1 => fairBitVectorName μ (fairBitFactorExponent q) true) := by
    funext i
    exact fairBitFlipIsomorphism_coordinate μ q hq false
  change realizedCompleteTypeProfile _ _ (σ.toEmbedding.mapAssignment _) = _ at h
  rw [ha] at h
  exact h.symm

end
end ConditionalKernelsNondividing
