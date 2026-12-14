import ConditionalKernelsNondividing.FairBitNakanoWitnesses
import ContinuousLogic.Types.Topology

/-! A literal original-language metric formula separates the fair-bit
tuples, hence their full types differ over every parameter interpretation. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic

noncomputable section

def fairBitDistanceFormula (parameters : LanguageParameters) :
    Formula (nakanoSignature parameters) (fun _ : Fin 2 => (1 : BallRadius)) :=
  Formula.distance (.variable (.ofIndex 0)) (.variable (.ofIndex 1))

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (p : Exponent (Ω × Bool)) {parameters : LanguageParameters}
  (hp : parameters.Compatible p)

theorem fairBitDistanceFormula_separates :
    (fairBitDistanceFormula parameters).realize
        (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
        (diagonalBitNames μ p) ≠
      (fairBitDistanceFormula parameters).realize
        (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
        (oppositeBitNames μ p) := by
  intro h
  let M := (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
  have hd := (normalizedDistance_eq_iff_nndist_eq M M (1 : BallRadius)
    (diagonalBitNames μ p 0) (diagonalBitNames μ p 1)
    (oppositeBitNames μ p 0) (oppositeBitNames μ p 1)).mp h
  have hr := congrArg (fun r : NNReal => (r : ℝ)) hd
  change dist (diagonalBitNames μ p 0).1 (diagonalBitNames μ p 1).1 =
    dist (oppositeBitNames μ p 0).1 (oppositeBitNames μ p 1).1 at hr
  rw [dist_eq_norm, dist_eq_norm, diagonalBitNames_norm_difference,
    oppositeBitNames_norm_difference] at hr
  exact zero_ne_one hr

theorem fairBitNames_completeTypeProfile_ne
    {Names : (nakanoSignature parameters).SortType → Type*}
    (parameter : ∀ r, Names r → ClosedBall (p.Space (μ.prod fairBitMeasure)) r) :
    realizedCompleteTypeProfile
        (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
        parameter (diagonalBitNames μ p) ≠
      realizedCompleteTypeProfile
        (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
        parameter (oppositeBitNames μ p) := by
  let φ : ParameterizedFormula (nakanoSignature parameters) Names
      (fun _ : Fin 2 => (1 : BallRadius)) :=
    { formulaArity := 2
      formulaDomain := fun _ => (1 : BallRadius)
      source := fun i => .variable (.ofIndex i)
      formula := fairBitDistanceFormula parameters }
  intro h
  exact fairBitDistanceFormula_separates μ p hp (congrFun h φ)

theorem fairBitNames_completeTypes_ne
    {Names : (nakanoSignature parameters).SortType → Type*}
    (parameter : ∀ r, Names r → ClosedBall (p.Space (μ.prod fairBitMeasure)) r) :
    CompleteTypeSpace.realizedType
        (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
        parameter (diagonalBitNames μ p) ≠
      CompleteTypeSpace.realizedType
        (standardNakanoStructure parameters p (μ.prod fairBitMeasure) hp).toPrestructure
        parameter (oppositeBitNames μ p) := by
  intro h
  exact fairBitNames_completeTypeProfile_ne μ p hp parameter (congrArg Subtype.val h)

end
end ConditionalKernelsNondividing
