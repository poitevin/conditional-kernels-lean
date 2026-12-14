import ConditionalKernelsNondividing.FairBitConditioning
import ConditionalKernelsNondividing.KernelTypes

/-! Actual weighted, normalized kernels of the same native fair-bit names. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (p : Exponent (Ω × Bool))

theorem anchorMeasure_fairBitAnchor :
    anchorMeasure (μ.prod fairBitMeasure) p (fairBitAnchor μ p).1 = μ.prod fairBitMeasure := by
  have hd : variablePower p (fairBitAnchor μ p).1 =ᵐ[μ.prod fairBitMeasure] 1 := by
    filter_upwards [fairBitAnchor_ae μ p] with x hx
    simp only [variablePower, hx, abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, Pi.one_apply]
  rw [anchorMeasure, withDensity_congr_ae hd, withDensity_one]

def fairBitNormalizedNames
    (t : Fin 2 → ClosedBall (p.Space (μ.prod fairBitMeasure)) (1 : BallRadius)) :
    Ω × Bool → Fin 2 → ℝ :=
  normalizeTuple (fairBitAnchor μ p).1 (fun x i => (t i).1.1 x)

theorem diagonalBitNames_normalized_ae :
    fairBitNormalizedNames μ p (diagonalBitNames μ p) =ᵐ[μ.prod fairBitMeasure]
      diagonalBitTuple ∘ Prod.snd := by
  filter_upwards [fairBitAnchor_ae μ p, fairBitVector_ae μ p false] with x ha hx
  funext i
  change (fairBitVector μ p false).1 x / (fairBitAnchor μ p).1 x = _
  simp only [ha, hx, Bool.false_eq_true, ↓reduceIte, div_one]
  fin_cases i <;> rfl

theorem oppositeBitNames_normalized_ae :
    fairBitNormalizedNames μ p (oppositeBitNames μ p) =ᵐ[μ.prod fairBitMeasure]
      oppositeBitTuple ∘ Prod.snd := by
  filter_upwards [fairBitAnchor_ae μ p, fairBitVector_ae μ p false,
    fairBitVector_ae μ p true] with x ha hx hy
  funext i
  fin_cases i
  · change (fairBitVector μ p false).1 x / (fairBitAnchor μ p).1 x = _
    simp only [ha, hx, Bool.false_eq_true, ↓reduceIte, div_one]
    rfl
  · change (fairBitVector μ p true).1 x / (fairBitAnchor μ p).1 x = _
    simp only [ha, hy, ↓reduceIte, div_one]
    rfl

variable (hpFactor : Measurable[mΩ.comap (Prod.fst : Ω × Bool → Ω)] (p : Ω × Bool → ℝ))
  (parameters : LanguageParameters)

include hpFactor

theorem diagonalBitNames_concreteAnchoredKernel :
    concreteAnchoredKernel (parameters := parameters) (Γ := fun _ : Fin 2 => (1 : BallRadius))
        (fairBitAnchorConditioning μ p) (fairBitAnchor μ p) (diagonalBitNames μ p)
      =ᵐ[μ.prod fairBitMeasure] fun _ => fairBitMeasure.map diagonalBitTuple := by
  letI : IsFiniteMeasure (anchorMeasure (μ.prod fairBitMeasure) p (fairBitAnchor μ p).1) :=
    isFiniteMeasure_anchorMeasure (fairBitAnchor μ p).property
  change conditionalKernel (fairBitAnchorConditioning μ p)
    (anchorMeasure (μ.prod fairBitMeasure) p (fairBitAnchor μ p).1)
    (fairBitNormalizedNames μ p (diagonalBitNames μ p)) =ᵐ[μ.prod fairBitMeasure] _
  simp only [anchorMeasure_fairBitAnchor]
  rw [conditionalKernel_congr_ae
    (diagonalBitNames_normalized_ae μ p)]
  exact conditionalKernel_fairBitAnchor_factor μ p hpFactor diagonalBitTuple

theorem oppositeBitNames_concreteAnchoredKernel :
    concreteAnchoredKernel (parameters := parameters) (Γ := fun _ : Fin 2 => (1 : BallRadius))
        (fairBitAnchorConditioning μ p) (fairBitAnchor μ p) (oppositeBitNames μ p)
      =ᵐ[μ.prod fairBitMeasure] fun _ => fairBitMeasure.map oppositeBitTuple := by
  letI : IsFiniteMeasure (anchorMeasure (μ.prod fairBitMeasure) p (fairBitAnchor μ p).1) :=
    isFiniteMeasure_anchorMeasure (fairBitAnchor μ p).property
  change conditionalKernel (fairBitAnchorConditioning μ p)
    (anchorMeasure (μ.prod fairBitMeasure) p (fairBitAnchor μ p).1)
    (fairBitNormalizedNames μ p (oppositeBitNames μ p)) =ᵐ[μ.prod fairBitMeasure] _
  simp only [anchorMeasure_fairBitAnchor]
  rw [conditionalKernel_congr_ae
    (oppositeBitNames_normalized_ae μ p)]
  exact conditionalKernel_fairBitAnchor_factor μ p hpFactor oppositeBitTuple

theorem fairBitNames_concreteAnchoredKernels_ne :
    ¬ (concreteAnchoredKernel (parameters := parameters) (Γ := fun _ : Fin 2 => (1 : BallRadius))
        (fairBitAnchorConditioning μ p) (fairBitAnchor μ p) (diagonalBitNames μ p)
      =ᵐ[anchorMeasure (μ.prod fairBitMeasure) p (fairBitAnchor μ p).1]
        concreteAnchoredKernel (parameters := parameters) (Γ := fun _ : Fin 2 => (1 : BallRadius))
          (fairBitAnchorConditioning μ p) (fairBitAnchor μ p) (oppositeBitNames μ p)) := by
  rw [anchorMeasure_fairBitAnchor]
  intro h
  have hc := (diagonalBitNames_concreteAnchoredKernel μ p hpFactor parameters).symm.trans
    (h.trans (oppositeBitNames_concreteAnchoredKernel μ p hpFactor parameters))
  have hf : ∀ᵐ _ : Ω × Bool ∂μ.prod fairBitMeasure, False :=
    hc.mono fun _ hx => fairBitTuple_joint_laws_ne hx
  exact (IsProbabilityMeasure.ne_zero (μ.prod fairBitMeasure)) (by simpa using hf)

theorem fairBitNames_conditional_marginals (i : Fin 2) :
    conditionalKernel (fairBitAnchorConditioning μ p) (μ.prod fairBitMeasure)
        (fun x => fairBitNormalizedNames μ p (diagonalBitNames μ p) x i)
      =ᵐ[μ.prod fairBitMeasure]
        conditionalKernel (fairBitAnchorConditioning μ p) (μ.prod fairBitMeasure)
          (fun x => fairBitNormalizedNames μ p (oppositeBitNames μ p) x i) := by
  have hd := (diagonalBitNames_normalized_ae μ p).mono fun x hx => congrFun hx i
  have ho := (oppositeBitNames_normalized_ae μ p).mono fun x hx => congrFun hx i
  rw [conditionalKernel_congr_ae hd, conditionalKernel_congr_ae ho]
  exact (conditionalKernel_fairBitAnchor_factor μ p hpFactor
    (fun b => diagonalBitTuple b i)).trans
      ((Filter.EventuallyEq.of_eq (funext fun _ => fairBitTuple_marginal_laws i)).trans
        (conditionalKernel_fairBitAnchor_factor μ p hpFactor
          (fun b => oppositeBitTuple b i)).symm)

end
end ConditionalKernelsNondividing
