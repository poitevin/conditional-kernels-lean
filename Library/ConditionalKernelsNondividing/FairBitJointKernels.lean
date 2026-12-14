import ConditionalKernelsNondividing.IndependentFactorKernel
import ConditionalKernelsNondividing.MeasurePreservingBase
import Mathlib.MeasureTheory.Measure.Dirac

/-! Explicit fair-bit joint laws and their actual conditional kernels on an
independent product factor. The first factor and its conditioning algebra need
not be countably generated. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def fairBitMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance fairBitMeasure_probability : IsProbabilityMeasure fairBitMeasure := by
  constructor
  simpa [fairBitMeasure, Measure.add_apply, Measure.smul_apply] using
    ENNReal.inv_two_add_inv_two

theorem fairBitMeasure_map {Z : Type*} [MeasurableSpace Z] (g : Bool → Z) :
    fairBitMeasure.map g =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (g false) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (g true) := by
  simp only [fairBitMeasure, Measure.map_add _ _ (measurable_of_countable g),
    Measure.map_smul, Measure.map_dirac' (measurable_of_countable g)]

def fairBitReal (b : Bool) : ℝ := if b then 1 else 0

def diagonalBitTuple (b : Bool) : Fin 2 → ℝ := ![fairBitReal b, fairBitReal b]

def oppositeBitTuple (b : Bool) : Fin 2 → ℝ := ![fairBitReal b, 1 - fairBitReal b]

theorem fairBitTuple_marginal_laws (i : Fin 2) :
    fairBitMeasure.map (fun b => diagonalBitTuple b i) =
      fairBitMeasure.map (fun b => oppositeBitTuple b i) := by
  fin_cases i <;>
    simp [fairBitMeasure_map, diagonalBitTuple, oppositeBitTuple, fairBitReal, add_comm]

def equalCoordinateEvent : Set (Fin 2 → ℝ) := {z | z 0 = z 1}

theorem measurableSet_equalCoordinateEvent : MeasurableSet equalCoordinateEvent :=
  measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)

theorem diagonalBitTuple_law_equalCoordinates :
    (fairBitMeasure.map diagonalBitTuple) equalCoordinateEvent = 1 := by
  simpa [fairBitMeasure_map, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_equalCoordinateEvent,
    equalCoordinateEvent, diagonalBitTuple, fairBitReal] using ENNReal.inv_two_add_inv_two

theorem oppositeBitTuple_law_equalCoordinates :
    (fairBitMeasure.map oppositeBitTuple) equalCoordinateEvent = 0 := by
  norm_num [fairBitMeasure_map, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_equalCoordinateEvent,
    equalCoordinateEvent, oppositeBitTuple, fairBitReal]

theorem fairBitTuple_joint_laws_ne :
    fairBitMeasure.map diagonalBitTuple ≠ fairBitMeasure.map oppositeBitTuple := by
  intro h
  have := congrArg (fun ν => ν equalCoordinateEvent) h
  simp only [diagonalBitTuple_law_equalCoordinates,
    oppositeBitTuple_law_equalCoordinates, one_ne_zero] at this

theorem diagonalBitTuple_difference (b : Bool) :
    diagonalBitTuple b 0 - diagonalBitTuple b 1 = 0 := by
  simp [diagonalBitTuple]

theorem oppositeBitTuple_abs_difference (b : Bool) :
    |oppositeBitTuple b 0 - oppositeBitTuple b 1| = 1 := by
  cases b <;> norm_num [oppositeBitTuple, fairBitReal]

theorem fairBitProduct_atomless {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ) :
    IsAtomlessMeasure (μ.prod fairBitMeasure) :=
  isAtomlessMeasure_of_measurePreserving measurePreserving_fst hμ

variable {Ω : Type*} (H : MeasurableSpace (Ω × Bool)) [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

theorem fairBitTuple_conditional_marginals
    (hH : H ≤ mΩ.comap (Prod.fst : Ω × Bool → Ω)) (i : Fin 2) :
    conditionalKernel H (μ.prod fairBitMeasure) (fun x => diagonalBitTuple x.2 i)
      =ᵐ[μ.prod fairBitMeasure]
        conditionalKernel H (μ.prod fairBitMeasure) (fun x => oppositeBitTuple x.2 i) := by
  have hd := conditionalKernel_prod_factor_eq_const H (μ := μ) fairBitMeasure hH
    (measurable_of_countable (fun b => diagonalBitTuple b i))
  have ho := conditionalKernel_prod_factor_eq_const H (μ := μ) fairBitMeasure hH
    (measurable_of_countable (fun b => oppositeBitTuple b i))
  exact hd.trans ((Filter.EventuallyEq.of_eq (funext fun _ =>
    fairBitTuple_marginal_laws i)).trans ho.symm)

theorem diagonalBitTuple_conditional_kernel
    (hH : H ≤ mΩ.comap (Prod.fst : Ω × Bool → Ω)) :
    conditionalKernel H (μ.prod fairBitMeasure) (diagonalBitTuple ∘ Prod.snd)
      =ᵐ[μ.prod fairBitMeasure] fun _ => fairBitMeasure.map diagonalBitTuple :=
  conditionalKernel_prod_factor_eq_const H fairBitMeasure hH
    (measurable_of_countable diagonalBitTuple)

theorem oppositeBitTuple_conditional_kernel
    (hH : H ≤ mΩ.comap (Prod.fst : Ω × Bool → Ω)) :
    conditionalKernel H (μ.prod fairBitMeasure) (oppositeBitTuple ∘ Prod.snd)
      =ᵐ[μ.prod fairBitMeasure] fun _ => fairBitMeasure.map oppositeBitTuple :=
  conditionalKernel_prod_factor_eq_const H fairBitMeasure hH
    (measurable_of_countable oppositeBitTuple)

theorem fairBitTuple_conditional_joint_kernels_ne [IsProbabilityMeasure μ]
    (hH : H ≤ mΩ.comap (Prod.fst : Ω × Bool → Ω)) :
    ¬ (conditionalKernel H (μ.prod fairBitMeasure) (diagonalBitTuple ∘ Prod.snd)
      =ᵐ[μ.prod fairBitMeasure]
        conditionalKernel H (μ.prod fairBitMeasure) (oppositeBitTuple ∘ Prod.snd)) := by
  intro h
  have hc := (diagonalBitTuple_conditional_kernel H hH).symm.trans
    (h.trans (oppositeBitTuple_conditional_kernel H hH))
  have hf : ∀ᵐ _ : Ω × Bool ∂μ.prod fairBitMeasure, False :=
    hc.mono fun _ hx => fairBitTuple_joint_laws_ne hx
  exact (IsProbabilityMeasure.ne_zero (μ.prod fairBitMeasure)) (by simpa using hf)

end ConditionalKernelsNondividing
