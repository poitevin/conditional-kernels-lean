import ConditionalKernelsNondividing.FairBitNakanoWitnesses
import ConditionalKernelsNondividing.ConditioningAE

/-! The actual unit anchor and its singleton parameter family generate,
modulo null events, precisely the exponent algebra. -/

namespace ConditionalKernelsNondividing

open Filter MeasurableSpace MeasureTheory Nakano.Analysis Set
open scoped ENNReal

theorem anchorConditioning_one_eq_exponent {Y : Type*} (q : Y → ℝ) :
    anchorConditioning (fun _ => 1) q (fun _ : Unit => fun _ => 1) =
      (borel ℝ).comap q := by
  have hs : {y : Y | 0 < (1 : ℝ)} = univ := by ext y; simp
  apply le_antisymm
  · apply anchorConditioning_le_iff.mpr
    refine ⟨by rw [hs]; exact MeasurableSet.univ, ?_, ?_⟩
    · simpa only [hs, indicator_univ] using
        (Measurable.of_comap_le (le_refl ((borel ℝ).comap q)))
    · intro i
      simpa only [div_one] using (measurable_const : Measurable[(borel ℝ).comap q]
        (fun _ : Y => (1 : ℝ)))
  · have h := measurable_anchorExponent (fun _ : Y => (1 : ℝ)) q
      (fun _ : Unit => fun _ => (1 : ℝ))
    simpa only [hs, indicator_univ] using h.comap_le

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (p : Exponent (Ω × Bool))

@[implicit_reducible] def fairBitAnchorConditioning : MeasurableSpace (Ω × Bool) :=
  anchorConditioning (fairBitAnchor μ p).1 p (fun _ : Unit => (fairBitAnchor μ p).1)

theorem fairBitAnchorConditioning_le_completed_exponent :
    fairBitAnchorConditioning μ p ≤
      conditioningWithNullSets ((borel ℝ).comap p) (μ.prod fairBitMeasure) := by
  rw [← anchorConditioning_one_eq_exponent (p : Ω × Bool → ℝ)]
  apply anchorConditioning_le_conditioningWithNullSets
  · filter_upwards [fairBitAnchor_ae μ p] with x hx
    change (0 < (fairBitAnchor μ p).1 x) = (0 < (1 : ℝ))
    rw [hx]
  · filter_upwards [fairBitAnchor_ae μ p] with x hx
    simp [hx]
  · intro i
    filter_upwards [fairBitAnchor_ae μ p] with x hx
    simp [hx]

theorem exponent_le_completed_fairBitAnchorConditioning :
    (borel ℝ).comap p ≤
      conditioningWithNullSets (fairBitAnchorConditioning μ p) (μ.prod fairBitMeasure) := by
  rw [← anchorConditioning_one_eq_exponent (p : Ω × Bool → ℝ)]
  apply anchorConditioning_le_conditioningWithNullSets
  · filter_upwards [fairBitAnchor_ae μ p] with x hx
    change (0 < (1 : ℝ)) = (0 < (fairBitAnchor μ p).1 x)
    rw [hx]
  · filter_upwards [fairBitAnchor_ae μ p] with x hx
    simp [hx]
  · intro i
    filter_upwards [fairBitAnchor_ae μ p] with x hx
    simp [hx]

theorem fairBitAnchorConditioning_completed :
    conditioningWithNullSets (fairBitAnchorConditioning μ p) (μ.prod fairBitMeasure) =
      conditioningWithNullSets ((borel ℝ).comap p) (μ.prod fairBitMeasure) :=
  le_antisymm
    (conditioningWithNullSets_le_of_le (fairBitAnchorConditioning_le_completed_exponent μ p))
    (conditioningWithNullSets_le_of_le (exponent_le_completed_fairBitAnchorConditioning μ p))

theorem fairBitAnchorConditioning_le_ambient :
    fairBitAnchorConditioning μ p ≤ mΩ.prod (inferInstance : MeasurableSpace Bool) :=
  anchorConditioning_le_ambient (fairBitAnchor μ p).1.measurable
    p.measurable_toFun (fun _ => (fairBitAnchor μ p).1.measurable)

theorem conditionalKernel_fairBitAnchorConditioning
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {f : Ω × Bool → Z} (hf : AEMeasurable f (μ.prod fairBitMeasure)) :
    conditionalKernel (fairBitAnchorConditioning μ p) (μ.prod fairBitMeasure) f
      =ᵐ[μ.prod fairBitMeasure]
        conditionalKernel ((borel ℝ).comap p) (μ.prod fairBitMeasure) f :=
  conditionalKernel_ae_eq_of_same_aeEvents (fairBitAnchorConditioning_le_ambient μ p)
    p.measurable_toFun.comap_le (fairBitAnchorConditioning_le_completed_exponent μ p)
    (exponent_le_completed_fairBitAnchorConditioning μ p) hf

theorem conditionalKernel_fairBitAnchor_factor
    (hpFactor : Measurable[mΩ.comap (Prod.fst : Ω × Bool → Ω)] (p : Ω × Bool → ℝ))
    {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (g : Bool → Z) :
    conditionalKernel (fairBitAnchorConditioning μ p) (μ.prod fairBitMeasure) (g ∘ Prod.snd)
      =ᵐ[μ.prod fairBitMeasure] fun _ => fairBitMeasure.map g :=
  (conditionalKernel_fairBitAnchorConditioning μ p
    ((measurable_of_countable g).comp measurable_snd).aemeasurable).trans
      (conditionalKernel_prod_factor_eq_const ((borel ℝ).comap p) fairBitMeasure
        hpFactor.comap_le (measurable_of_countable g))

end
end ConditionalKernelsNondividing
