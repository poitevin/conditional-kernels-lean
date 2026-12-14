import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Completing a measure preserves the real L¹ lattice and its constants. -/

namespace Axioms2

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)

private def forgetCompletion : NullMeasurableSpace Ω μ → Ω := id

private theorem completionMeasurePreserving :
    MeasurePreserving (forgetCompletion μ) μ.completion μ := by
  have hm : Measurable (forgetCompletion μ) := fun _ hs => hs.nullMeasurableSet
  exact ⟨hm, Measure.ext fun s hs => by rw [Measure.map_apply hm hs]; rfl⟩

/-- The canonical linear isometry from L¹ to L¹ of the completed measure. -/
def completeMeasureL1 : Lp ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 μ.completion :=
  Lp.compMeasurePreservingₗᵢ ℝ (forgetCompletion μ) (completionMeasurePreserving μ)

theorem completeMeasureL1_abs (f : Lp ℝ 1 μ) :
    completeMeasureL1 μ |f| = |completeMeasureL1 μ f| := by
  apply Lp.ext
  have hf : completeMeasureL1 μ f =ᵐ[μ.completion] (f : Ω → ℝ) :=
    Lp.coeFn_compMeasurePreserving f (completionMeasurePreserving μ)
  have hfa : completeMeasureL1 μ |f| =ᵐ[μ.completion] (|f| : Lp ℝ 1 μ) :=
    Lp.coeFn_compMeasurePreserving |f| (completionMeasurePreserving μ)
  have ha : ∀ᵐ x ∂μ.completion, (|f| : Lp ℝ 1 μ) x = |f x| := Lp.coeFn_abs f
  filter_upwards [hf, hfa, ha, Lp.coeFn_abs (completeMeasureL1 μ f)] with x h1 h2 h3 h4
  rw [h2, h3, h4, h1]

theorem completeMeasureL1_surjective : Function.Surjective (completeMeasureL1 μ) := by
  refine Lp.induction ENNReal.one_ne_top (fun f => f ∈ Set.range (completeMeasureL1 μ)) ?_ ?_
    (completeMeasureL1 μ).isometry.isClosedEmbedding.isClosed_range
  · intro c s hs hsfin
    let t : Set Ω := toMeasurable μ s
    have ht : MeasurableSet t := measurableSet_toMeasurable _ _
    have htfin : μ t ≠ ∞ := by
      rw [measure_toMeasurable]
      exact hsfin.ne
    refine ⟨indicatorConstLp 1 ht htfin c, ?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    let f := indicatorConstLp 1 ht htfin c
    have hcomp : completeMeasureL1 μ f =ᵐ[μ.completion] (f : Ω → ℝ) :=
      Lp.coeFn_compMeasurePreserving f (completionMeasurePreserving μ)
    have hind : ∀ᵐ x ∂μ.completion, f x = t.indicator (fun _ => c) x :=
      indicatorConstLp_coeFn (p := 1) (hs := ht) (hμs := htfin) (c := c)
    have hae : ∀ᵐ x ∂μ.completion, x ∈ t ↔ x ∈ s :=
      (@NullMeasurableSet.toMeasurable_ae_eq Ω mΩ μ s hs).mono fun _ h => Iff.of_eq h
    filter_upwards [hcomp, hind, hae,
      indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hsfin.ne) (c := c)]
      with x h1 h2 h3 h4
    rw [h1, h2, h4]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem (h3.mpr hxs), Set.indicator_of_mem hxs]
    · rw [Set.indicator_of_notMem (fun hxt => hxs (h3.mp hxt)), Set.indicator_of_notMem hxs]
  · intro f g hf hg _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy]⟩

instance [IsFiniteMeasure μ] : IsFiniteMeasure μ.completion :=
  ⟨by rw [Measure.completion_apply]; exact measure_lt_top μ _⟩

theorem completeMeasureL1_const [IsFiniteMeasure μ] (c : ℝ) :
    completeMeasureL1 μ (Lp.const 1 μ c) = Lp.const 1 μ.completion c := by
  apply Lp.ext
  let f := Lp.const 1 μ c
  have hcomp : completeMeasureL1 μ f =ᵐ[μ.completion] (f : Ω → ℝ) :=
    Lp.coeFn_compMeasurePreserving f (completionMeasurePreserving μ)
  have hf : ∀ᵐ x ∂μ.completion, f x = c := Lp.coeFn_const 1 μ c
  filter_upwards [hcomp, hf, Lp.coeFn_const 1 μ.completion c] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

end
end Axioms2
