import ConditionalKernelsNondividing.FiniteEventIndicators
import ConditionalKernelsNondividing.ModularFiniteSupport
import ConditionalKernelsNondividing.NativeEventExhaustion
import ConditionalKernelsNondividing.SimpleAnchorApproximation

/-! Finite-measure simple scalars in the Luxemburg norm (Proposition 1.9). -/

namespace NakanoLattices

open ConditionalKernelsNondividing Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}

/-- A finite-measure simple scalar has a simple representative vanishing off
a measurable set of finite measure. This condition is on the a.e. class. -/
def IsFiniteMeasureSimple (f : p.Space μ) : Prop :=
  ∃ (s : SimpleFunc Ω ℝ) (E : Set Ω),
    MeasurableSet E ∧ μ E < ∞ ∧ (∀ x ∉ E, s x = 0) ∧ (f.1 : Ω → ℝ) =ᵐ[μ] s

theorem exists_simple_approximation_on_event (f : p.Space μ) {E : Set Ω}
    (hE : MeasurableSet E) (hfin : μ E < ∞) :
    ∃ u : ℕ → p.Space μ, (∀ n, IsFiniteMeasureSimple (u n)) ∧
      Tendsto u atTop (𝓝 (Exponent.Space.indicatorPart p f E hE)) := by
  let a := finiteEventIndicator (p := p) E hE hfin
  let z := Exponent.Space.indicatorPart p f E hE
  have ha : (a.1 : Ω → ℝ) =ᵐ[μ] E.indicator (fun _ => 1) := by
    change (aeIndicator E hE (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] _
    filter_upwards [aeIndicator_coeFn E hE (1 : Ω →ₘ[μ] ℝ),
      AEEqFun.coeFn_one (α := Ω) (μ := μ) (β := ℝ)] with x hx hOne
    by_cases h : x ∈ E <;> simp [hx, h, hOne]
  have hz : (z.1 : Ω → ℝ) =ᵐ[μ] fun x => a.1 x * f.1 x := by
    have hind : (z.1 : Ω → ℝ) =ᵐ[μ] E.indicator f.1 := aeIndicator_coeFn E hE f.1
    filter_upwards [hind, ha] with x hx hax
    by_cases h : x ∈ E <;> simp [hx, hax, h]
  obtain ⟨s, u, _, hu, _, hlim⟩ :=
    exists_tendsto_simpleAnchorMultiples a z f.1 f.1.measurable hz
  refine ⟨u, fun n => ⟨(s n).restrict E, E, hE, hfin, ?_, ?_⟩, hlim⟩
  · intro x hx
    simp [SimpleFunc.restrict_apply _ hE, hx]
  · filter_upwards [hu n, ha] with x hx hax
    by_cases h : x ∈ E <;> simp [SimpleFunc.restrict_apply _ hE, hx, hax, h]

/-- Indicators of the strict cuts at 1/(n+1) converge to the vector in norm. -/
theorem strictCut_restrictions_tendsto (f : p.Space μ) :
    Tendsto (fun n : ℕ =>
      Exponent.Space.indicatorPart p f {x | 1 / ((n : ℝ) + 1) < |f.1 x|}
        (measurableSet_lt measurable_const f.1.measurable.abs))
      atTop (𝓝 f) := by
  apply nativeIndicator_exhaustion_tendsto
  · intro i j hij
    exact Eventually.of_forall fun _ hx =>
      (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hx
  · filter_upwards [] with x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    exact mem_iUnion.mpr ⟨n, hn⟩

/-- Simple scalars supported on finite-measure events are dense in every
Nakano space, including over a nonsemifinite original measure. -/
theorem dense_finiteMeasureSimple (p : Exponent Ω) (μ : Measure Ω) :
    Dense {f : p.Space μ | IsFiniteMeasureSimple f} := by
  intro f
  have hlim := strictCut_restrictions_tendsto f
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [] with n
  let E := {x | 1 / ((n : ℝ) + 1) < |f.1 x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const f.1.measurable.abs
  let I : WeightedDefect.ExponentInterval := ⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩
  have hp : ∀ᵐ x ∂μ, p x ∈ Icc I.lower I.upper :=
    Eventually.of_forall fun x => ⟨p.lower_le x, p.le_upper x⟩
  have hfin : μ E < ∞ := measure_strictCut_lt_top I hp f (by positivity)
  obtain ⟨u, hu, hconv⟩ := exists_simple_approximation_on_event f hE hfin
  exact isClosed_closure.mem_of_tendsto hconv <|
    Eventually.of_forall fun k => subset_closure (hu k)

end

end NakanoLattices
