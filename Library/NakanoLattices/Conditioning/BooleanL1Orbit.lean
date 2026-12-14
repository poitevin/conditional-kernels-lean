import NakanoLattices.Conditioning.BooleanL1Action
import NakanoLattices.MeasureAlgebras.IntrinsicMeasureMetric
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuity of bounded Boolean L¹ orbits from continuity on events. -/

namespace NakanoLattices.BooleanMeasureAction

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C] {G : Type*} [Group G] [TopologicalSpace G]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup

/-- Continuity of an action at each event for the original measure metric. -/
def ContinuousOnEvents {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞) : Prop :=
  letI := intrinsicMeasureMetric m hm
  ∀ a : C, Continuous (fun g : G => act.event g a)

theorem continuous_indicator_orbit {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (h : act.ContinuousOnEvents hm) (a : C) :
    Continuous (fun g : G => act.vector g (booleanL1Indicator m hm a)) := by
  letI := intrinsicMeasureMetric m hm
  have hi : Isometry (booleanL1Indicator m hm) :=
    Isometry.of_dist_eq (booleanL1Indicator_dist m hm)
  simpa only [Function.comp_def, vector, booleanL1Map_indicator] using hi.continuous.comp (h a)

private theorem continuous_simple_orbit {Z : Type*} [MeasurableSpace Z]
    {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (h : act.ContinuousOnEvents hm) (β : SigmaBooleanEvaluation Z C joinSeq)
    [IsFiniteMeasure (coordinateDistribution β joinLUB m)] (s : SimpleFunc Z ℝ) :
    Continuous (fun g : G => act.vector g
      (booleanL1Coordinate m β s s.measurable s.integrable_of_isFiniteMeasure)) := by
  induction s using SimpleFunc.induction with
  | @const r A hA =>
    let w : SimpleFunc Z ℝ := SimpleFunc.piecewise A hA (SimpleFunc.const _ r) (SimpleFunc.const _ 0)
    have hs : booleanL1Coordinate m β w w.measurable w.integrable_of_isFiniteMeasure =
        r • booleanL1Indicator m hm (β.value A hA) := by
      apply BooleanNakanoSpace.ext
      rw [booleanL1Coordinate_scalar, BooleanNakanoSpace.scalar_smul, booleanL1Indicator_scalar,
        booleanScalarIndicator_coordinate β A hA, booleanScalarSmul_coordinate]
      congr 2
      funext x
      by_cases hx : x ∈ A <;> simp [w, SimpleFunc.coe_piecewise, hx]
    change Continuous (fun g : G => act.vector g (booleanL1Coordinate m β w w.measurable w.integrable_of_isFiniteMeasure))
    simp only [hs, map_smul]
    exact continuous_const.smul (act.continuous_indicator_orbit hm h (β.value A hA))
  | @add s t hst ihs iht =>
    have he : booleanL1Coordinate m β (s + t) (s + t).measurable (s + t).integrable_of_isFiniteMeasure =
        booleanL1Coordinate m β s s.measurable s.integrable_of_isFiniteMeasure +
          booleanL1Coordinate m β t t.measurable t.integrable_of_isFiniteMeasure := by
      apply BooleanNakanoSpace.ext
      rw [booleanL1Coordinate_scalar, BooleanNakanoSpace.scalar_add,
        booleanL1Coordinate_scalar, booleanL1Coordinate_scalar, booleanScalarAdd_coordinate]
      rfl
    change Continuous (fun g : G => act.vector g
      (booleanL1Coordinate m β (s + t) (s + t).measurable (s + t).integrable_of_isFiniteMeasure))
    simp only [he, map_add]
    exact ihs.add iht

/-- Approximate the bounded scalar by simple tests of its own Borel value.
The approximation is uniform in the acting element for the L¹ metric,
since the action is isometric. -/
theorem continuous_bounded_orbit {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (h : act.ContinuousOnEvents hm)
    (f : BooleanL1 m) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f.scalar) :
    Continuous (fun g : G => act.vector g f) := by
  let β := booleanScalarEvaluation joinSeq joinLUB f.scalar
  let ρ := coordinateDistribution β joinLUB m
  have he : (coordinateScalar β joinLUB id measurable_id).toRational = f.scalar :=
    IntrinsicRationalScalar.ext (booleanScalarEvaluation_cut joinSeq joinLUB f.scalar)
  letI : IsFiniteMeasure ρ := ⟨by
    rw [show ρ univ = m.mass ⊤ from coordinateDistribution_univ β joinLUB m]
    exact hm.lt_top⟩
  have hi : Integrable (id : ℝ → ℝ) ρ := by
    change Integrable id (coordinateDistribution β joinLUB m)
    rw [← coordinateEventDistribution_top m β]
    exact booleanL1_coordinate_integrable m β f id measurable_id he ⊤
  have hM : ∀ᵐ x ∂ρ, |x| ≤ (M : ℝ) := by
    change ∀ᵐ x ∂coordinateDistribution β joinLUB m, |x| ≤ (M : ℝ)
    rw [← coordinateEventDistribution_top m β]
    exact eventCoordinate_ae_abs_le m β ⊤ measurable_id (by rwa [he])
  let I := Icc (-(M : ℝ)) (M : ℝ)
  have hz : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr M.coe_nonneg, M.coe_nonneg⟩
  let s (n : ℕ) : SimpleFunc ℝ ℝ := SimpleFunc.approxOn id measurable_id I 0 hz n
  let w (n : ℕ) : BooleanL1 m :=
    booleanL1Coordinate m β (s n) (s n).measurable (s n).integrable_of_isFiniteMeasure
  have hw (n : ℕ) : Continuous (fun g : G => act.vector g (w n)) :=
    act.continuous_simple_orbit hm h β (s n)
  have hpos (n : ℕ) (x : ℝ) : |s n x| ≤ (M : ℝ) :=
    abs_le.mpr (SimpleFunc.approxOn_mem measurable_id hz n x)
  have hlim : Tendsto (fun n => ∫ x, |s n x - x| ∂ρ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => ∫ x, |s n x - x| ∂ρ) atTop (𝓝 (∫ _, (0 : ℝ) ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * (M : ℝ))
        (fun n => ((s n).measurable.sub measurable_id).abs.aestronglyMeasurable)
        (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [hM] with x hx
        have hx' := norm_sub_le (s n x) x
        simp only [Real.norm_eq_abs, abs_abs] at hx' ⊢
        linarith [hpos n x]
      · filter_upwards [hM] with x hx
        have he' := SimpleFunc.tendsto_approxOn measurable_id hz (subset_closure (abs_le.mp hx))
        have hsub : Tendsto (fun n => s n x - x) atTop (𝓝 (x - x)) :=
          he'.sub tendsto_const_nhds
        simpa only [Function.comp_def, sub_self, abs_zero] using
          (continuous_abs.tendsto (x - x)).comp hsub
    simpa only [integral_zero] using ht
  have hnorm (n : ℕ) : ‖w n - f‖ = ∫ x, |s n x - x| ∂ρ := by
    have hfi : booleanL1Coordinate m β id measurable_id hi = f := BooleanNakanoSpace.ext he
    change ‖booleanL1Coordinate m β (s n) (s n).measurable _ - f‖ = _
    rw [← hfi, booleanL1Coordinate_norm_sub]
    rfl
  have hdist : Tendsto (fun n => dist (w n) f) atTop (𝓝 0) :=
    hlim.congr (fun n => ((dist_eq_norm (w n) f).trans (hnorm n)).symm)
  have hu : TendstoUniformly (fun n g => act.vector g (w n)) (fun g => act.vector g f) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hdist.eventually (gt_mem_nhds hε)] with n hn g
    rw [(act.vector g).isometry.dist_eq, dist_comm]
    exact hn
  exact hu.continuous (Eventually.of_forall hw).frequently

end
end NakanoLattices.BooleanMeasureAction
