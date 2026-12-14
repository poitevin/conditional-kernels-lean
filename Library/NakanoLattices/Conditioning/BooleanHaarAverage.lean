import NakanoLattices.Conditioning.BooleanL1Orbit
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Haar averaging is conditional expectation on the original fixed-event algebra. -/

namespace NakanoLattices.BooleanMeasureAction

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

variable {C G : Type*} [CompleteBooleanAlgebra C] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "constS" => booleanScalarConst joinSeq joinLUB

private def compactGroupUnit (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    PositiveCompacts G :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- The regular Haar measure normalized by the mass of the whole group. -/
def compactGroupHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure (compactGroupUnit G)

instance : IsProbabilityMeasure (compactGroupHaar G) :=
  ⟨Measure.haarMeasure_self (K₀ := compactGroupUnit G)⟩

instance : (compactGroupHaar G).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure (compactGroupUnit G)

local notation "ρ" => compactGroupHaar G
local notation "fixed[" a "]" => booleanFixedAlgebra (BooleanMeasureAction.event a)

/-- The original L¹-valued Haar mean. -/
def haarAverage {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (f : BooleanL1 m) : BooleanL1 m :=
  ∫ g, act.vector g f ∂ρ

theorem haarOrbit_integrable {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (h : act.ContinuousOnEvents hm) (f : BooleanL1 m) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f.scalar) :
    Integrable (fun g => act.vector g f) ρ := by
  have hc := act.continuous_bounded_orbit hm h f M hf
  simpa only [integrableOn_univ] using hc.continuousOn.integrableOn_compact'
    (μ := ρ) isCompact_univ MeasurableSet.univ

/-- Proposition 6.19. The Haar average of a bounded original L¹ scalar is
its conditional expectation over the fixed events. -/
theorem haarAverage_eq_conditionalExpectation {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (h : act.ContinuousOnEvents hm) (f : BooleanL1 m) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f.scalar) :
    (act.haarAverage f).scalar = booleanConditionalExpectation m hm (fixed[act])
      (booleanFixedAlgebra_countableSupClosed act.event) f.scalar M hf := by
  let u := act.haarAverage f
  have hi := act.haarOrbit_integrable hm h f M hf
  have hfix (g : G) : act.vector g u = u := by
    change act.vector g (∫ k, act.vector k f ∂ρ) = ∫ k, act.vector k f ∂ρ
    rw [← (act.vector g).integral_comp_comm]
    simpa only [← act.vector_mul] using
      (integral_mul_left_eq_self (μ := ρ) (fun k => act.vector k f) g)
  have hcuts (q : ℚ) : u.scalar.cut q ∈ fixed[act] := by
    intro g
    have he := congrArg (fun v : BooleanL1 m => v.scalar.cut q) (hfix g)
    simpa only [vector, booleanL1Map_cut] using he
  let β := booleanScalarEvaluation joinSeq joinLUB f.scalar
  letI : IsFiniteMeasure (coordinateDistribution β joinLUB m) :=
    ⟨by rw [coordinateDistribution_univ]; exact hm.lt_top⟩
  let lo : BooleanL1 m :=
    booleanL1Coordinate m β (fun _ => -(M : ℝ)) measurable_const (integrable_const _)
  let hi' : BooleanL1 m :=
    booleanL1Coordinate m β (fun _ => (M : ℝ)) measurable_const (integrable_const _)
  have hlo : lo.scalar = constS (-(M : ℝ)) :=
    (booleanScalarConst_coordinate joinSeq joinLUB β _).symm
  have hhi : hi'.scalar = constS (M : ℝ) :=
    (booleanScalarConst_coordinate joinSeq joinLUB β _).symm
  have hinterval : u ∈ Icc lo hi' := (convex_Icc lo hi').integral_mem isClosed_Icc
    (Filter.Eventually.of_forall fun g => by
      have hg := booleanL1Map_bounded m (act.event g) (act.mass_event g) f hf
      exact ⟨BooleanNakanoSpace.scalar_le_iff.mp (hlo.symm ▸ hg.1),
        BooleanNakanoSpace.scalar_le_iff.mp (hhi.symm ▸ hg.2)⟩) hi
  have hu : BooleanScalarBoundedBy M u.scalar := by
    change constS (-(M : ℝ)) ≤ u.scalar ∧ u.scalar ≤ constS (M : ℝ)
    rw [← hlo, ← hhi]
    exact ⟨BooleanNakanoSpace.scalar_le_iff.mpr hinterval.1,
      BooleanNakanoSpace.scalar_le_iff.mpr hinterval.2⟩
  have htests (a : C) (ha : a ∈ fixed[act]) : booleanSignedEventIntegral m u.scalar a =
      booleanSignedEventIntegral m f.scalar a := by
    rw [← booleanL1_eventTest_apply, ← booleanL1_eventTest_apply]
    change booleanL1_eventTest m a (∫ g, act.vector g f ∂ρ) = _
    rw [← (booleanL1_eventTest m a).integral_comp_comm hi]
    simp only [act.vector_eventTest_of_fixed ha, integral_const, probReal_univ, one_smul]
  obtain ⟨hb, hs⟩ := booleanConditionalExpectation_spec m hm (fixed[act])
    (booleanFixedAlgebra_countableSupClosed act.event) f.scalar M hf
  exact booleanConditionalExpectation_unique m hm hu hb ⟨hcuts, htests⟩ hs

/-- Among bounded original scalars, being unchanged by the Haar mean is
equivalent to fixedness under each element of the action. -/
theorem haarAverage_eq_self_iff {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (hm : m.mass ⊤ ≠ ∞)
    (h : act.ContinuousOnEvents hm) (f : BooleanL1 m) (M : ℝ≥0)
    (hf : BooleanScalarBoundedBy M f.scalar) :
    act.haarAverage f = f ↔
      (∀ g, intrinsicScalarOrderIsoOfBooleanIso (act.event g) f.scalar = f.scalar) := by
  rw [← booleanConditionalExpectation_fixedAlgebra_eq_iff act.event m hm f.scalar M hf,
    ← act.haarAverage_eq_conditionalExpectation hm h f M hf]
  exact ⟨congrArg BooleanNakanoSpace.scalar, BooleanNakanoSpace.ext⟩

end
end NakanoLattices.BooleanMeasureAction
