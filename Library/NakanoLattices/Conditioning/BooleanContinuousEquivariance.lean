import NakanoLattices.Conditioning.BooleanOrbitLaw
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Recovering equivariance on Boolean events from continuous value tests. -/

namespace NakanoLattices.BooleanMeasureAction

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

variable {C G X : Type*} [CompleteBooleanAlgebra C] [Group G] [MeasurableSpace G]
  [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [MeasurableSMul G X]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval[" β "," f "," hf "]" => IntrinsicRealScalar.toRational (coordinateScalar β joinLUB f hf)

/-- Equivariance of continuous scalar tests detects equivariance of original Borel events. -/
theorem coordinateEquivariant_of_continuous_tests
    {m : BooleanSigmaMeasureData C joinSeq} (act : BooleanMeasureAction G C m)
    (hm : m.mass ⊤ ≠ ∞) (β : SigmaBooleanEvaluation X C joinSeq)
    (h : ∀ (g : G) (f : C(X, ℝ)),
      intrinsicScalarOrderIsoOfBooleanIso (act.event g) eval[β,f,(f.continuous.measurable)] =
        eval[β,(fun x => f (g⁻¹ • x)),(f.continuous.measurable.comp (measurable_const_smul g⁻¹))]) :
    act.CoordinateEquivariant β := by
  intro g D hD
  let e := act.event g
  let γ := β.map joinSeq joinLUB joinLUB (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e)
  let δ := β.comap (fun x : X => g⁻¹ • x) (measurable_const_smul g⁻¹)
  have hlaw (a : C) : coordinateEventDistribution γ m a = coordinateEventDistribution δ m a := by
    letI := isFiniteMeasure_coordinateEventDistribution γ m hm a
    letI := isFiniteMeasure_coordinateEventDistribution δ m hm a
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let hf : Measurable (f : X → ℝ) := f.continuous.measurable
    have hiγ : Integrable f (coordinateEventDistribution γ m a) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hiδ : Integrable f (coordinateEventDistribution δ m a) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    rw [← booleanSignedEventIntegral_coordinate γ m a f hf hiγ,
      ← booleanSignedEventIntegral_coordinate δ m a f hf hiδ]
    congr 1
    apply IntrinsicRationalScalar.ext
    intro q
    exact congrArg (fun s : IntrinsicRationalScalar C ⊥ ⊤ => s.cut q) (h g f.toContinuousMap)
  let b := γ.value D hD
  let d := δ.value D hD
  have ht (a : C) : m.mass (a ⊓ b) = m.mass (a ⊓ d) := by
    have he := congrArg (fun μ : Measure X => μ D) (hlaw a)
    change coordinateEventDistribution γ m a D = coordinateEventDistribution δ m a D at he
    rwa [coordinateEventDistribution_apply γ m a hD, coordinateEventDistribution_apply δ m a hD] at he
  change b = d
  have le_of_tests (u v : C) (hv : ∀ a, m.mass (a ⊓ u) = m.mass (a ⊓ v)) : u ≤ v := by
    have h := hv (u ⊓ vᶜ)
    rw [inf_eq_left.mpr inf_le_left, inf_assoc u, compl_inf_eq_bot, inf_bot_eq,
      (m.mass_eq_zero_iff ⊥).mpr rfl] at h
    exact disjoint_compl_right_iff.mp (disjoint_iff.mpr ((m.mass_eq_zero_iff _).mp h))
  exact le_antisymm (le_of_tests b d ht) (le_of_tests d b fun a => (ht a).symm)

end
end NakanoLattices.BooleanMeasureAction
