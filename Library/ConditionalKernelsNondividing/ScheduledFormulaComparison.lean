import ConditionalKernelsNondividing.SaturatedNakanoPresentation
import ConditionalKernelsNondividing.SaturatedFormulaComparison

/-! Qf-equal tuples in any two models of the scheduled Nakano theory
have equal values on every actual formula. Elementary completion and
saturated canonical presentations remove source completeness, separation,
saturation and geometric-presentation assumptions. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

/-- Actual qf diagrams determine full formula diagrams on all prestructure
models of the scheduled theory, under its language normalization bound. -/
theorem nakano_realize_eq_of_quantifierFree_eq_of_models
    {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
    {M N : Prestructure.{0, 0, 0, v} (nakanoSignature parameters)}
    (hM : Theory.Models (Axioms2.theory parameters interval) M)
    (hN : Theory.Models (Axioms2.theory parameters interval) N)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    {m : ℕ} {Γ : Context (nakanoSignature parameters) m}
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ ψ : Formula (nakanoSignature parameters) Γ, ψ.IsQuantifierFree →
      ψ.realize N b = ψ.realize M a)
    (φ : Formula (nakanoSignature parameters) Γ) :
    φ.realize N b = φ.realize M a := by
  let κ : Cardinal.{v} := Order.succ Cardinal.aleph0
  have hκ : Cardinal.aleph0 < κ := Order.lt_succ _
  obtain ⟨Ω, mΩ, μ, p, Dμ, hp, hμ, hip, hep, eM, hMsat⟩ :=
    exists_elementaryEmbedding_into_saturated_nakano M hM hbound κ hκ
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨Y, mY, ν, q, Dν, hq, hν, hiq, heq, eN, hNsat⟩ :=
    exists_elementaryEmbedding_into_saturated_nakano N hN hbound κ hκ
  letI : MeasurableSpace Y := mY
  have hpsupport : ∀ᵐ ω ∂μ, p ω ∈ closure (Icc interval.lower interval.upper) :=
    Eventually.of_forall fun ω => subset_closure
      ⟨hip.1.trans (p.lower_le ω), (p.le_upper ω).trans hip.2⟩
  have hqsupport : ∀ᵐ ω ∂ν, q ω ∈ closure (Icc interval.lower interval.upper) :=
    Eventually.of_forall fun ω => subset_closure
      ⟨hiq.1.trans (q.lower_le ω), (q.le_upper ω).trans hiq.2⟩
  have hcopy (ψ : Formula (nakanoSignature parameters) Γ) (hψ : ψ.IsQuantifierFree) :
      ψ.realize (standardNakanoStructure parameters q ν hq).toPrestructure (eN.mapAssignment b) =
        ψ.realize (standardNakanoStructure parameters p μ hp).toPrestructure (eM.mapAssignment a) := by
    rw [← eN.map_formula ψ b, ← eM.map_formula ψ a]
    exact hbase ψ hψ
  calc
    φ.realize N b = φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
        (eN.mapAssignment b) := eN.map_formula φ b
    _ = φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure
        (eM.mapAssignment a) :=
      realize_eq_of_quantifierFree_eq_of_saturated_nakano hp hq Dμ Dν hμ hν hep heq
        hpsupport hqsupport hMsat hNsat hκ.le hκ.le (eM.mapAssignment a) (eN.mapAssignment b) hcopy φ
    _ = φ.realize M a := (eM.map_formula φ a).symm

end
end ConditionalKernelsNondividing
