import NakanoLattices.MetricImaginaries.ImaginaryLanguageSize
import NakanoLattices.MetricImaginaries.RealizedDistances
import NakanoLattices.Stability.CompactStability

/-! Lemma 11.11 on the original Boolean lattice. The saturation bound
depends only on the real language, and works for all quotient points. -/

namespace NakanoLattices.MetricImaginaries.Approximate

open BooleanNakanoSpace ContinuousLogic ConditionalKernelsNondividing MeasureTheory
  Nakano.ContinuousLogic
open ContinuousLogic.CountableImaginaryFamily (QuotientData)
open ContinuousLogic.CountableDefinableMetricQuotient (Tuple ProfileSpace profileCode)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
universe v w

variable {D : Type v} [CompleteBooleanAlgebra D]
    {μ : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {p : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} {K : CompactNakanoRange}
    (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "U" => originalBallStructure (m := μ) (p := p) L hp
local notation "P" => (U).toPrestructure

/-- No exact representative of the given point in M is required.
The last conjunct spells out the meaning of all the inequalities
in a simultaneous realization of the single global type. -/
theorem original_approximate_representatives
    (hU : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ)
    (hsize : languageBound.{v} (nakanoSignature L) ^ Cardinal.aleph0 < κ)
    {M : Structure.{0,0,0,w} (nakanoSignature L)} (f : ElementaryEmbedding M.toPrestructure P)
    (i : QuotientData M.toPrestructure) (e : ProfileSpace M.toPrestructure i.distance) :
    let k := liftIndex f i
    let a := liftPoint f i e
    ∃ R : Global k, Invariant k R a ∧ (∀ j, Within k R a j) ∧
      ∃ N : Structure.{0,0,0,v} (nakanoSignature L), ∃ g : ElementaryEmbedding P N.toPrestructure,
        ∃ x : ℕ+ → Tuple k.context N.toPrestructure, Realizes k R g x ∧
          ∀ j, dist (profileCode N.toPrestructure (liftIndex g k).distance (x j)) (liftPoint g k a) ≤
            tolerance j := by
  intro k a
  have hsmall := acl_small f i e hsat hκ ((point_bound k a).trans_lt hsize)
  obtain ⟨R, hi, hw⟩ := global_type f i e hsat hhom hκ
    (originalBallStructure_hasStableFormulas hp hU) hsmall
  obtain ⟨N, g, x, hx⟩ := exists_realization k R
  exact ⟨R, hi, hw, N, g, x, hx, fun j => (within_realized_iff k R hx a j).mp (hw j)⟩

end
end NakanoLattices.MetricImaginaries.Approximate
