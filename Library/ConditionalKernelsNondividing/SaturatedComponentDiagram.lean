import ConditionalKernelsNondividing.ComponentQuantifierFreeApproximation
import ConditionalKernelsNondividing.SaturatedPairLimits

/-!
Exact realization of the anchor/component quantifier-free diagram over
the fixed target anchor. Component identification and exact exponent-law
matching are subsequent analytic consequences, not assumed here.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal Topology

universe u v

/-- An atomless saturated equal-law target realizes the entire actual
quantifier-free diagram of a positive anchor and a chosen source
component, keeping the target anchor fixed in the original ball. No QE,
stability, homogeneity or source saturation is assumed. -/
theorem exists_anchorComponent_quantifierFree_eq_of_isSaturated
    {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {r : BallRadius} {κ : Cardinal.{v}}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ClosedBall (p.Space μ) r) (b : ClosedBall (q.Space ν) r)
    (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hlaw : (p.modularMeasure μ a.1 : Measure Ω).map p =
      (q.modularMeasure ν b.1 : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ c : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters) (fun _ : Fin 2 => r),
        φ.IsQuantifierFree →
        φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure ![b, c] =
          φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure
            (anchorComponentAssignment a ha hs) := by
  obtain ⟨t, ht, _, hseq⟩ := exists_seq_anchorComponent_quantifierFree_tendsto
    hp hq hν a b ha hb hlaw hs
  have hsource : anchorComponentAssignment (parameters := parameters) a ha hs =
      ![a, anchorComponentAssignment (parameters := parameters) a ha hs 1] := by
    funext i
    fin_cases i <;> rfl
  have htarget (k : ℕ) : anchorComponentAssignment (parameters := parameters) b hb (ht k) =
      ![b, anchorComponentAssignment (parameters := parameters) b hb (ht k) 1] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨c, hc⟩ := exists_pair_quantifierFree_limit_of_isSaturated hsat hκ r
    a (anchorComponentAssignment (parameters := parameters) a ha hs 1) b
    (fun k => anchorComponentAssignment (parameters := parameters) b hb (ht k) 1)
    (fun φ hφ => by simpa only [← hsource, ← htarget] using hseq φ hφ)
  refine ⟨c, fun φ hφ => ?_⟩
  simpa only [← hsource] using hc φ hφ

end ConditionalKernelsNondividing
