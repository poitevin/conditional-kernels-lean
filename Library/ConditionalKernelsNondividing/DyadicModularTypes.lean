import ConditionalKernelsNondividing.DyadicTermApproximation
import ConditionalKernelsNondividing.NormModularContinuity
import ConditionalKernelsNondividing.ModularExponentLaw
import ConditionalKernelsNondividing.FiniteDisjointQuantifierFree
import ConditionalKernelsNondividing.ScheduledQuantifierElimination
import ConditionalKernelsNondividing.TypeComparison

/-! Signed-dyadic term modulars determine complete types in the ACTUAL
rational many-ball language. The coefficient approximation and all ball
and predicate normalizations are retained. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open BanachLatticeTheory.ClosedBallModel (scalarRadius scalarRadius_bound)
open scoped ENNReal Topology

noncomputable section

universe v w z

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters}
  (hp : parameters.Compatible p)

local notation "M" => Structure.toPrestructure (standardNakanoStructure parameters p μ hp)

section QuantifierFree

variable {Y : Type w} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
  (hq : parameters.Compatible q)

local notation "N" => Structure.toPrestructure (standardNakanoStructure parameters q ν hq)

/-- Equality on the signed-dyadic fragment extends to every actual
rational term, by same-ball approximation and actual modular continuity. -/
theorem modular_term_eq_of_dyadic_term_modulars
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (a : (M).Assignment Γ) (b : (N).Assignment Γ)
    (hdyadic : ∀ {r} (t : Term (nakanoSignature parameters) Γ r), IsDyadicTerm t →
      p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1 := by
  have hlimM := ((continuous_realModular_closedBall hp r).tendsto (t.realize M a)).comp
    (tendsto_subtype_rng.mpr (tendsto_dyadicTermApprox hp a t))
  have hlimN := ((continuous_realModular_closedBall hq r).tendsto (t.realize N b)).comp
    (tendsto_subtype_rng.mpr (tendsto_dyadicTermApprox hq b t))
  have heq : ∀ j, p.realModular μ ((dyadicTermApprox t j).realize M a).1 =
      q.realModular ν ((dyadicTermApprox t j).realize N b).1 := fun j =>
    congrArg ENNReal.toReal (hdyadic _ (isDyadicTerm_dyadicTermApprox t j))
  have hreal := tendsto_nhds_unique (hlimM.congr' (Eventually.of_forall heq)) hlimN
  exact (ENNReal.toReal_eq_toReal_iff'
    (t.realize M a).1.property.ne (t.realize N b).1.property.ne).mp hreal

private def modularDifferenceTerm {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    {r : BallRadius} (s t : Term (nakanoSignature parameters) Γ r) :
    Term (nakanoSignature parameters) Γ (r + r) :=
  let neg : Term (nakanoSignature parameters) Γ r :=
    .func (.smul (-1) r r (by
      have h : (-1 : ℚ).nnabs = 1 := by
        apply Subtype.ext
        norm_num [Rat.coe_nnabs]
      simp [h])) (fun _ => t)
  .func (.add r) (Fin.cons s (Fin.cons neg nofun))

private theorem modularDifferenceTerm_value {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (a : (M).Assignment Γ) {r : BallRadius} (s t : Term (nakanoSignature parameters) Γ r) :
    ((modularDifferenceTerm s t).realize M a).1 = (s.realize M a).1 - (t.realize M a).1 := by
  change _ + ((-1 : ℚ) : ℝ) • _ = _
  simp only [Rat.cast_neg, Rat.cast_one, neg_one_smul, sub_eq_add_neg, Fin.cons_zero]
  rfl

/-- Dyadic-fragment input modulars give every norm, distance and modular
atom of the original rational language, hence its complete qf diagram. -/
theorem quantifierFree_eq_of_dyadic_term_modulars
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (a : (M).Assignment Γ) (b : (N).Assignment Γ)
    (hdyadic : ∀ {r} (t : Term (nakanoSignature parameters) Γ r), IsDyadicTerm t →
      p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize N b = φ.realize M a := by
  have hterm {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
      p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1 :=
    modular_term_eq_of_dyadic_term_modulars hp hq a b hdyadic t
  have hscale {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) (c : ℚ) :
      p.modular μ ((c : ℝ) • (t.realize M a).1 : p.Space μ).1 =
        q.modular ν ((c : ℝ) • (t.realize N b).1 : q.Space ν).1 :=
    hterm (.func (.smul c r (scalarRadius c r) (scalarRadius_bound c r)) (fun _ => t))
  have hnorm {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
      ‖(t.realize M a).1‖ = ‖(t.realize N b).1‖ :=
    norm_eq_of_map_modularMeasure_exponent_eq
      (map_modularMeasure_exponent_eq_of_rat_smul_modular_eq (fun c _ => hscale t c))
  apply realize_eq_of_atomic_eq_between a b ?_ ?_ hφ
  · intro r s t
    apply (normalizedDistance_eq_iff_nndist_eq N M r _ _ _ _).mpr
    apply NNReal.coe_injective
    change dist (s.realize N b).1 (t.realize N b).1 = dist (s.realize M a).1 (t.realize M a).1
    simp only [dist_eq_norm]
    have hn := hnorm (modularDifferenceTerm s t)
    rw [modularDifferenceTerm_value hp a, modularDifferenceTerm_value hq b] at hn
    exact hn.symm
  · intro k Δ symbol args
    change NakanoPredicate Δ at symbol
    cases symbol with
    | norm r =>
      apply Subtype.ext
      exact congrArg (fun x : ℝ => x / (r : ℕ)) (hnorm (args 0)).symm
    | modular r =>
      apply Subtype.ext
      exact congrArg (fun x : ℝ≥0∞ => x.toReal / (modularBound parameters r : ℝ))
        (hterm (args 0)).symm

end QuantifierFree

variable {Y : Type v} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
  (hq : parameters.Compatible q)

local notation "N" => Structure.toPrestructure (standardNakanoStructure parameters q ν hq)

/-- The manuscript's dyadic-only modular premise determines complete
parameterized types over arbitrary names. QE is derived from modelhood
and the scheduled language bound; no size or support condition is used. -/
theorem completeProfile_eq_of_dyadic_term_modulars_of_scheduled
    {interval : WeightedDefect.ExponentInterval}
    (hM : Theory.Models (Axioms2.theory parameters interval) M)
    (hN : Theory.Models (Axioms2.theory parameters interval) N)
    (hbound : (2 : ℝ≥0∞) ^ interval.upper ≤ (parameters.k₀ : ℝ≥0∞))
    {Names : BallRadius → Type z}
    (source : ∀ r, Names r → (M).Carrier r) (target : ∀ r, Names r → (N).Carrier r)
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (a : (M).Assignment Γ) (b : (N).Assignment Γ)
    (hdyadic : ∀ {k : ℕ} {Δ : Context (nakanoSignature parameters) k}
      (vars : ∀ i, TupleVariableSource Γ Names (Δ i)) {r : BallRadius}
      (t : Term (nakanoSignature parameters) Δ r), IsDyadicTerm t →
      p.modular μ (t.realize M (fun i => (vars i).value M source a)).1.1 =
        q.modular ν (t.realize N (fun i => (vars i).value N target b)).1.1) :
    realizedCompleteTypeProfile M source a = realizedCompleteTypeProfile N target b := by
  apply completeProfile_eq_of_quantifierFreeRestriction_eq
    (scheduled_hasUniformQuantifierElimination hbound) hM hN
  funext φ
  exact (quantifierFree_eq_of_dyadic_term_modulars hp hq
    (φ.1.assignment M source a) (φ.1.assignment N target b) (hdyadic φ.1.source) φ.2).symm

end
end ConditionalKernelsNondividing
