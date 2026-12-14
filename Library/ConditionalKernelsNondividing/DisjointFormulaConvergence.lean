import ConditionalKernelsNondividing.DisjointTermRealizers
import ConditionalKernelsNondividing.QuantifierFreeConvergence

/-!
Rational modular comparison of two positive disjoint generators implies
convergence of every actual many-ball quantifier-free formula on their
rational coefficient assignments. The assignment ball bounds are explicit.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal Topology

/-- Convergence of all rational two-generator modular combinations gives
the entire actual quantifier-free diagram on rational coefficient
assignments. This uses the original normalized norm, modular and distance
atoms and continuous connectives, without QE or stability assumptions. -/
theorem tendsto_quantifierFree_of_disjoint_rat_assignments
    {Ω Y κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {n : ℕ}
    {Γ : Context (nakanoSignature parameters) n} {l : Filter κ}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (y : κ → Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (u v : p.Space μ) (U V : κ → q.Space ν)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hdis : |u| ⊓ |v| = 0)
    (hU : ∀ k, 0 ≤ U k) (hV : ∀ k, 0 ≤ V k)
    (hDis : ∀ k, |U k| ⊓ |V k| = 0)
    (c d : Fin n → ℚ)
    (hx : ∀ i, (x i).1 = (c i : ℝ) • u + (d i : ℝ) • v)
    (hy : ∀ k i, (y k i).1 = (c i : ℝ) • U k + (d i : ℝ) • V k)
    (hmod : ∀ a b : ℚ,
      Tendsto (fun k => q.realModular ν ((a : ℝ) • U k + (b : ℝ) • V k)) l
        (𝓝 (p.realModular μ ((a : ℝ) • u + (b : ℝ) • v))))
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    Tendsto (fun k => φ.realize
      (standardNakanoStructure parameters q ν hq).toPrestructure (y k)) l
      (𝓝 (φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x)) := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let N := (standardNakanoStructure parameters q ν hq).toPrestructure
  have hnorm (a b : ℚ) :
      Tendsto (fun k => ‖(a : ℝ) • U k + (b : ℝ) • V k‖) l
        (𝓝 ‖(a : ℝ) • u + (b : ℝ) • v‖) := by
    apply tendsto_norm_of_rat_scaled_modulars_tendsto
    intro r _
    simpa only [Rat.cast_mul, mul_smul, smul_add] using hmod (r * a) (r * b)
  have hxterm {r} (t : Term (nakanoSignature parameters) Γ r) :
      (t.realize M x).1 =
        (rationalTermRealizer t c : ℝ) • u + (rationalTermRealizer t d : ℝ) • v :=
    realize_term_of_disjoint_rat_assignments hp x u v hu hv hdis c d hx t
  have hyterm {r} (t : Term (nakanoSignature parameters) Γ r) (k : κ) :
      (t.realize N (y k)).1 =
        (rationalTermRealizer t c : ℝ) • U k + (rationalTermRealizer t d : ℝ) • V k :=
    realize_term_of_disjoint_rat_assignments hq (y k) (U k) (V k)
      (hU k) (hV k) (hDis k) c d (hy k) t
  have htmod {r} (t : Term (nakanoSignature parameters) Γ r) :
      Tendsto (fun k => q.realModular ν (t.realize N (y k)).1) l
        (𝓝 (p.realModular μ (t.realize M x).1)) := by
    simp_rw [hxterm, hyterm]
    exact hmod (rationalTermRealizer t c) (rationalTermRealizer t d)
  have htnorm {r} (t : Term (nakanoSignature parameters) Γ r) :
      Tendsto (fun k => ‖(t.realize N (y k)).1‖) l
        (𝓝 ‖(t.realize M x).1‖) := by
    simp_rw [hxterm, hyterm]
    exact hnorm (rationalTermRealizer t c) (rationalTermRealizer t d)
  have hxsub {r} (s t : Term (nakanoSignature parameters) Γ r) :
      (s.realize M x).1 - (t.realize M x).1 =
        ((rationalTermRealizer s c - rationalTermRealizer t c : ℚ) : ℝ) • u +
          ((rationalTermRealizer s d - rationalTermRealizer t d : ℚ) : ℝ) • v :=
    realize_terms_sub_of_disjoint_rat_assignments hp x u v hu hv hdis c d hx s t
  have hysub {r} (s t : Term (nakanoSignature parameters) Γ r) (k : κ) :
      (s.realize N (y k)).1 - (t.realize N (y k)).1 =
        ((rationalTermRealizer s c - rationalTermRealizer t c : ℚ) : ℝ) • U k +
          ((rationalTermRealizer s d - rationalTermRealizer t d : ℚ) : ℝ) • V k :=
    realize_terms_sub_of_disjoint_rat_assignments hq (y k) (U k) (V k)
      (hU k) (hV k) (hDis k) c d (hy k) s t
  have hdiff {r} (s t : Term (nakanoSignature parameters) Γ r) :
      Tendsto (fun k => ‖(s.realize N (y k)).1 - (t.realize N (y k)).1‖) l
        (𝓝 ‖(s.realize M x).1 - (t.realize M x).1‖) := by
    simp_rw [hxsub, hysub]
    exact hnorm (rationalTermRealizer s c - rationalTermRealizer t c)
      (rationalTermRealizer s d - rationalTermRealizer t d)
  apply tendsto_realize_of_atomic_tendsto (M := M) (N := N) x y ?_ ?_ hφ
  · intro r s t
    rw [tendsto_subtype_rng]
    simp only [normalizedDistance_coe, NNReal.coe_div, coe_nndist]
    change Tendsto (fun k => dist (s.realize N (y k)).1 (t.realize N (y k)).1 /
      ((nakanoSignature parameters).metricBound r : ℝ)) l
      (𝓝 (dist (s.realize M x).1 (t.realize M x).1 /
        ((nakanoSignature parameters).metricBound r : ℝ)))
    simpa only [dist_eq_norm] using
      (hdiff s t).div_const ((nakanoSignature parameters).metricBound r : ℝ)
  · intro k Δ symbol args
    change (Fin k → BallRadius) at Δ
    change NakanoPredicate Δ at symbol
    cases symbol with
    | norm r =>
        rw [tendsto_subtype_rng]
        change Tendsto (fun k => ‖((args 0).realize N (y k)).1‖ / ((r : ℕ) : ℝ)) l
          (𝓝 (‖((args 0).realize M x).1‖ / ((r : ℕ) : ℝ)))
        exact (htnorm (args 0)).div_const _
    | modular r =>
        rw [tendsto_subtype_rng]
        change Tendsto (fun k => q.realModular ν ((args 0).realize N (y k)).1 /
          (modularBound parameters r : ℝ)) l
          (𝓝 (p.realModular μ ((args 0).realize M x).1 / (modularBound parameters r : ℝ)))
        exact (htmod (args 0)).div_const _

end ConditionalKernelsNondividing
