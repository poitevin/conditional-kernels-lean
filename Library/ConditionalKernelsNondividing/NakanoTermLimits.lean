import ConditionalKernelsNondividing.QuantifierFreeTermLimits
import ConditionalKernelsNondividing.QuantifierFreeModularLaws
import Nakano.Analysis.LuxemburgComplete

/-! Corresponding Nakano term values preserve the ambient metric even
when their syntactic output balls differ or vary along a sequence. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped Topology

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {m : ℕ} {Γ : Context (nakanoSignature parameters) m}

theorem dist_ambient_termValues_eq_of_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)
    {r s : BallRadius} (t : Term (nakanoSignature parameters) Γ r)
    (u : Term (nakanoSignature parameters) Γ s) :
    dist (t.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1
        (u.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1 =
      dist (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1
        (u.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1 := by
  let t' : Term (nakanoSignature parameters) Γ (r + s) :=
    .func (.inclusion (show r ≤ r + s from Nat.le_add_right r.val s.val)) (fun _ => t)
  let u' : Term (nakanoSignature parameters) Γ (r + s) :=
    .func (.inclusion (show s ≤ r + s from Nat.le_add_left s.val r.val)) (fun _ => u)
  have h := dist_terms_eq_of_quantifierFree_eq
    (M := (standardNakanoStructure parameters p μ hp).toPrestructure)
    (N := (standardNakanoStructure parameters q ν hq).toPrestructure) a b hbase t' u'
  exact h

theorem norm_ambient_termValue_eq_of_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    ‖(t.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1‖ =
      ‖(t.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1‖ :=
  (norm_eq_of_map_modularMeasure_exponent_eq
    (modularExponentLaw_eq_of_quantifierFree_eq hp hq a b hbase t)).symm

/-- A source norm limit of terms with varying output balls has a
corresponding target norm limit with the same norm. -/
theorem exists_ambient_term_limit_of_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)
    (R : ℕ → BallRadius) (t : ∀ n, Term (nakanoSignature parameters) Γ (R n))
    (z : p.Space μ)
    (hz : Tendsto (fun n =>
      (t n |>.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1)
        atTop (𝓝 z)) :
    ∃ z' : q.Space ν,
      Tendsto (fun n =>
        (t n |>.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1)
          atTop (𝓝 z') ∧ ‖z'‖ = ‖z‖ := by
  have hM := hz.cauchySeq
  have hN : CauchySeq (fun n =>
      (t n |>.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp hM ε hε
    exact ⟨n, fun i hi j hj => by
      rw [dist_ambient_termValues_eq_of_quantifierFree_eq hp hq a b hbase]
      exact hn i hi j hj⟩
  obtain ⟨z', hz'⟩ := cauchySeq_tendsto_of_complete hN
  refine ⟨z', hz', ?_⟩
  exact tendsto_nhds_unique hz'.norm
    (hz.norm.congr' (Eventually.of_forall fun n =>
      (norm_ambient_termValue_eq_of_quantifierFree_eq hp hq a b hbase (t n)).symm))

/-- The correspondence of ambient term limits is isometric and hence
independent of the chosen approximating term sequences. -/
theorem dist_ambient_term_limits_eq_of_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hbase : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)
    (R S : ℕ → BallRadius)
    (t : ∀ n, Term (nakanoSignature parameters) Γ (R n))
    (u : ∀ n, Term (nakanoSignature parameters) Γ (S n))
    {z w : p.Space μ} {z' w' : q.Space ν}
    (ht : Tendsto (fun n =>
      (t n |>.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1)
        atTop (𝓝 z))
    (hu : Tendsto (fun n =>
      (u n |>.realize (standardNakanoStructure parameters p μ hp).toPrestructure a).1)
        atTop (𝓝 w))
    (ht' : Tendsto (fun n =>
      (t n |>.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1)
        atTop (𝓝 z'))
    (hu' : Tendsto (fun n =>
      (u n |>.realize (standardNakanoStructure parameters q ν hq).toPrestructure b).1)
        atTop (𝓝 w')) : dist z' w' = dist z w := by
  exact tendsto_nhds_unique (ht'.dist hu')
    ((ht.dist hu).congr' (Eventually.of_forall fun n =>
      (dist_ambient_termValues_eq_of_quantifierFree_eq hp hq a b hbase (t n) (u n)).symm))

end ConditionalKernelsNondividing
