import ConditionalKernelsNondividing.FiniteDisjointTermRealizers
import ConditionalKernelsNondividing.FiniteDisjointModularLaws
import ContinuousLogic.Types.QuantifierFree

/-!
Finite positive disjoint families with the same coordinatewise weighted
exponent laws have identical actual qf diagrams on rational coefficient
assignments, including all original ball and predicate normalizations.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

universe u v w x y

/-- Atomic agreement across two structures implies agreement of all
quantifier-free formulas, with their actual semantic connectives. -/
theorem realize_eq_of_atomic_eq_between
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} {n : ℕ} {Γ : Context L n}
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hd : ∀ {r} (s t : Term L Γ r),
      normalizedDistance N r (s.realize N b) (t.realize N b) =
        normalizedDistance M r (s.realize M a) (t.realize M a))
    (hp : ∀ {k Δ} (symbol : L.Predicate (arity := k) Δ) (args : ∀ i, Term L Γ (Δ i)),
      N.predicateInterpretation symbol (fun i => (args i).realize N b) =
        M.predicateInterpretation symbol (fun i => (args i).realize M a))
    {φ : Formula L Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize N b = φ.realize M a := by
  induction hφ with
  | distance s t => exact hd s t
  | predicate symbol args => exact hp symbol args
  | constant => rfl
  | connective gate _ _ ih => exact congrArg gate (funext ih)

/-- Coordinate exponent laws classify the actual qf diagram on rational
combinations of finite positive disjoint generators. No model-theoretic
QE, stability, saturation or homogeneity is used. -/
theorem quantifierFree_eq_of_finite_disjoint_exponentLaws
    {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype ι]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {n : ℕ}
    {Γ : Context (nakanoSignature parameters) n}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hfpos : ∀ j, 0 ≤ f j) (hgpos : ∀ j, 0 ≤ g j)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℚ)
    (ha : ∀ i, (a i).1 = ∑ j, (c j i : ℝ) • f j)
    (hb : ∀ i, (b i).1 = ∑ j, (c j i : ℝ) • g j)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let N := (standardNakanoStructure parameters q ν hq).toPrestructure
  have htmod {r} (t : Term (nakanoSignature parameters) Γ r) :
      p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1 := by
    rw [realize_term_of_finite_disjoint_rat_assignments hp a f hfpos hf c ha t,
      realize_term_of_finite_disjoint_rat_assignments hq b g hgpos hg c hb t]
    exact modular_eq_of_finite_disjoint_exponentLaws hf hg hlaw
      (fun j => (rationalTermRealizer t (c j) : ℝ))
  have htnorm {r} (t : Term (nakanoSignature parameters) Γ r) :
      ‖(t.realize M a).1‖ = ‖(t.realize N b).1‖ := by
    rw [realize_term_of_finite_disjoint_rat_assignments hp a f hfpos hf c ha t,
      realize_term_of_finite_disjoint_rat_assignments hq b g hgpos hg c hb t]
    exact norm_eq_of_finite_disjoint_exponentLaws hf hg hlaw
      (fun j => (rationalTermRealizer t (c j) : ℝ))
  have hdiff {r} (s t : Term (nakanoSignature parameters) Γ r) :
      ‖(s.realize M a).1 - (t.realize M a).1‖ =
        ‖(s.realize N b).1 - (t.realize N b).1‖ := by
    rw [realize_terms_sub_of_finite_disjoint_rat_assignments hp a f hfpos hf c ha s t,
      realize_terms_sub_of_finite_disjoint_rat_assignments hq b g hgpos hg c hb s t]
    exact norm_eq_of_finite_disjoint_exponentLaws hf hg hlaw
      (fun j => (rationalTermRealizer s (c j) - rationalTermRealizer t (c j) : ℚ))
  apply realize_eq_of_atomic_eq_between (M := M) (N := N) a b ?_ ?_ hφ
  · intro r s t
    apply (normalizedDistance_eq_iff_nndist_eq N M r _ _ _ _).mpr
    apply NNReal.coe_injective
    change dist (s.realize N b).1 (t.realize N b).1 =
      dist (s.realize M a).1 (t.realize M a).1
    simp only [dist_eq_norm]
    exact (hdiff s t).symm
  · intro k Δ symbol args
    change (Fin k → BallRadius) at Δ
    change NakanoPredicate Δ at symbol
    cases symbol with
    | norm r =>
        apply Subtype.ext
        exact congrArg (fun z : ℝ => z / ((r : ℕ) : ℝ)) (htnorm (args 0)).symm
    | modular r =>
        apply Subtype.ext
        exact congrArg (fun z : ℝ≥0∞ => z.toReal / (modularBound parameters r : ℝ))
          (htmod (args 0)).symm

end ConditionalKernelsNondividing
