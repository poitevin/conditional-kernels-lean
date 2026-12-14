import ConditionalKernelsNondividing.QuantifierFreeComponents
import Nakano.ContinuousLogic.BanachLatticeOperations

/-!
Actual quantifier-free equality recovers rational scaled modulars and
the full weighted exponent law of every term value. Literal scalar output
balls and the normalized modular predicates are kept explicit.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open BanachLatticeTheory.ClosedBallModel (scalarRadius scalarRadius_bound)
open scoped ENNReal

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n}

/-- Equality of the actual qf diagrams determines every rational scaled
modular of a term value, including signed and zero scalars. -/
theorem rat_scaled_modular_eq_of_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hxy : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) (c : ℚ) :
    p.modular μ ((c : ℝ) •
      (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 : p.Space μ).1 =
      q.modular ν ((c : ℝ) •
        (t.realize (standardNakanoStructure parameters q ν hq).toPrestructure y).1 : q.Space ν).1 := by
  let m := scalarRadius c r
  let scaled : Term (nakanoSignature parameters) Γ m :=
    .func (.smul c r m (scalarRadius_bound c r)) (fun _ => t)
  let φ : Formula (nakanoSignature parameters) Γ :=
    .predicate (.modular m) (fun _ => scaled)
  have hreal := congrArg (fun z : TruthValue => (z : ℝ)) (hxy φ (.predicate _ _))
  change q.realModular ν ((c : ℝ) •
      (t.realize (standardNakanoStructure parameters q ν hq).toPrestructure y).1) /
        (modularBound parameters m : ℝ) =
    p.realModular μ ((c : ℝ) •
      (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1) /
        (modularBound parameters m : ℝ) at hreal
  have hbound : (modularBound parameters m : ℝ) ≠ 0 := by
    exact_mod_cast (modularBound_pos parameters m).ne'
  exact (ENNReal.toReal_eq_toReal_iff'
    ((c : ℝ) • (t.realize
      (standardNakanoStructure parameters p μ hp).toPrestructure x).1 : p.Space μ).property.ne
    ((c : ℝ) • (t.realize
      (standardNakanoStructure parameters q ν hq).toPrestructure y).1 : q.Space ν).property.ne).mp
    ((div_left_inj' hbound).mp hreal).symm

/-- The qf diagram determines the weighted exponent law of every term
value. The analytic rational-scale criterion supplies the full law. -/
theorem modularExponentLaw_eq_of_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hxy : ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
      φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
        φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    (p.modularMeasure μ
      (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 : Measure Ω).map p =
      (q.modularMeasure ν
        (t.realize (standardNakanoStructure parameters q ν hq).toPrestructure y).1 : Measure Y).map q := by
  apply map_modularMeasure_exponent_eq_of_rat_smul_modular_eq
  intro c _
  exact rat_scaled_modular_eq_of_quantifierFree_eq hp hq x y hxy t c

/-- Exact one-anchor component matching: every measurable component of
a positive source anchor has a measurable component in an atomless
saturated equal-law target, with the same weighted exponent law and the
entire original qf pair diagram. Neither base measure must be finite or
strictly localizable. QE, stability, source saturation and homogeneity
are not assumed. -/
theorem exists_indicatorPart_matching_exponentLaw_of_isSaturated
    {r : BallRadius} {κ : Cardinal.{v}}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ClosedBall (p.Space μ) r) (b : ClosedBall (q.Space ν) r)
    (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hlaw : (p.modularMeasure μ a.1 : Measure Ω).map p =
      (q.modularMeasure ν b.1 : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : Set Y, ∃ ht : MeasurableSet t,
      (p.modularMeasure μ (Exponent.Space.indicatorPart p a.1 s hs) : Measure Ω).map p =
        (q.modularMeasure ν (Exponent.Space.indicatorPart q b.1 t ht) : Measure Y).map q ∧
      ∀ φ : Formula (nakanoSignature parameters) (fun _ : Fin 2 => r),
        φ.IsQuantifierFree →
        φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
            (anchorComponentAssignment b hb ht) =
          φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure
            (anchorComponentAssignment a ha hs) := by
  obtain ⟨t, ht, hqf⟩ := exists_indicatorPart_quantifierFree_eq_of_isSaturated
    hp hq hν hsat hκ a b ha hb hlaw hs
  refine ⟨t, ht, ?_, hqf⟩
  let obj : Term (nakanoSignature parameters) (fun _ : Fin 2 => r) r :=
    .variable (.ofIndex 1)
  have h := modularExponentLaw_eq_of_quantifierFree_eq hp hq
    (anchorComponentAssignment a ha hs) (anchorComponentAssignment b hb ht) hqf obj
  exact h

end ConditionalKernelsNondividing
