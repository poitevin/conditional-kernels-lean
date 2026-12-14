import ConditionalKernelsNondividing.ComponentRefinement
import ConditionalKernelsNondividing.QuantifierFreeModularLaws
import ConditionalKernelsNondividing.FiniteDisjointRealCoefficients

/-! Exact extension on independently split finite positive disjoint
generators. The target tuple is constructed in the original balls and
has the entire actual quantifier-free diagram of the source tuple. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

universe u v w

variable {Ω : Type u} {Y : Type v} {ι : Type w}
  [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters}

/-- Independent component choices can be matched simultaneously, with
both the selected and complementary weighted exponent laws exact.
The family need not be finite or disjoint for this selection step. -/
theorem exists_splitDisjointFamily_matching_exponentLaws_of_isSaturated
    {κ : Cardinal.{v}} {ρ : ι → BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    ∃ t : ι → Set Y, ∃ ht : ∀ i, MeasurableSet (t i),
      ∀ j : ι × Fin 2,
        (p.modularMeasure μ (splitDisjointFamily (fun i => (a i).1) s hs j) :
          Measure Ω).map p =
        (q.modularMeasure ν (splitDisjointFamily (fun i => (b i).1) t ht j) :
          Measure Y).map q := by
  classical
  choose t ht hmatch using fun i =>
    exists_indicatorPart_matching_exponentLaw_of_isSaturated
      hp hq hν hsat hκ (a i) (b i) (ha i) (hb i) (hlaw i) (hs i)
  exact ⟨t, ht, splitDisjointFamily_exponentLaws_eq
    (fun i => (a i).1) (fun i => (b i).1) s hs t ht hlaw (fun i => (hmatch i).1)⟩

/-- Finite-generator component extension for arbitrary bounded rational
coefficient tuples in the refined generators. It fixes every original
generator coordinate represented by coefficient one on its two halves.
The result uses target atomlessness and saturation, without QE,
stability, source saturation or homogeneity. -/
theorem exists_finiteComponentExtension_of_isSaturated
    [Fintype ι] {κ : Cardinal.{v}} {ρ : ι → BallRadius}
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hdisja : Pairwise fun i j => |(a i).1| ⊓ |(a j).1| = 0)
    (hdisjb : Pairwise fun i j => |(b i).1| ⊓ |(b j).1| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (c : (ι × Fin 2) → Fin n → ℚ)
    (hx : ∀ i, (x i).1 =
      ∑ j, (c j i : ℝ) • splitDisjointFamily (fun k => (a k).1) s hs j) :
    ∃ t : ι → Set Y, ∃ ht : ∀ i, MeasurableSet (t i),
      ∃ y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ,
        (∀ j : ι × Fin 2,
          (p.modularMeasure μ (splitDisjointFamily (fun i => (a i).1) s hs j) :
            Measure Ω).map p =
          (q.modularMeasure ν (splitDisjointFamily (fun i => (b i).1) t ht j) :
            Measure Y).map q) ∧
        (∀ i, (y i).1 =
          ∑ j, (c j i : ℝ) • splitDisjointFamily (fun k => (b k).1) t ht j) ∧
        ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
          φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
            φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x := by
  classical
  obtain ⟨t, ht, hmatch⟩ := exists_splitDisjointFamily_matching_exponentLaws_of_isSaturated
    hp hq hν hsat hκ a b ha hb hlaw s hs
  let f := splitDisjointFamily (fun i => (a i).1) s hs
  let g := splitDisjointFamily (fun i => (b i).1) t ht
  have hfpos : ∀ j, 0 ≤ f j := splitDisjointFamily_nonneg _ ha s hs
  have hgpos : ∀ j, 0 ≤ g j := splitDisjointFamily_nonneg _ hb t ht
  have hf : Pairwise fun i j => |f i| ⊓ |f j| = 0 :=
    splitDisjointFamily_pairwise _ ha hdisja s hs
  have hg : Pairwise fun i j => |g i| ⊓ |g j| = 0 :=
    splitDisjointFamily_pairwise _ hb hdisjb t ht
  refine ⟨t, ht, matchedFiniteDisjointAssignment x f g hf hg hmatch c hx,
    hmatch, fun _ => rfl, ?_⟩
  intro φ hφ
  exact matchedFiniteDisjointAssignment_quantifierFree_eq hp hq x f g
    hfpos hgpos hf hg hmatch c hx hφ

/-- The same finite refined-generator extension allows arbitrary real
coefficient arrays. The language still has only its original rational
scalar symbols; the coefficients describe the input tuple. -/
theorem exists_finiteRealComponentExtension_of_isSaturated
    [Fintype ι] {κ : Cardinal.{v}} {ρ : ι → BallRadius}
    {n : ℕ} {Γ : Context (nakanoSignature parameters) n}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hdisja : Pairwise fun i j => |(a i).1| ⊓ |(a j).1| = 0)
    (hdisjb : Pairwise fun i j => |(b i).1| ⊓ |(b j).1| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (c : (ι × Fin 2) → Fin n → ℝ)
    (hx : ∀ i, (x i).1 =
      ∑ j, c j i • splitDisjointFamily (fun k => (a k).1) s hs j) :
    ∃ t : ι → Set Y, ∃ ht : ∀ i, MeasurableSet (t i),
      ∃ y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ,
        (∀ j : ι × Fin 2,
          (p.modularMeasure μ (splitDisjointFamily (fun i => (a i).1) s hs j) :
            Measure Ω).map p =
          (q.modularMeasure ν (splitDisjointFamily (fun i => (b i).1) t ht j) :
            Measure Y).map q) ∧
        (∀ i, (y i).1 =
          ∑ j, c j i • splitDisjointFamily (fun k => (b k).1) t ht j) ∧
        ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
          φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
            φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x := by
  classical
  obtain ⟨t, ht, hmatch⟩ := exists_splitDisjointFamily_matching_exponentLaws_of_isSaturated
    hp hq hν hsat hκ a b ha hb hlaw s hs
  let f := splitDisjointFamily (fun i => (a i).1) s hs
  let g := splitDisjointFamily (fun i => (b i).1) t ht
  have hfpos : ∀ j, 0 ≤ f j := splitDisjointFamily_nonneg _ ha s hs
  have hgpos : ∀ j, 0 ≤ g j := splitDisjointFamily_nonneg _ hb t ht
  have hf : Pairwise fun i j => |f i| ⊓ |f j| = 0 :=
    splitDisjointFamily_pairwise _ ha hdisja s hs
  have hg : Pairwise fun i j => |g i| ⊓ |g j| = 0 :=
    splitDisjointFamily_pairwise _ hb hdisjb t ht
  refine ⟨t, ht, matchedFiniteDisjointRealAssignment x f g hf hg hmatch c hx,
    hmatch, fun _ => rfl, ?_⟩
  intro φ hφ
  exact matchedFiniteDisjointRealAssignment_quantifierFree_eq hp hq x f g
    hfpos hgpos hf hg hmatch c hx hφ

end ConditionalKernelsNondividing
