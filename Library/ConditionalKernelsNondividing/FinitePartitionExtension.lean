import ConditionalKernelsNondividing.FiniteDecompositionTransport

/-! Multiway refinement of finite positive disjoint generator families,
and actual qf extension for bounded real coefficient tuples. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

noncomputable section

universe u v w

variable {Ω : Type u} {Y : Type v} {ι : Type w}
  [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {m : ℕ}

/-- Disjoint positive decompositions of disjoint positive parents form
one disjoint family, including zero pieces and zero parents. -/
theorem positiveDecompositionFamily_pairwise
    (a : ι → p.Space μ) (ha : ∀ i, 0 ≤ a i)
    (hparents : Pairwise fun i j => |a i| ⊓ |a j| = 0)
    (f : ι → Fin m → p.Space μ) (hf : ∀ i k, 0 ≤ f i k)
    (hwithin : ∀ i, Pairwise fun k l => |f i k| ⊓ |f i l| = 0)
    (hsum : ∀ i, ∑ k, f i k = a i) :
    Pairwise fun j k : ι × Fin m => |f j.1 j.2| ⊓ |f k.1 k.2| = 0 := by
  have hle (i : ι) (k : Fin m) : |f i k| ≤ |a i| := by
    rw [abs_of_nonneg (hf i k), abs_of_nonneg (ha i)]
    exact (Finset.single_le_sum (fun l _ => hf i l) (Finset.mem_univ k)).trans_eq (hsum i)
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  by_cases hij : i = j
  · subst j
    exact hwithin i (fun h => hne (Prod.ext rfl h))
  · apply le_antisymm
    · exact (inf_le_inf (hle i k) (hle j l)).trans_eq (hparents hij)
    · exact le_inf (abs_nonneg _) (abs_nonneg _)

/-- Independently transport finite decompositions of positive anchors.
Disjoint target parents guarantee that all transported pieces are
jointly disjoint. No finiteness of the parent index is needed here. -/
theorem exists_familyDecompositions_matching_exponentLaws_of_isSaturated
    {κ : Cardinal.{v}} {ρ : ι → BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hdisjb : Pairwise fun i j => |(b i).1| ⊓ |(b j).1| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (f : ι → Fin m → p.Space μ) (hf : ∀ i k, 0 ≤ f i k)
    (hwithin : ∀ i, Pairwise fun k l => |f i k| ⊓ |f i l| = 0)
    (hsum : ∀ i, ∑ k, f i k = (a i).1) :
    ∃ g : ι → Fin m → q.Space ν,
      (∀ i k, 0 ≤ g i k) ∧
      (Pairwise fun j k : ι × Fin m => |g j.1 j.2| ⊓ |g k.1 k.2| = 0) ∧
      (∀ i, ∑ k, g i k = (b i).1) ∧
      ∀ i k, (p.modularMeasure μ (f i k) : Measure Ω).map p =
        (q.modularMeasure ν (g i k) : Measure Y).map q := by
  classical
  choose g hg hpair hgsum hglaw using fun i =>
    exists_finiteDisjointDecomposition_matching_exponentLaws_of_isSaturated
      hp hq hν hsat hκ m (a i) (b i) (ha i) (hb i) (hlaw i)
        (f i) (hf i) (hwithin i) (hsum i)
  exact ⟨g, hg, positiveDecompositionFamily_pairwise (fun i => (b i).1) hb
    hdisjb g hg hpair hgsum, hgsum, hglaw⟩

/-- Exact actual qf extension on arbitrary finite multiway refinements,
for real coefficient tuples in their original many-ball sorts. The
target decomposition sums to every original target generator exactly. -/
theorem exists_finitePartitionExtension_of_isSaturated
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
    (f : ι → Fin m → p.Space μ) (hf : ∀ i k, 0 ≤ f i k)
    (hwithin : ∀ i, Pairwise fun k l => |f i k| ⊓ |f i l| = 0)
    (hsum : ∀ i, ∑ k, f i k = (a i).1)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (c : (ι × Fin m) → Fin n → ℝ)
    (hx : ∀ i, (x i).1 = ∑ j, c j i • f j.1 j.2) :
    ∃ g : ι → Fin m → q.Space ν,
      ∃ y : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ,
        (∀ i k, 0 ≤ g i k) ∧
        (Pairwise fun j k : ι × Fin m => |g j.1 j.2| ⊓ |g k.1 k.2| = 0) ∧
        (∀ i, ∑ k, g i k = (b i).1) ∧
        (∀ i k, (p.modularMeasure μ (f i k) : Measure Ω).map p =
          (q.modularMeasure ν (g i k) : Measure Y).map q) ∧
        (∀ i, (y i).1 = ∑ j, c j i • g j.1 j.2) ∧
        ∀ φ : Formula (nakanoSignature parameters) Γ, φ.IsQuantifierFree →
          φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure y =
            φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure x := by
  obtain ⟨g, hg, hpairg, hsumg, hglaw⟩ :=
    exists_familyDecompositions_matching_exponentLaws_of_isSaturated
      hp hq hν hsat hκ a b ha hb hdisjb hlaw f hf hwithin hsum
  let F : (ι × Fin m) → p.Space μ := fun j => f j.1 j.2
  let G : (ι × Fin m) → q.Space ν := fun j => g j.1 j.2
  have hpairf : Pairwise fun i j => |F i| ⊓ |F j| = 0 :=
    positiveDecompositionFamily_pairwise (fun i => (a i).1) ha hdisja f hf hwithin hsum
  have hmatch (j : ι × Fin m) : (p.modularMeasure μ (F j) : Measure Ω).map p =
      (q.modularMeasure ν (G j) : Measure Y).map q := hglaw j.1 j.2
  refine ⟨g, matchedFiniteDisjointRealAssignment x F G hpairf hpairg hmatch c hx,
    hg, hpairg, hsumg, hglaw, (fun _ => rfl), ?_⟩
  intro φ hφ
  exact matchedFiniteDisjointRealAssignment_quantifierFree_eq hp hq x F G
    (fun j => hf j.1 j.2) (fun j => hg j.1 j.2) hpairf hpairg hmatch c hx hφ

end
end ConditionalKernelsNondividing
