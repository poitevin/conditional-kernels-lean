import ConditionalKernelsNondividing.FreshSpanExtension
import ConditionalKernelsNondividing.FinitePartitionTuples

/-! Finite partition extension with an additional exact signed fresh
component, over literally fixed original generator coordinates. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice
open scoped BigOperators

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{v}}

theorem exists_fixedTuple_partitionFreshExtension_of_isSaturated
    {m k : ℕ} {ρ : Fin m → BallRadius} {r s : BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (D : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    {K : Set ℝ} (hessential : q.HasEssentialRange ν K)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hdisja : Pairwise fun i j => |(a i).1| ⊓ |(a j).1| = 0)
    (hdisjb : Pairwise fun i j => |(b i).1| ⊓ |(b j).1| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (a i).1 : Measure Ω).map p =
      (q.modularMeasure ν (b i).1 : Measure Y).map q)
    (f : Fin m → Fin k → p.Space μ) (hf : ∀ i l, 0 ≤ f i l)
    (hwithin : ∀ i, Pairwise fun l j => |f i l| ⊓ |f i j| = 0)
    (hsum : ∀ i, ∑ l, f i l = (a i).1)
    (x : ClosedBall (p.Space μ) s) (hx : ∀ i, |(a i).1| ⊓ |x.1| = 0)
    (hsupport : ∀ᵐ ω ∂(p.modularMeasure μ x.1 : Measure Ω), p ω ∈ closure K)
    (z : ClosedBall (p.Space μ) r) (c : Fin m × Fin k → ℝ)
    (hz : z.1 = (∑ j, c j • f j.1 j.2) + x.1) :
    ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters) (Context.cons r ρ), φ.IsQuantifierFree →
        φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters q ν hq).toPrestructure
            (Fin.cons w b : Assignment (L := nakanoSignature parameters)
              (ClosedBall (q.Space ν)) (Context.cons r ρ)) =
          φ.realize (Γ := Context.cons r ρ)
            (standardNakanoStructure parameters p μ hp).toPrestructure
            (Fin.cons z a : Assignment (L := nakanoSignature parameters)
              (ClosedBall (p.Space μ)) (Context.cons r ρ)) := by
  classical
  obtain ⟨g, hg, hgpair, hgsum, hglaw⟩ :=
    exists_familyDecompositions_matching_exponentLaws_of_isSaturated
      hp hq hν hsat hκ a b ha hb hdisjb hlaw f hf hwithin hsum
  have hfpair : Pairwise fun j l : Fin m × Fin k =>
      |f j.1 j.2| ⊓ |f l.1 l.2| = 0 :=
    positiveDecompositionFamily_pairwise (fun i => (a i).1) ha hdisja f hf hwithin hsum
  let C (j : Fin m × Fin k) (i : Fin m) : ℝ := if j.1 = i then 1 else 0
  have hbasea (i : Fin m) : (a i).1 = ∑ j, C j i • f j.1 j.2 := by
    simpa [C, Fintype.sum_prod_type, Finset.sum_ite_irrel] using (hsum i).symm
  have hbaseb (i : Fin m) : (b i).1 = ∑ j, C j i • g j.1 j.2 := by
    simpa [C, Fintype.sum_prod_type, Finset.sum_ite_irrel] using (hgsum i).symm
  have hpieceFresh (j : Fin m × Fin k) : |f j.1 j.2| ⊓ |x.1| = 0 := by
    have hle : |f j.1 j.2| ≤ |(a j.1).1| := by
      rw [abs_of_nonneg (hf j.1 j.2), abs_of_nonneg (ha j.1)]
      exact (Finset.single_le_sum (fun l _ => hf j.1 l)
        (Finset.mem_univ j.2)).trans_eq (hsum j.1)
    apply le_antisymm
    · exact (inf_le_inf_right |x.1| hle).trans_eq (hx j.1)
    · exact le_inf (abs_nonneg _) (abs_nonneg _)
  exact exists_finiteSpan_fresh_fixedTuple_quantifierFree_eq_of_isSaturated
    (ι := Fin m × Fin k) (m := m) (ρ := ρ) (r := r) (s := s)
    hp hq D hν hessential hsat hκ
    (fun j => f j.1 j.2) (fun j => g j.1 j.2)
    (fun j => hf j.1 j.2) (fun j => hg j.1 j.2) hfpair hgpair
    (fun j => hglaw j.1 j.2) a b C hbasea hbaseb x hpieceFresh hsupport z c hz

end ConditionalKernelsNondividing
