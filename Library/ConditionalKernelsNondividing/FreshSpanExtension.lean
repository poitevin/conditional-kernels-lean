import ConditionalKernelsNondividing.FreshGeneratorExtension

/-! A finite supported combination and a signed fresh vector can be
copied together over any fixed tuple in the old finite real span. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice
open scoped BigOperators

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{v}}

theorem exists_finiteSpan_fresh_fixedTuple_quantifierFree_eq_of_isSaturated
    {ι : Type*} [Fintype ι] {m : ℕ} {ρ : Fin m → BallRadius} {r s : BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (D : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    {K : Set ℝ} (hessential : q.HasEssentialRange ν K)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hfpos : ∀ i, 0 ≤ f i) (hgpos : ∀ i, 0 ≤ g i)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ i, (p.modularMeasure μ (f i) : Measure Ω).map p =
      (q.modularMeasure ν (g i) : Measure Y).map q)
    (a : ∀ i, ClosedBall (p.Space μ) (ρ i))
    (b : ∀ i, ClosedBall (q.Space ν) (ρ i)) (C : ι → Fin m → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, C j i • f j)
    (hb : ∀ i, (b i).1 = ∑ j, C j i • g j)
    (x : ClosedBall (p.Space μ) s) (hx : ∀ i, |f i| ⊓ |x.1| = 0)
    (hsupport : ∀ᵐ ω ∂(p.modularMeasure μ x.1 : Measure Ω), p ω ∈ closure K)
    (z : ClosedBall (p.Space μ) r) (d : ι → ℝ)
    (hz : z.1 = (∑ j, d j • f j) + x.1) :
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
  obtain ⟨y, u, v, hu, hv, huv, hy, _, hulaw, hvlaw, hnamed⟩ :=
    exists_signed_fresh_copy_of_isSaturated hq D hν hessential hsat hκ g x hsupport
  let F : Sum ι (Fin 2) → p.Space μ := Sum.elim f ![x.1⁺, x.1⁻]
  let G : Sum ι (Fin 2) → q.Space ν := Sum.elim g ![u, v]
  have hFpos (i) : 0 ≤ F i := by
    cases i with
    | inl i => exact hfpos i
    | inr i =>
        fin_cases i
        · exact posPart_nonneg _
        · exact negPart_nonneg _
  have hGpos (i) : 0 ≤ G i := by
    cases i with
    | inl i => exact hgpos i
    | inr i =>
        fin_cases i
        · exact hu
        · exact hv
  have hF : Pairwise fun i j => |F i| ⊓ |F j| = 0 :=
    pairwise_disjoint_append_pair hf (LatticeDisjoint.posPart_negPart x.1)
      (fun i => LatticeDisjoint.of_abs_le_right (LatticeDisjoint.abs_posPart_le x.1) (hx i))
      (fun i => LatticeDisjoint.of_abs_le_right (LatticeDisjoint.abs_negPart_le x.1) (hx i))
  have huy : |u| ≤ |y.1| := by
    rw [hy, LatticeDisjoint.abs_sub_eq_add hu hv huv, abs_of_nonneg hu]
    exact le_add_of_nonneg_right hv
  have hvy : |v| ≤ |y.1| := by
    rw [hy, LatticeDisjoint.abs_sub_eq_add hu hv huv, abs_of_nonneg hv]
    exact le_add_of_nonneg_left hu
  have hG : Pairwise fun i j => |G i| ⊓ |G j| = 0 :=
    pairwise_disjoint_append_pair hg huv
      (fun i => LatticeDisjoint.of_abs_le_right huy (hnamed i))
      (fun i => LatticeDisjoint.of_abs_le_right hvy (hnamed i))
  have hFG (i) : (p.modularMeasure μ (F i) : Measure Ω).map p =
      (q.modularMeasure ν (G i) : Measure Y).map q := by
    cases i with
    | inl i => exact hlaw i
    | inr i =>
        fin_cases i
        · exact hulaw.symm
        · exact hvlaw.symm
  let c (j : Sum ι (Fin 2)) : Fin (m + 1) → ℝ := match j with
    | .inl j => Fin.cons (d j) (C j)
    | .inr j => Fin.cons (![(1 : ℝ), -1] j) (fun _ => 0)
  let source : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ))
      (Context.cons r ρ) := Fin.cons z a
  have hsource (i) : (source i).1 = ∑ j, c j i • F j := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [source, c, F, Fintype.sum_sum_type, Fin.sum_univ_two,
        ← sub_eq_add_neg, posPart_sub_negPart] using hz
    · simpa [source, c, F, Fintype.sum_sum_type] using ha i
  let target : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν))
      (Context.cons r ρ) := matchedFiniteDisjointRealAssignment source F G hF hG hFG c hsource
  have htail (i : Fin m) : (target i.succ).1 = (b i).1 := by
    change (∑ j, c j i.succ • G j) = (b i).1
    simpa [c, G, Fintype.sum_sum_type] using (hb i).symm
  let w : ClosedBall (q.Space ν) r := target 0
  have htarget : target = Fin.cons w b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · exact Subtype.ext (htail i)
  refine ⟨w, fun φ hφ => ?_⟩
  have h := matchedFiniteDisjointRealAssignment_quantifierFree_eq hp hq source F G
    hFpos hGpos hF hG hFG c hsource hφ
  change φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure target = _ at h
  rw [htarget] at h
  exact h

end ConditionalKernelsNondividing
