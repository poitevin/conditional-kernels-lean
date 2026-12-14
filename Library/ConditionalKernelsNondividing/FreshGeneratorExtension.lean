import ConditionalKernelsNondividing.SignedFreshProfiles
import ConditionalKernelsNondividing.FiniteDisjointRealCoefficients

/-! Exact fresh one-vector qf extension over literally fixed finite
positive disjoint generators, with all original many-ball radii. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice
open scoped BigOperators

theorem pairwise_disjoint_append_pair
    {Ω ι : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    {f : ι → p.Space μ} {u v : p.Space μ}
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (huv : |u| ⊓ |v| = 0)
    (hfu : ∀ i, |f i| ⊓ |u| = 0) (hfv : ∀ i, |f i| ⊓ |v| = 0) :
    Pairwise fun i j : Sum ι (Fin 2) =>
      |Sum.elim f ![u, v] i| ⊓ |Sum.elim f ![u, v] j| = 0 := by
  intro i j hij
  cases i with
  | inl i =>
      cases j with
      | inl j => exact hf (fun h => hij (congrArg Sum.inl h))
      | inr j =>
          fin_cases j
          · exact hfu i
          · exact hfv i
  | inr i =>
      cases j with
      | inl j =>
          fin_cases i
          · exact (inf_comm _ _).trans (hfu j)
          · exact (inf_comm _ _).trans (hfv j)
      | inr j =>
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact huv
          · exact (inf_comm _ _).trans huv
          · exact (hij rfl).elim

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{v}}

/-- Fresh means disjoint from every source generator. The target
generators remain fixed literally, including their original radii. -/
theorem exists_fresh_fixedTuple_quantifierFree_eq_of_isSaturated
    {m : ℕ} {ρ : Fin m → BallRadius} {r : BallRadius}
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
    (z : ClosedBall (p.Space μ) r)
    (hz : ∀ i, |(a i).1| ⊓ |z.1| = 0)
    (hsupport : ∀ᵐ ω ∂(p.modularMeasure μ z.1 : Measure Ω), p ω ∈ closure K) :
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
  obtain ⟨w, u, v, hu, hv, huv, hw, _, hulaw, hvlaw, hnamed⟩ :=
    exists_signed_fresh_copy_of_isSaturated hq D hν hessential hsat hκ
      (fun i => (b i).1) z hsupport
  let f : Sum (Fin m) (Fin 2) → p.Space μ := Sum.elim (fun i => (a i).1) ![z.1⁺, z.1⁻]
  let g : Sum (Fin m) (Fin 2) → q.Space ν := Sum.elim (fun i => (b i).1) ![u, v]
  have hfpos (i) : 0 ≤ f i := by
    cases i with
    | inl i => exact ha i
    | inr i =>
        fin_cases i
        · exact posPart_nonneg _
        · exact negPart_nonneg _
  have hgpos (i) : 0 ≤ g i := by
    cases i with
    | inl i => exact hb i
    | inr i =>
        fin_cases i
        · exact hu
        · exact hv
  have hf : Pairwise fun i j => |f i| ⊓ |f j| = 0 :=
    pairwise_disjoint_append_pair hdisja (LatticeDisjoint.posPart_negPart z.1)
      (fun i => LatticeDisjoint.of_abs_le_right (LatticeDisjoint.abs_posPart_le z.1) (hz i))
      (fun i => LatticeDisjoint.of_abs_le_right (LatticeDisjoint.abs_negPart_le z.1) (hz i))
  have huw : |u| ≤ |w.1| := by
    rw [hw, LatticeDisjoint.abs_sub_eq_add hu hv huv, abs_of_nonneg hu]
    exact le_add_of_nonneg_right hv
  have hvw : |v| ≤ |w.1| := by
    rw [hw, LatticeDisjoint.abs_sub_eq_add hu hv huv, abs_of_nonneg hv]
    exact le_add_of_nonneg_left hu
  have hg : Pairwise fun i j => |g i| ⊓ |g j| = 0 :=
    pairwise_disjoint_append_pair hdisjb huv
      (fun i => LatticeDisjoint.of_abs_le_right huw (hnamed i))
      (fun i => LatticeDisjoint.of_abs_le_right hvw (hnamed i))
  have hfg (i) : (p.modularMeasure μ (f i) : Measure Ω).map p =
      (q.modularMeasure ν (g i) : Measure Y).map q := by
    cases i with
    | inl i => exact hlaw i
    | inr i =>
        fin_cases i
        · exact hulaw.symm
        · exact hvlaw.symm
  let c (j : Sum (Fin m) (Fin 2)) : Fin (m + 1) → ℝ := match j with
    | .inl j => Fin.cons 0 (fun i => if j = i then 1 else 0)
    | .inr j => Fin.cons (![(1 : ℝ), -1] j) (fun _ => 0)
  let source : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ))
      (Context.cons r ρ) := Fin.cons z a
  let target : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν))
      (Context.cons r ρ) := Fin.cons w b
  have hsource (i) : (source i).1 = ∑ j, c j i • f j := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [source, c, f, Fintype.sum_sum_type, Fin.sum_univ_two,
        ← sub_eq_add_neg, posPart_sub_negPart]
    · simp [source, c, f, Fintype.sum_sum_type]
  have htarget (i) : (target i).1 = ∑ j, c j i • g j := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [target, c, g, Fintype.sum_sum_type, Fin.sum_univ_two, ← sub_eq_add_neg, hw]
    · simp [target, c, g, Fintype.sum_sum_type]
  refine ⟨w, fun φ hφ => ?_⟩
  exact quantifierFree_eq_of_finite_disjoint_real_assignments hp hq source target
    f g hfpos hgpos hf hg hfg c hsource htarget hφ

end ConditionalKernelsNondividing
