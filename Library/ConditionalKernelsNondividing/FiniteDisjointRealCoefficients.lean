import ConditionalKernelsNondividing.FiniteDisjointQuantifierFree

/-! Actual term and qf comparison on finite positive disjoint families
with arbitrary real coordinate coefficients. Rational scalar syntax
does not require the input coefficient arrays to be rational. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

noncomputable section

variable {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype ι]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n}

/-- A term on arbitrary real combinations of positive disjoint
generators has the coefficients given by its actual real realizer. -/
theorem realize_term_of_finite_disjoint_real_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (hfpos : ∀ j, 0 ≤ f j)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (c : ι → Fin n → ℝ) (hx : ∀ i, (x i).1 = ∑ j, c j i • f j)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      ∑ j, termRealizer t (c j) • f j := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let F := finiteDisjointLatticeMap f hfpos hf
  change (t.realize M x).1 = F (fun j => termRealizer t (c j))
  refine Term.rec (motive := fun _ t =>
    (t.realize M x).1 = F (fun j => termRealizer t (c j))) ?_ ?_ t
  · intro _ var
    cases var with
    | ofIndex i => exact hx i
  · intro _ _ _ symbol args ih
    cases symbol with
    | zero =>
        rw [NakanoTheory.realize_zeroTerm]
        change (0 : p.Space μ) = F 0
        exact F.map_zero.symm
    | inclusion => exact ih 0
    | smul a =>
        change (a : ℝ) • ((args 0).realize M x).1 =
          F (fun j => (a : ℝ) * termRealizer (args 0) (c j))
        rw [ih 0]
        exact (F.map_smul (a : ℝ) _).symm
    | add =>
        change ((args 0).realize M x).1 + ((args 1).realize M x).1 =
          F (fun j => termRealizer (args 0) (c j) + termRealizer (args 1) (c j))
        rw [ih 0, ih 1]
        exact (F.map_add _ _).symm
    | inf =>
        change ((args 0).realize M x).1 ⊓ ((args 1).realize M x).1 =
          F (fun j => termRealizer (args 0) (c j) ⊓ termRealizer (args 1) (c j))
        rw [ih 0, ih 1]
        exact (F.map_inf _ _).symm
    | sup =>
        change ((args 0).realize M x).1 ⊔ ((args 1).realize M x).1 =
          F (fun j => termRealizer (args 0) (c j) ⊔ termRealizer (args 1) (c j))
        rw [ih 0, ih 1]
        exact (F.map_sup _ _).symm
    | abs =>
        change |((args 0).realize M x).1| = F (fun j => |termRealizer (args 0) (c j)|)
        rw [ih 0]
        exact (F.map_latticeAbs _).symm

theorem realize_terms_sub_of_finite_disjoint_real_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (hfpos : ∀ j, 0 ≤ f j)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (c : ι → Fin n → ℝ) (hx : ∀ i, (x i).1 = ∑ j, c j i • f j)
    {r s : BallRadius} (t : Term (nakanoSignature parameters) Γ r)
    (v : Term (nakanoSignature parameters) Γ s) :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 -
        (v.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      ∑ j, (termRealizer t (c j) - termRealizer v (c j)) • f j := by
  rw [realize_term_of_finite_disjoint_real_assignments hp x f hfpos hf c hx t,
    realize_term_of_finite_disjoint_real_assignments hp x f hfpos hf c hx v]
  simp only [sub_smul, Finset.sum_sub_distrib]

/-- Coordinate exponent laws determine the entire actual qf diagram
on finite real spans, with the original assignment bounds. -/
theorem quantifierFree_eq_of_finite_disjoint_real_assignments
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hfpos : ∀ j, 0 ≤ f j) (hgpos : ∀ j, 0 ≤ g j)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, c j i • f j)
    (hb : ∀ i, (b i).1 = ∑ j, c j i • g j)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let N := (standardNakanoStructure parameters q ν hq).toPrestructure
  have htmod {r} (t : Term (nakanoSignature parameters) Γ r) :
      p.modular μ (t.realize M a).1.1 = q.modular ν (t.realize N b).1.1 := by
    rw [realize_term_of_finite_disjoint_real_assignments hp a f hfpos hf c ha t,
      realize_term_of_finite_disjoint_real_assignments hq b g hgpos hg c hb t]
    exact modular_eq_of_finite_disjoint_exponentLaws hf hg hlaw (fun j => termRealizer t (c j))
  have htnorm {r} (t : Term (nakanoSignature parameters) Γ r) :
      ‖(t.realize M a).1‖ = ‖(t.realize N b).1‖ := by
    rw [realize_term_of_finite_disjoint_real_assignments hp a f hfpos hf c ha t,
      realize_term_of_finite_disjoint_real_assignments hq b g hgpos hg c hb t]
    exact norm_eq_of_finite_disjoint_exponentLaws hf hg hlaw (fun j => termRealizer t (c j))
  have hdiff {r} (s t : Term (nakanoSignature parameters) Γ r) :
      ‖(s.realize M a).1 - (t.realize M a).1‖ =
        ‖(s.realize N b).1 - (t.realize N b).1‖ := by
    rw [realize_terms_sub_of_finite_disjoint_real_assignments hp a f hfpos hf c ha s t,
      realize_terms_sub_of_finite_disjoint_real_assignments hq b g hgpos hg c hb s t]
    exact norm_eq_of_finite_disjoint_exponentLaws hf hg hlaw
      (fun j => termRealizer s (c j) - termRealizer t (c j))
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

/-- Match an arbitrary real coefficient assignment, proving its target
bounds in the exact original many-ball sorts by norm equality. -/
def matchedFiniteDisjointRealAssignment
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℝ) (ha : ∀ i, (a i).1 = ∑ j, c j i • f j) :
    Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ :=
  fun i => ⟨∑ j, c j i • g j, by
    calc
      ‖∑ j, c j i • g j‖ = ‖∑ j, c j i • f j‖ :=
        (norm_eq_of_finite_disjoint_exponentLaws hf hg hlaw (fun j => c j i)).symm
      _ = ‖(a i).1‖ := congrArg norm (ha i).symm
      _ ≤ ((Γ i).val : ℝ) := (a i).2⟩

@[simp]
theorem matchedFiniteDisjointRealAssignment_val
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℝ) (ha : ∀ i, (a i).1 = ∑ j, c j i • f j) (i : Fin n) :
    (matchedFiniteDisjointRealAssignment a f g hf hg hlaw c ha i).1 =
      ∑ j, c j i • g j := rfl

theorem matchedFiniteDisjointRealAssignment_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hfpos : ∀ j, 0 ≤ f j) (hgpos : ∀ j, 0 ≤ g j)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℝ) (ha : ∀ i, (a i).1 = ∑ j, c j i • f j)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
        (matchedFiniteDisjointRealAssignment a f g hf hg hlaw c ha) =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a := by
  exact quantifierFree_eq_of_finite_disjoint_real_assignments hp hq a
    (matchedFiniteDisjointRealAssignment a f g hf hg hlaw c ha)
    f g hfpos hgpos hf hg hlaw c ha (fun _ => rfl) hφ

end
end ConditionalKernelsNondividing
