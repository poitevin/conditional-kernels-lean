import ConditionalKernelsNondividing.FiniteDisjointQuantifierFree

/-! Construct matched target assignments in the original many-ball sorts,
using exact coordinate-combination norm equality for the bound proofs. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

noncomputable section

variable {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype ι]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n}

/-- Match a rational coefficient assignment in the exact original balls.
Only the disjointness and coordinate exponent laws are needed to prove
the norm bounds; positivity is used later for the qf comparison. -/
def matchedFiniteDisjointAssignment
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℚ) (ha : ∀ i, (a i).1 = ∑ j, (c j i : ℝ) • f j) :
    Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ :=
  fun i => ⟨∑ j, (c j i : ℝ) • g j, by
    calc
      ‖∑ j, (c j i : ℝ) • g j‖ = ‖∑ j, (c j i : ℝ) • f j‖ :=
        (norm_eq_of_finite_disjoint_exponentLaws hf hg hlaw (fun j => (c j i : ℝ))).symm
      _ = ‖(a i).1‖ := congrArg norm (ha i).symm
      _ ≤ ((Γ i).val : ℝ) := (a i).2⟩

@[simp]
theorem matchedFiniteDisjointAssignment_val
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℚ) (ha : ∀ i, (a i).1 = ∑ j, (c j i : ℝ) • f j) (i : Fin n) :
    (matchedFiniteDisjointAssignment a f g hf hg hlaw c ha i).1 =
      ∑ j, (c j i : ℝ) • g j := rfl

/-- With positive generators, the constructed matched assignment has
exactly the original actual qf diagram. -/
theorem matchedFiniteDisjointAssignment_quantifierFree_eq
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (hfpos : ∀ j, 0 ≤ f j) (hgpos : ∀ j, 0 ≤ g j)
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q)
    (c : ι → Fin n → ℚ) (ha : ∀ i, (a i).1 = ∑ j, (c j i : ℝ) • f j)
    {φ : Formula (nakanoSignature parameters) Γ} (hφ : φ.IsQuantifierFree) :
    φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
        (matchedFiniteDisjointAssignment a f g hf hg hlaw c ha) =
      φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a := by
  exact quantifierFree_eq_of_finite_disjoint_exponentLaws hp hq a
    (matchedFiniteDisjointAssignment a f g hf hg hlaw c ha)
    f g hfpos hgpos hf hg hlaw c ha (fun _ => rfl) hφ

end
end ConditionalKernelsNondividing
