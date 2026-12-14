import ConditionalKernelsNondividing.DisjointTermRealizers
import GurarijBanachLattice.Foundations.LatticeEmbedding
import Nakano.ContinuousLogic.NakanoTheory

/-!
The coordinate sum of a finite positive disjoint family is a lattice-linear
map. Actual many-ball terms therefore have the rational coefficients
computed by their original syntax, for any finite number of generators.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal BigOperators

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {p : Exponent Ω} {μ : Measure Ω}

/-- Positive disjoint generators give a lattice-linear coordinate-sum
map; no nonzero or normalization condition on the generators is needed. -/
def finiteDisjointLatticeMap (u : ι → p.Space μ) (hu : ∀ j, 0 ≤ u j)
    (hpair : Pairwise fun i j => |u i| ⊓ |u j| = 0) :
    LatticeLinearMap (ι → ℝ) (p.Space μ) where
  toLinearMap := p.finiteDisjointCombinationLinearMap μ u
  map_latticeAbs' c := (p.finiteDisjointCombination_abs μ u hpair hu c).symm

@[simp]
theorem finiteDisjointLatticeMap_apply (u : ι → p.Space μ) (hu : ∀ j, 0 ≤ u j)
    (hpair : Pairwise fun i j => |u i| ⊓ |u j| = 0) (c : ι → ℝ) :
    finiteDisjointLatticeMap u hu hpair c = ∑ j, c j • u j := rfl

variable {parameters : LanguageParameters} {n : ℕ}
  {Γ : Context (nakanoSignature parameters) n}

/-- A typed term on a bounded assignment of rational combinations of a
finite positive disjoint family is the combination with coefficients
computed by the same term on the rational coordinate arrays. -/
theorem realize_term_of_finite_disjoint_rat_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (u : ι → p.Space μ) (hu : ∀ j, 0 ≤ u j)
    (hpair : Pairwise fun i j => |u i| ⊓ |u j| = 0)
    (c : ι → Fin n → ℚ)
    (hx : ∀ i, (x i).1 = ∑ j, (c j i : ℝ) • u j)
    {r : BallRadius} (t : Term (nakanoSignature parameters) Γ r) :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      ∑ j, (rationalTermRealizer t (c j) : ℝ) • u j := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let F := finiteDisjointLatticeMap u hu hpair
  change (t.realize M x).1 = F (fun j => (rationalTermRealizer t (c j) : ℝ))
  refine Term.rec (motive := fun _ t =>
    (t.realize M x).1 = F (fun j => (rationalTermRealizer t (c j) : ℝ))) ?_ ?_ t
  · intro _ var
    cases var with
    | ofIndex i => exact hx i
  · intro _ _ _ symbol args ih
    cases symbol with
    | zero =>
        rw [NakanoTheory.realize_zeroTerm]
        simp only [rationalTermRealizer, rationalFunction, Rat.cast_zero]
        change (0 : p.Space μ) = F 0
        exact F.map_zero.symm
    | inclusion => exact ih 0
    | smul a =>
        change (a : ℝ) • ((args 0).realize M x).1 =
          F (fun j => (a * rationalTermRealizer (args 0) (c j) : ℚ))
        rw [ih 0]
        simp only [Rat.cast_mul]
        exact (F.map_smul (a : ℝ) (fun j => (rationalTermRealizer (args 0) (c j) : ℝ))).symm
    | add =>
        change ((args 0).realize M x).1 + ((args 1).realize M x).1 =
          F (fun j => (rationalTermRealizer (args 0) (c j) +
            rationalTermRealizer (args 1) (c j) : ℚ))
        rw [ih 0, ih 1]
        simp only [Rat.cast_add]
        exact (F.map_add _ _).symm
    | inf =>
        change ((args 0).realize M x).1 ⊓ ((args 1).realize M x).1 =
          F (fun j => (min (rationalTermRealizer (args 0) (c j))
            (rationalTermRealizer (args 1) (c j)) : ℚ))
        rw [ih 0, ih 1]
        simp only [Rat.cast_min]
        exact (F.map_inf _ _).symm
    | sup =>
        change ((args 0).realize M x).1 ⊔ ((args 1).realize M x).1 =
          F (fun j => (max (rationalTermRealizer (args 0) (c j))
            (rationalTermRealizer (args 1) (c j)) : ℚ))
        rw [ih 0, ih 1]
        simp only [Rat.cast_max]
        exact (F.map_sup _ _).symm
    | abs =>
        change |((args 0).realize M x).1| =
          F (fun j => (|rationalTermRealizer (args 0) (c j)| : ℚ))
        rw [ih 0]
        simp only [Rat.cast_abs]
        exact (F.map_latticeAbs _).symm

/-- Differences of actual typed terms have the coefficient differences
on every finite positive disjoint family. -/
theorem realize_terms_sub_of_finite_disjoint_rat_assignments
    (hp : parameters.Compatible p)
    (x : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (u : ι → p.Space μ) (hu : ∀ j, 0 ≤ u j)
    (hpair : Pairwise fun i j => |u i| ⊓ |u j| = 0)
    (c : ι → Fin n → ℚ)
    (hx : ∀ i, (x i).1 = ∑ j, (c j i : ℝ) • u j)
    {r s : BallRadius} (t : Term (nakanoSignature parameters) Γ r)
    (v : Term (nakanoSignature parameters) Γ s) :
    (t.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 -
        (v.realize (standardNakanoStructure parameters p μ hp).toPrestructure x).1 =
      ∑ j, ((rationalTermRealizer t (c j) - rationalTermRealizer v (c j) : ℚ) : ℝ) • u j := by
  rw [realize_term_of_finite_disjoint_rat_assignments hp x u hu hpair c hx t,
    realize_term_of_finite_disjoint_rat_assignments hp x u hu hpair c hx v]
  simp only [Rat.cast_sub, sub_smul, Finset.sum_sub_distrib]

end
end ConditionalKernelsNondividing
