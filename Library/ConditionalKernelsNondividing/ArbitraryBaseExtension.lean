import ConditionalKernelsNondividing.PairedBaseApproximation
import ConditionalKernelsNondividing.RealCombinationQuantifierFree
import ConditionalKernelsNondividing.MovingBaseFormulaLimits
import ConditionalKernelsNondividing.GeneratorExtension
import ConditionalKernelsNondividing.StandardNakanoMorphism

/-! Exact one-vector qf extension over arbitrary finite qf-equal Nakano
bases. Paired disjoint approximations and real-combination transport give
moving-base copies, then uniform continuity and saturation fix the original
base literally. All object and parameter balls remain the original ones. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped Topology

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{v}}

/-- Arbitrary finite bases admit exact one-vector qf extension into an
infinitely saturated atomless localized target with compatible exponent
support. No source saturation, positivity or disjointness of the base is used. -/
theorem exists_fixedTuple_quantifierFree_eq_of_isSaturated
    {m : ℕ} {Γ : Context (nakanoSignature parameters) m} {r : BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (D : Axioms2.StrictLocalization ν) (hν : IsAtomlessMeasure ν)
    {K : Set ℝ} (hessential : q.HasEssentialRange ν K)
    (hsat : IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ)
    (hκ : Cardinal.aleph0 ≤ κ)
    (a : Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ)) Γ)
    (b : Assignment (L := nakanoSignature parameters) (ClosedBall (q.Space ν)) Γ)
    (hbase : ∀ ψ : Formula (nakanoSignature parameters) Γ, ψ.IsQuantifierFree →
      ψ.realize (standardNakanoStructure parameters q ν hq).toPrestructure b =
        ψ.realize (standardNakanoStructure parameters p μ hp).toPrestructure a)
    (z : ClosedBall (p.Space μ) r)
    (hsupport : ∀ᵐ ω ∂(p.modularMeasure μ z.1 : Measure Ω), p ω ∈ closure K) :
    ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters)
          (Context.cons (L := nakanoSignature parameters) r Γ), φ.IsQuantifierFree →
        φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure (Fin.cons w b) =
          φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure (Fin.cons z a) := by
  classical
  obtain ⟨sizes, f, g, c, source, target, hfpos, hgpos, hfdisj, hgdisj,
    hlaw, hsource, htarget, hsourcelim, htargetlim, _⟩ :=
    exists_paired_finiteDisjointBaseApproximation hp hq a b hbase
  have hfinite (n : ℕ) : (n : Cardinal.{v}) < κ :=
    (Cardinal.natCast_lt_aleph0 (n := n)).trans_le hκ
  have hcard : 1 < κ := by simpa only [Nat.cast_one] using hfinite 1
  have hradius (n : ℕ) (l : Fin (sizes n)) :
      ∃ R : BallRadius, max ‖f n l‖ ‖g n l‖ ≤ ((R : ℕ) : ℝ) :=
    exists_ballRadius_ge _
  choose ρ hρ using hradius
  let F (n : ℕ) (l : Fin (sizes n)) : ClosedBall (p.Space μ) (ρ n l) :=
    ⟨f n l, (le_max_left _ _).trans (hρ n l)⟩
  let G (n : ℕ) (l : Fin (sizes n)) : ClosedBall (q.Space ν) (ρ n l) :=
    ⟨g n l, (le_max_right _ _).trans (hρ n l)⟩
  have hexists (n : ℕ) : ∃ w : ClosedBall (q.Space ν) r,
      ∀ φ : Formula (nakanoSignature parameters)
          (Context.cons (L := nakanoSignature parameters) r Γ), φ.IsQuantifierFree →
        φ.realize (standardNakanoStructure parameters q ν hq).toPrestructure
            (Fin.cons w (target n)) =
          φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure
            (Fin.cons z (source n)) := by
    obtain ⟨w, hw⟩ := exists_fixedTuple_quantifierFree_eq_of_disjoint_generators_of_isSaturated
      hp hq D hν hessential hsat hcard (hfinite (sizes n)) (F n) (G n)
      (hfpos n) (hgpos n) (hfdisj n) (hgdisj n) (hlaw n) z hsupport
    refine ⟨w, fun φ hφ => ?_⟩
    exact quantifierFree_eq_over_real_combinations (Γ := Γ) hp hq z w (F n) (G n) hw
      (source n) (target n) (c n) (hsource n) (htarget n) hφ
  choose object hcopy using hexists
  exact exists_fixedTuple_quantifierFree_of_movingBase_tendsto
    (M := (standardNakanoStructure parameters p μ hp).toPrestructure)
    (N := (standardNakanoStructure parameters q ν hq).toPrestructure)
    (l := atTop) hsat (hfinite m) r a z b source hsourcelim target htargetlim object hcopy

end ConditionalKernelsNondividing
