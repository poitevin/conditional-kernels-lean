import ConditionalKernelsNondividing.FreshBallProfiles
import ConditionalKernelsNondividing.FiniteDisjointModularLaws

/-! Signed fresh copies are differences of mutually disjoint positive
copies of the source positive and negative exponent laws. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open GurarijBanachLattice
open scoped BigOperators

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{u}}

private theorem pairwise_abs_inf_fin2 {u v : p.Space μ} (h : |u| ⊓ |v| = 0) :
    Pairwise fun i j : Fin 2 => |![u, v] i| ⊓ |![u, v] j| = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact (inf_comm _ _).trans h
  · exact (hij rfl).elim

/-- Both signed source components can be copied together, disjoint from
the finite base and each other. Their difference has exactly the source
norm and stays in the original many-ball object radius. -/
theorem exists_signed_fresh_copy_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) {R : BallRadius} (z : ClosedBall (q.Space ν) R)
    (hsupport : ∀ᵐ y ∂(q.modularMeasure ν z.1 : Measure Y), q y ∈ closure K) :
    ∃ (w : ClosedBall (p.Space μ) R) (u v : p.Space μ),
      0 ≤ u ∧ 0 ≤ v ∧ |u| ⊓ |v| = 0 ∧ w.1 = u - v ∧
      ‖w.1‖ = ‖z.1‖ ∧
      (p.modularMeasure μ u : Measure Ω).map p =
        (q.modularMeasure ν z.1⁺ : Measure Y).map q ∧
      (p.modularMeasure μ v : Measure Ω).map p =
        (q.modularMeasure ν z.1⁻ : Measure Y).map q ∧
      ∀ i, |f i| ⊓ |w.1| = 0 := by
  have hzpos : ‖z.1⁺‖ ≤ ((R : ℕ) : ℝ) :=
    (norm_le_norm_of_abs_le_abs (LatticeDisjoint.abs_posPart_le z.1)).trans z.property
  have hzneg : ‖z.1⁻‖ ≤ ((R : ℕ) : ℝ) :=
    (norm_le_norm_of_abs_le_abs (LatticeDisjoint.abs_negPart_le z.1)).trans z.property
  have hspos : ∀ᵐ y ∂(q.modularMeasure ν z.1⁺ : Measure Y), q y ∈ closure K :=
    (modularMeasure_absolutelyContinuous_of_abs_le (LatticeDisjoint.abs_posPart_le z.1)).ae_le hsupport
  have hsneg : ∀ᵐ y ∂(q.modularMeasure ν z.1⁻ : Measure Y), q y ∈ closure K :=
    (modularMeasure_absolutelyContinuous_of_abs_le (LatticeDisjoint.abs_negPart_le z.1)).ae_le hsupport
  obtain ⟨u, hu, _, hulaw, hudisj⟩ :=
    exists_positive_matching_exponentLaw_disjoint_ball_of_isSaturated hp D hμ hessential hsat hκ f
      (⟨z.1⁺, hzpos⟩ : ClosedBall (q.Space ν) R) hspos
  obtain ⟨v, hv, _, hvlaw, hvdisj⟩ :=
    exists_positive_matching_exponentLaw_disjoint_ball_of_isSaturated hp D hμ hessential hsat hκ
      (Sum.elim f (fun _ : Unit => u.1)) (⟨z.1⁻, hzneg⟩ : ClosedBall (q.Space ν) R) hsneg
  have huv : |u.1| ⊓ |v.1| = 0 := hvdisj (Sum.inr ())
  have hnorm : ‖u.1 - v.1‖ = ‖z.1‖ := by
    have hlaw (i : Fin 2) :
        (p.modularMeasure μ (![u.1, v.1] i) : Measure Ω).map p =
          (q.modularMeasure ν (![z.1⁺, z.1⁻] i) : Measure Y).map q := by
      fin_cases i
      · exact hulaw
      · exact hvlaw
    have h := norm_eq_of_finite_disjoint_exponentLaws (pairwise_abs_inf_fin2 huv)
      (pairwise_abs_inf_fin2 (LatticeDisjoint.posPart_negPart z.1)) hlaw ![(1 : ℝ), -1]
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_smul, neg_one_smul, ← sub_eq_add_neg, posPart_sub_negPart] using h
  let w : ClosedBall (p.Space μ) R := ⟨u.1 - v.1, hnorm.le.trans z.property⟩
  refine ⟨w, u.1, v.1, hu, hv, huv, rfl, hnorm, hulaw, hvlaw, ?_⟩
  intro i
  letI : DistribLattice (p.Space μ) := AddCommGroup.toDistribLattice _
  have hinf : u.1 ⊓ v.1 = 0 := by
    simpa only [abs_of_nonneg hu, abs_of_nonneg hv] using huv
  have hadd : u.1 + v.1 = u.1 ⊔ v.1 := by
    have h := inf_add_sup u.1 v.1
    rw [hinf, zero_add] at h
    exact h.symm
  have hnamedu : |f i| ⊓ u.1 = 0 := by
    simpa only [abs_of_nonneg hu] using hudisj i
  have hnamedv : |f i| ⊓ v.1 = 0 := by
    simpa only [abs_of_nonneg hv] using hvdisj (Sum.inl i)
  change |f i| ⊓ |u.1 - v.1| = 0
  rw [LatticeDisjoint.abs_sub_eq_add hu hv huv, hadd, inf_sup_left,
    hnamedu, hnamedv, sup_idem]

end ConditionalKernelsNondividing
