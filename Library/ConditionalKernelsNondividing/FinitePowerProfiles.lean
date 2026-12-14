import ConditionalKernelsNondividing.PowerProfileScaling
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates
import Nakano.Analysis.LuxemburgComplete

/-! Finite families of exact constant-exponent unit profiles can be
chosen mutually disjoint and orthogonal to any finite named family. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open GurarijBanachLattice
open scoped BigOperators

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {κ : Cardinal.{u}}

/-- Previous profile units can be added to the finite named family at
each step. A single cover name still suffices, independently of its size. -/
theorem exists_finite_unit_real_powerProfiles_disjoint_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ)
    {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, t i ∈ K) :
    ∃ v : Fin m → p.Space μ,
      (∀ i, 0 ≤ v i) ∧ (∀ i, ‖v i‖ = 1) ∧
      (∀ i, p.modular μ (v i).1 = 1) ∧
      (∀ i c, p.realModular μ (c • v i) = |c| ^ t i) ∧
      (Pairwise fun i j => |v i| ⊓ |v j| = 0) ∧
      ∀ j i, |f j| ⊓ |v i| = 0 := by
  induction m with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        (fun i => Fin.elim0 i), (fun _ i => Fin.elim0 i)⟩
  | succ m ih =>
      obtain ⟨v, hv, hnorm, hmod, hprofile, hpair, hnamed⟩ :=
        ih (fun i => t i.succ) (fun i => ht i.succ)
      obtain ⟨w, hw, hwnorm, hwmod, hwprofile, hwdisj⟩ :=
        exists_unit_real_powerProfile_disjoint_of_isSaturated hp D hμ hessential
          (ht 0) hsat hκ (Sum.elim f v)
      refine ⟨Fin.cons w v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fun i => Fin.cases hw hv i
      · exact fun i => Fin.cases hwnorm hnorm i
      · exact fun i => Fin.cases hwmod hmod i
      · exact fun i => Fin.cases hwprofile hprofile i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro hij
            exact (hij rfl).elim
          · intro _
            exact (inf_comm _ _).trans (hwdisj (Sum.inr j))
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _
            exact hwdisj (Sum.inr i)
          · intro hij
            exact hpair (fun h => hij (congrArg Fin.succ h))
      · intro j i
        exact Fin.cases (hwdisj (Sum.inl j)) (hnamed j) i

/-- Any nonnegative finite list of modular masses can be assigned to
the disjoint profiles by positive rescaling. Zero masses are allowed. -/
theorem exists_finite_weighted_powerProfiles_disjoint_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ)
    {m : ℕ} (t α : Fin m → ℝ) (ht : ∀ i, t i ∈ K) (hα : ∀ i, 0 ≤ α i) :
    ∃ v : Fin m → p.Space μ,
      (∀ i, 0 ≤ v i) ∧
      (∀ i c, p.realModular μ (c • v i) = α i * |c| ^ t i) ∧
      (Pairwise fun i j => |v i| ⊓ |v j| = 0) ∧
      ∀ j i, |f j| ⊓ |v i| = 0 := by
  obtain ⟨v, hv, _, _, hprofile, hpair, hnamed⟩ :=
    exists_finite_unit_real_powerProfiles_disjoint_of_isSaturated hp D hμ hessential
      hsat hκ f t ht
  let a (i : Fin m) : ℝ := α i ^ (t i)⁻¹
  have ha (i : Fin m) : 0 ≤ a i := Real.rpow_nonneg (hα i) _
  refine ⟨fun i => a i • v i, (fun i => smul_nonneg (ha i) (hv i)), ?_, ?_, ?_⟩
  · intro i c
    have htpos : 0 < t i := zero_lt_one.trans_le
      (p.one_le_lower.trans (essentialRange_mem_Icc hessential (ht i)).1)
    rw [smul_smul, hprofile, abs_mul, abs_of_nonneg (ha i),
      Real.mul_rpow (abs_nonneg c) (ha i)]
    have hmass : a i ^ t i = α i := by
      dsimp only [a]
      rw [← Real.rpow_mul (hα i), inv_mul_cancel₀ htpos.ne', Real.rpow_one]
    rw [hmass, mul_comm]
  · intro i j hij
    exact LatticeDisjoint.smul (hv i) (hv j) (hpair hij) (a i) (a j)
  · intro j i
    have h : LatticeDisjoint |f j| (v i) := by
      simpa only [LatticeDisjoint, abs_abs] using hnamed j i
    simpa only [LatticeDisjoint, one_smul, abs_abs] using
      LatticeDisjoint.smul (abs_nonneg (f j)) (hv i) h 1 (a i)

/-- A finite disjoint weighted family realizes its atomic power sum
exactly, including signed and zero scalar tests. -/
theorem realModular_sum_of_weighted_powerProfiles
    {ι : Type*} [Fintype ι] (v : ι → p.Space μ) (t α : ι → ℝ)
    (hprofile : ∀ i c, p.realModular μ (c • v i) = α i * |c| ^ t i)
    (hpair : Pairwise fun i j => |v i| ⊓ |v j| = 0) (c : ℝ) :
    p.realModular μ (c • ∑ i, v i) = ∑ i, α i * |c| ^ t i := by
  classical
  rw [Finset.smul_sum]
  simpa only [hprofile]
    using p.realModular_finset_smul_sum_of_pairwise μ v (fun _ => c) hpair Finset.univ

/-- Every finite atomic power sum with essential exponents and nonnegative
masses is realized by a positive vector orthogonal to the named family.
Its original unit-ball bound is exactly the total-mass bound. -/
theorem exists_positive_atomic_powerProfile_disjoint_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ)
    {m : ℕ} (t α : Fin m → ℝ) (ht : ∀ i, t i ∈ K) (hα : ∀ i, 0 ≤ α i) :
    ∃ v : p.Space μ, 0 ≤ v ∧
      (∀ c : ℝ, p.realModular μ (c • v) = ∑ i, α i * |c| ^ t i) ∧
      (∀ j, |f j| ⊓ |v| = 0) ∧
      p.realModular μ v = ∑ i, α i ∧
      (‖v‖ ≤ 1 ↔ ∑ i, α i ≤ 1) := by
  classical
  obtain ⟨v, hv, hprofile, hpair, hnamed⟩ :=
    exists_finite_weighted_powerProfiles_disjoint_of_isSaturated hp D hμ hessential
      hsat hκ f t α ht hα
  have hnonneg : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  have hcurve (c : ℝ) := realModular_sum_of_weighted_powerProfiles v t α hprofile hpair c
  have hmass : p.realModular μ (∑ i, v i) = ∑ i, α i := by
    simpa only [one_smul, abs_one, Real.one_rpow, mul_one] using hcurve 1
  refine ⟨∑ i, v i, hnonneg, hcurve, ?_, hmass, ?_⟩
  · intro j
    letI : RealBanachLattice (p.Space μ) :=
      { toCompleteSpace := inferInstance
        toIsOrderedAddMonoid := inferInstance
        toIsOrderedModule := inferInstance
        toHasSolidNorm := inferInstance }
    exact LatticeDisjoint.sum_right_of_pairwise (f j) v hpair (hnamed j) Finset.univ
  · rw [p.norm_le_one_iff_realModular_le_one, hmass]

end ConditionalKernelsNondividing
