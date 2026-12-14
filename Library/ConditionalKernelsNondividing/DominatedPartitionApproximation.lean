import ConditionalKernelsNondividing.SimpleFiberPartitions
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates
import Nakano.Analysis.LuxemburgComplete

/-! Absolute-value dominated partition approximants retain the norm
bound after adjoining any disjoint fresh vector. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
open scoped BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

theorem exists_tendsto_dominated_simpleAnchorMultiples_of_mem_principalBand
    (a z : p.Space μ) (hz : z ∈ principalBand a) :
    ∃ s : ℕ → SimpleFunc Ω ℝ, ∃ u : ℕ → p.Space μ,
      (∀ n, ((u n).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * s n ω) ∧
      (∀ n, |u n| ≤ |z|) ∧ Tendsto u atTop (𝓝 z) := by
  obtain ⟨s, u, hs, hu, _, hlim⟩ :=
    exists_tendsto_simpleAnchorMultiples_of_mem_principalBand a z hz
  refine ⟨s, u, hu, ?_, hlim⟩
  intro n
  change |(u n).1| ≤ |z.1|
  apply AEEqFun.coeFn_le.mp
  filter_upwards [hu n, mem_principalBand_iff_ae_vanishes.mp hz,
    AEEqFun.coeFn_abs (u n).1, AEEqFun.coeFn_abs z.1] with ω huω hzω habsu habsz
  rw [habsu, habsz, huω, abs_mul]
  have hproduct : a.1 ω * (z.1 ω / a.1 ω) = z.1 ω := by
    by_cases ha : a.1 ω = 0
    · simp only [ha, hzω ha, zero_div, mul_zero]
    · field_simp
  calc
    |a.1 ω| * |s n ω| ≤ |a.1 ω| * |z.1 ω / a.1 ω| :=
      mul_le_mul_of_nonneg_left (hs n ω) (abs_nonneg _)
    _ = |z.1 ω| := by rw [← abs_mul, hproduct]

/-- The same finite-fiber construction retains absolute domination by
the supported source vector, stronger than its norm bound alone. -/
theorem exists_dominated_finitePartitionApproximation
    {m : ℕ} (a : Fin m → p.Space μ) (ha : ∀ i, 0 ≤ a i)
    (z : p.Space μ) (hz : z ∈ principalBand (∑ i, a i)) :
    ∃ K : ℕ → ℕ, ∃ f : ∀ n, Fin m → Fin (K n) → p.Space μ,
      ∃ c : ∀ n, Fin m × Fin (K n) → ℝ, ∃ u : ℕ → p.Space μ,
        (∀ n i l, 0 ≤ f n i l) ∧
        (∀ n i, Pairwise fun l j => |f n i l| ⊓ |f n i j| = 0) ∧
        (∀ n i, ∑ l, f n i l = a i) ∧
        (∀ n, u n = ∑ j, c n j • f n j.1 j.2) ∧
        (∀ n, |u n| ≤ |z|) ∧ Tendsto u atTop (𝓝 z) := by
  classical
  obtain ⟨s, u, hu, hdom, hlim⟩ :=
    exists_tendsto_dominated_simpleAnchorMultiples_of_mem_principalBand (∑ i, a i) z hz
  let K (n : ℕ) := Fintype.card ↥(s n).range
  let f (n : ℕ) (i : Fin m) (l : Fin (K n)) := simpleFiberPartFin (a i) (s n) l
  let c (n : ℕ) (j : Fin m × Fin (K n)) := simpleFiberValueFin (s n) j.2
  refine ⟨K, f, c, u, ?_, ?_, ?_, ?_, hdom, hlim⟩
  · exact fun n i l => simpleFiberPartFin_nonneg (a i) (ha i) (s n) l
  · exact fun n i => simpleFiberPartFin_pairwise (a i) (s n)
  · exact fun n i => simpleFiberPartFin_sum (a i) (s n)
  · intro n
    let B (i : Fin m) := ∑ l, simpleFiberValueFin (s n) l • simpleFiberPartFin (a i) (s n) l
    have hA : ((∑ i, a i).1 : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i, (a i).1 ω := by
      simpa only [Submodule.coe_sum] using
        aeEqFun_coe_finset_sum μ (fun i => (a i).1) Finset.univ
    have hBsum : ((∑ i, B i).1 : Ω → ℝ) =ᵐ[μ] fun ω => ∑ i, (B i).1 ω := by
      simpa only [Submodule.coe_sum] using
        aeEqFun_coe_finset_sum μ (fun i => (B i).1) Finset.univ
    have hB : ∀ᵐ ω ∂μ, ∀ i, (B i).1 ω = (a i).1 ω * s n ω :=
      ae_all_iff.mpr fun i => ae_simpleFiberPartFin_weighted_sum (a i) (s n)
    have heq : (∑ j, c n j • f n j.1 j.2) = ∑ i, B i := by
      rw [Fintype.sum_prod_type]
    rw [heq]
    apply Subtype.ext
    apply AEEqFun.ext
    filter_upwards [hu n, hA, hBsum, hB] with ω huω hAω hBsumω hBω
    rw [huω, hAω, hBsumω]
    simp only [hBω, Finset.sum_mul]

/-- Domination of a supported approximation retains the full source
norm bound after a disjoint fresh vector is added. -/
theorem norm_add_le_of_abs_le_of_disjoint {u z v : p.Space μ}
    (huz : |u| ≤ |z|) (hzv : |z| ⊓ |v| = 0) : ‖u + v‖ ≤ ‖z + v‖ := by
  have habs : |z + v| = |z| + |v| := by
    letI : RealBanachLattice (p.Space μ) :=
      { toCompleteSpace := inferInstance
        toIsOrderedAddMonoid := inferInstance
        toIsOrderedModule := inferInstance
        toHasSolidNorm := inferInstance }
    exact LatticeDisjoint.abs_add hzv
  apply norm_le_norm_of_abs_le_abs
  rw [habs]
  exact (abs_add_le u v).trans (add_le_add huz le_rfl)

end ConditionalKernelsNondividing
