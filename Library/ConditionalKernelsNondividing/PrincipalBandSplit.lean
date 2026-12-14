import ConditionalKernelsNondividing.ParameterBand
import GurarijBanachLattice.FiniteDimensional.AtomicCoordinates
import Nakano.Analysis.LuxemburgComplete

/-! Supported/fresh source decomposition with absolute domination.
The finite positive generator sum is a covering anchor for the split. -/

namespace ConditionalKernelsNondividing

open GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

theorem exists_dominated_principalBand_split (a z : p.Space μ) :
    ∃ zs zf : p.Space μ, z = zs + zf ∧ zs ∈ principalBand a ∧
      |a| ⊓ |zf| = 0 ∧ |zs| ⊓ |zf| = 0 ∧ |zs| ≤ |z| ∧ |zf| ≤ |z| := by
  obtain ⟨zs, hzs, hres, _, _⟩ := exists_parameterBand_parts ({a} : Set (p.Space μ)) z
  let zf : p.Space μ := z - zs
  have hsum : z = zs + zf := by dsimp only [zf]; abel
  have hdisj : |zs| ⊓ |zf| = 0 := hzs hres
  have ha : |a| ⊓ |zf| = 0 := (hres (by simp : a ∈ ({a} : Set (p.Space μ)))).symm
  have habs : |z| = |zs| + |zf| := by
    letI : RealBanachLattice (p.Space μ) :=
      { toCompleteSpace := inferInstance
        toIsOrderedAddMonoid := inferInstance
        toIsOrderedModule := inferInstance
        toHasSolidNorm := inferInstance }
    rw [hsum]
    exact LatticeDisjoint.abs_add hdisj
  refine ⟨zs, zf, hsum, hzs, ha, hdisj, ?_, ?_⟩
  · rw [habs]
    exact le_add_of_nonneg_right (abs_nonneg zf)
  · rw [habs]
    exact le_add_of_nonneg_left (abs_nonneg zs)

/-- Positivity makes the sum cover every generator; pairwise
disjointness is not needed for this source decomposition. -/
theorem exists_dominated_generatorBand_split {ι : Type*} [Fintype ι]
    (a : ι → p.Space μ) (ha : ∀ i, 0 ≤ a i) (z : p.Space μ) :
    ∃ zs zf : p.Space μ, z = zs + zf ∧ zs ∈ principalBand (∑ i, a i) ∧
      (∀ i, |a i| ⊓ |zf| = 0) ∧ |zs| ⊓ |zf| = 0 ∧ |zs| ≤ |z| ∧ |zf| ≤ |z| := by
  obtain ⟨zs, zf, hsum, hband, hcover, hdisj, hdoms, hdomf⟩ :=
    exists_dominated_principalBand_split (∑ i, a i) z
  refine ⟨zs, zf, hsum, hband, ?_, hdisj, hdoms, hdomf⟩
  intro i
  have hle : |a i| ≤ |∑ j, a j| := by
    rw [abs_of_nonneg (ha i), abs_of_nonneg (Finset.sum_nonneg (fun j _ => ha j))]
    exact Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  exact LatticeDisjoint.of_abs_le_left hle hcover

end ConditionalKernelsNondividing
