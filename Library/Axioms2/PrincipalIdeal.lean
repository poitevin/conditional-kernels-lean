import Axioms2.PrincipalBand
import GurarijBanachLattice.Foundations.LatticeIdeal
import GurarijBanachLattice.Foundations.OrderUnitGauge

/-! The bounded principal ideal, with its inherited lattice and norm. -/

namespace Axioms2

open GurarijBanachLattice Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

/-- Vectors dominated in absolute value by a scalar multiple of the generator. -/
abbrev PrincipalIdealSpace (u : E) := (LatticeIdeal.principal u).toSubmodule

instance (u : E) : Lattice (PrincipalIdealSpace u) :=
  Subtype.lattice
    (by
      intro x y hx hy
      let I := LatticeIdeal.principal u
      change x ∈ I at hx
      change y ∈ I at hy
      change x ⊔ y ∈ I
      rw [GurarijBanachLattice.sup_eq_half_smul_add_add_abs_sub]
      exact I.toSubmodule.smul_mem _ (I.toSubmodule.add_mem
        (I.toSubmodule.add_mem hx hy) (I.abs_mem (I.toSubmodule.sub_mem hy hx))))
    (by
      intro x y hx hy
      let I := LatticeIdeal.principal u
      change x ∈ I at hx
      change y ∈ I at hy
      change x ⊓ y ∈ I
      rw [GurarijBanachLattice.inf_eq_half_smul_add_sub_abs_sub]
      exact I.toSubmodule.smul_mem _ (I.toSubmodule.sub_mem
        (I.toSubmodule.add_mem hx hy) (I.abs_mem (I.toSubmodule.sub_mem hy hx))))

instance (u : E) : IsOrderedAddMonoid (PrincipalIdealSpace u) where
  add_le_add_left := by
    intro x y h z
    change x.val ≤ y.val at h
    exact (add_le_add_left h z.val : x.val + z.val ≤ y.val + z.val)

instance (u : E) : IsOrderedModule ℝ (PrincipalIdealSpace u) where
  toPosSMulMono := ⟨by
    intro r hr x y h
    change x.val ≤ y.val at h
    exact (smul_le_smul_of_nonneg_left h hr : r • x.val ≤ r • y.val)⟩
  toSMulPosMono := ⟨by
    intro x hx r s h
    change (0 : E) ≤ x.val at hx
    exact (smul_le_smul_of_nonneg_right h hx : r • x.val ≤ s • x.val)⟩

instance (u : E) [HasSolidNorm E] : HasSolidNorm (PrincipalIdealSpace u) where
  solid {_ _} h := HasSolidNorm.solid (α := E) h

/-- The generator belongs to its own principal ideal. -/
def principalIdealUnit (u : E) : PrincipalIdealSpace u :=
  ⟨u, LatticeIdeal.generator_mem_principal u⟩

theorem isStrongOrderUnit_principalIdealUnit {u : E} (hu : 0 ≤ u) :
    IsStrongOrderUnit (principalIdealUnit u) := by
  refine ⟨hu, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := x.property
  refine ⟨c + 1, by positivity, ?_⟩
  change |x.val| ≤ (c + 1) • u
  rw [abs_of_nonneg hu] at hx
  exact hx.trans (smul_le_smul_of_nonneg_right (by linarith) hu)

/-- The principal ideal lies in the principal band of its generator. -/
theorem principalIdeal_subset_principalBand (u : E) :
    (LatticeIdeal.principal u : Set E) ⊆ principalBand u := by
  intro x hx
  obtain ⟨c, hc, hx⟩ := hx
  apply principalBand_solid (majorant := c • |u|)
  · simpa only [abs_of_nonneg (smul_nonneg hc (abs_nonneg u))] using hx
  · apply mem_principalBand_iff.mpr
    intro z hz
    have habs : LatticeDisjoint |u| |z| := by
      simpa only [LatticeDisjoint, abs_abs] using hz.symm
    have hmul := habs.smul (abs_nonneg u) (abs_nonneg z) c 1
    simpa only [one_smul, LatticeDisjoint, abs_abs] using hmul

/-- Truncations in the principal ideal approximate every vector in the
principal band in the original norm. -/
theorem closure_principalIdeal_eq_principalBand [HasSolidNorm E] [CompleteSpace E]
    (h : DisjointSequencesAreNormNull E) {u : E} (hu : 0 ≤ u) :
    closure (LatticeIdeal.principal u : Set E) = principalBand u := by
  letI := conditionallyCompleteLatticeOfDisjointSequences h
  letI : RealBanachLattice E :=
    { toCompleteSpace := inferInstance
      toIsOrderedAddMonoid := inferInstance
      toIsOrderedModule := inferInstance
      toHasSolidNorm := inferInstance }
  apply Set.Subset.antisymm
  · exact closure_minimal (principalIdeal_subset_principalBand u) (by
      rw [← principalBandSublattice_coe hu]
      exact (principalBandSublattice u hu).toClosedSubmodule.isClosed)
  · intro x hxb
    have hp : x⁺ ∈ principalBand u := principalBand_solid (LatticeDisjoint.abs_posPart_le x) hxb
    have hn : x⁻ ∈ principalBand u := principalBand_solid (LatticeDisjoint.abs_negPart_le x) hxb
    let q (n : ℕ) := (x⁺ ⊓ (n : ℝ) • u) - (x⁻ ⊓ (n : ℝ) • u)
    have hq : Tendsto q atTop (𝓝 x) := by
      simpa only [posPart_sub_negPart] using
        (tendsto_principalBand_truncations h hu (posPart_nonneg x) hp).sub
          (tendsto_principalBand_truncations h hu (negPart_nonneg x) hn)
    have hmem (y : E) (hy : 0 ≤ y) (n : ℕ) : y ⊓ (n : ℝ) • u ∈ LatticeIdeal.principal u := by
      refine ⟨n, by positivity, ?_⟩
      rw [abs_of_nonneg hu, abs_of_nonneg (le_inf hy (smul_nonneg (by positivity) hu))]
      exact inf_le_right
    exact mem_closure_of_tendsto hq (Eventually.of_forall fun n =>
      (LatticeIdeal.principal u).toSubmodule.sub_mem
        (hmem _ (posPart_nonneg x) n) (hmem _ (negPart_nonneg x) n))

end
end Axioms2
