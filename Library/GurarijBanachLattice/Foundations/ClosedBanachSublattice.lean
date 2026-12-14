import GurarijBanachLattice.Foundations.LatticeEmbedding
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Closed Banach sublattices

This file packages a norm-closed real linear subspace that is closed under
lattice absolute value.  It also constructs the smallest such subspace
containing an arbitrary set.  This is the ambient Banach-lattice carrier
needed when a raw unit-ball substructure is not itself the full unit ball of
a model.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

/-- A norm-closed real linear subspace closed under lattice absolute value. -/
structure ClosedBanachSublattice (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] where
  toClosedSubmodule : ClosedSubmodule ℝ E
  latticeAbs_mem' : ∀ {point : E}, point ∈ toClosedSubmodule →
    |point| ∈ toClosedSubmodule

namespace ClosedBanachSublattice

variable {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

instance : SetLike (ClosedBanachSublattice E) E where
  coe S := S.toClosedSubmodule
  coe_injective' := by
    intro S T h
    cases S
    cases T
    simp_all only [mk.injEq]
    exact SetLike.coe_injective h

instance : PartialOrder (ClosedBanachSublattice E) :=
  PartialOrder.ofSetLike (ClosedBanachSublattice E) E

theorem latticeAbs_mem (S : ClosedBanachSublattice E)
    {point : E} (pointMem : point ∈ S) : |point| ∈ S :=
  S.latticeAbs_mem' pointMem

/-- The smallest closed Banach sublattice containing `points`. -/
def generated (points : Set E) : ClosedBanachSublattice E where
  toClosedSubmodule := sInf
    {S : ClosedSubmodule ℝ E |
      points ⊆ S ∧ ∀ {point : E}, point ∈ S → |point| ∈ S}
  latticeAbs_mem' := by
    intro point pointMem
    rw [ClosedSubmodule.mem_sInf] at pointMem ⊢
    intro S hS
    exact hS.2 (pointMem S hS)

theorem subset_generated (points : Set E) :
    points ⊆ generated points := by
  intro point pointMem
  change point ∈ (generated points).toClosedSubmodule
  change point ∈ sInf
    {S : ClosedSubmodule ℝ E |
      points ⊆ S ∧ ∀ {point : E}, point ∈ S → |point| ∈ S}
  rw [ClosedSubmodule.mem_sInf]
  intro S hS
  exact hS.1 pointMem

/-- Minimality of the generated closed Banach sublattice. -/
theorem generated_minimal {points : Set E}
    (S : ClosedBanachSublattice E) (contains : points ⊆ S) :
    generated points ≤ S := by
  intro point pointMem
  exact ClosedSubmodule.mem_sInf.mp pointMem S.toClosedSubmodule
    ⟨contains, fun {_} h ↦ S.latticeAbs_mem h⟩

/-- The underlying normed linear space of a closed Banach sublattice. -/
abbrev Space (S : ClosedBanachSublattice E) : Type u :=
  S.toClosedSubmodule.toSubmodule

instance spaceLattice (S : ClosedBanachSublattice E) : Lattice S.Space :=
  Subtype.lattice
    (by
      intro left right leftMem rightMem
      rw [sup_eq_half_smul_add_add_abs_sub]
      exact S.toClosedSubmodule.smul_mem _
        (S.toClosedSubmodule.add_mem
          (S.toClosedSubmodule.add_mem leftMem rightMem)
          (S.latticeAbs_mem
            (S.toClosedSubmodule.sub_mem rightMem leftMem))))
    (by
      intro left right leftMem rightMem
      rw [inf_eq_half_smul_add_sub_abs_sub]
      exact S.toClosedSubmodule.smul_mem _
        (S.toClosedSubmodule.sub_mem
          (S.toClosedSubmodule.add_mem leftMem rightMem)
          (S.latticeAbs_mem
            (S.toClosedSubmodule.sub_mem rightMem leftMem))))

/-- The inherited real Banach-lattice structure on a closed Banach
sublattice. -/
@[reducible] def spaceRealBanachLattice
    (S : ClosedBanachSublattice E) : RealBanachLattice S.Space := {
  toCompleteSpace := by
    apply IsComplete.completeSpace_coe
    exact S.toClosedSubmodule.isClosed.isComplete
  toIsOrderedAddMonoid := {
    add_le_add_left := by
      intro left right hab point
      change left.1 + point.1 ≤ right.1 + point.1
      change left.1 ≤ right.1 at hab
      exact add_le_add_left hab point.1
  }
  toIsOrderedModule := {
    toPosSMulMono := {
      smul_le_smul_of_nonneg_left := by
        intro scalar hscalar left right hab
        change (scalar • left.1 : E) ≤ scalar • right.1
        change left.1 ≤ right.1 at hab
        exact smul_le_smul_of_nonneg_left hab hscalar
    }
    toSMulPosMono := {
      smul_le_smul_of_nonneg_right := by
        intro point hpoint left right hab
        change (left • point.1 : E) ≤ right • point.1
        change (0 : E) ≤ point.1 at hpoint
        exact smul_le_smul_of_nonneg_right hab hpoint
    }
  }
  toHasSolidNorm := {
    solid := by
      intro left right h
      apply HasSolidNorm.solid (α := E)
      exact h
  }
}

/-- The canonical lattice-isometric inclusion into the ambient Banach
lattice. -/
def inclusion (S : ClosedBanachSublattice E) :
    LatticeLinearIsometry S.Space E where
  toLinearIsometry := LinearIsometry.mk
    (Submodule.subtype S.toClosedSubmodule.toSubmodule) (fun _ ↦ rfl)
  map_latticeAbs' := fun _ ↦ rfl

@[simp]
theorem inclusion_apply (S : ClosedBanachSublattice E) (point : S.Space) :
    S.inclusion point = point.1 := rfl

end ClosedBanachSublattice

end

end GurarijBanachLattice
