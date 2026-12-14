import GurarijBanachLattice.Foundations.BanachLattice

/-!
# Lattice disjointness

This file gives the order-theoretic notion of disjoint vectors a foundational
home, together with the elementary domination lemmas used by principal bands.
-/

namespace GurarijBanachLattice

noncomputable section

/-- Two vectors in a vector lattice are disjoint when the infimum of their
lattice absolute values is zero. -/
def LatticeDisjoint {E : Type*} [AddCommGroup E] [Lattice E]
    (left right : E) : Prop :=
  |left| ⊓ |right| = 0

namespace LatticeDisjoint

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- Lattice disjointness is symmetric. -/
theorem symm {x y : E} (h : LatticeDisjoint x y) :
    LatticeDisjoint y x := by
  unfold LatticeDisjoint at h ⊢
  rwa [inf_comm]

variable [IsOrderedAddMonoid E]

/-- Decreasing the absolute value of the left member preserves
disjointness. -/
theorem of_abs_le_left {x bound y : E}
    (domination : |x| ≤ |bound|) (disjoint : LatticeDisjoint bound y) :
    LatticeDisjoint x y := by
  unfold LatticeDisjoint at disjoint ⊢
  apply le_antisymm
  · exact (inf_le_inf domination le_rfl).trans_eq disjoint
  · exact le_inf (abs_nonneg _) (abs_nonneg _)

/-- Decreasing the absolute value of the right member preserves
disjointness. -/
theorem of_abs_le_right {x y bound : E}
    (domination : |y| ≤ |bound|) (disjoint : LatticeDisjoint x bound) :
    LatticeDisjoint x y :=
  (disjoint.symm.of_abs_le_left domination).symm

/-- A vector disjoint from itself must vanish. -/
theorem eq_zero_of_self {x : E} (disjoint : LatticeDisjoint x x) :
    x = 0 := by
  have absZero : |x| = 0 := by
    simpa only [LatticeDisjoint, inf_idem] using disjoint
  apply le_antisymm
  · exact (le_abs_self x).trans_eq absZero
  · exact neg_nonpos.mp ((neg_le_abs x).trans_eq absZero)

@[simp]
theorem zero_left (x : E) : LatticeDisjoint 0 x := by
  unfold LatticeDisjoint
  rw [abs_zero]
  exact inf_eq_left.mpr (abs_nonneg x)

@[simp]
theorem zero_right (x : E) : LatticeDisjoint x 0 :=
  (zero_left x).symm

omit [IsOrderedAddMonoid E] in
@[simp]
theorem neg_left {x y : E} :
    LatticeDisjoint (-x) y ↔ LatticeDisjoint x y := by
  unfold LatticeDisjoint
  rw [abs_neg]

omit [IsOrderedAddMonoid E] in
@[simp]
theorem neg_right {x y : E} :
    LatticeDisjoint x (-y) ↔ LatticeDisjoint x y := by
  unfold LatticeDisjoint
  rw [abs_neg]

/-- The positive and negative parts of a vector are lattice-disjoint. -/
theorem posPart_negPart (x : E) : LatticeDisjoint x⁺ x⁻ := by
  unfold LatticeDisjoint
  rw [abs_of_nonneg (posPart_nonneg x),
    abs_of_nonneg (negPart_nonneg x), posPart_inf_negPart_eq_zero]

/-- The absolute value of the positive part lies below the absolute value of
the original vector. -/
theorem abs_posPart_le (x : E) : |x⁺| ≤ |x| := by
  rw [abs_of_nonneg (posPart_nonneg x), ← posPart_add_negPart x]
  exact le_add_of_nonneg_right (negPart_nonneg x)

/-- The absolute value of the negative part lies below the absolute value of
the original vector. -/
theorem abs_negPart_le (x : E) : |x⁻| ≤ |x| := by
  rw [abs_of_nonneg (negPart_nonneg x), ← posPart_add_negPart x]
  exact le_add_of_nonneg_left (posPart_nonneg x)

/-- The absolute value of the difference of two nonnegative disjoint vectors
is their sum. -/
theorem abs_sub_eq_add {x y : E} (xNonnegative : 0 ≤ x)
    (yNonnegative : 0 ≤ y) (disjoint : LatticeDisjoint x y) :
    |x - y| = x + y := by
  have infZero : x ⊓ y = 0 := by
    unfold LatticeDisjoint at disjoint
    simpa only [abs_of_nonneg xNonnegative,
      abs_of_nonneg yNonnegative] using disjoint
  have addEqSup : x + y = x ⊔ y := by
    have infAddSup := inf_add_sup x y
    rw [infZero, zero_add] at infAddSup
    exact infAddSup.symm
  calc
    |x - y| = y ⊔ x - y ⊓ x :=
      (sup_sub_inf_eq_abs_sub y x).symm
    _ = x ⊔ y - x ⊓ y := by rw [sup_comm, inf_comm]
    _ = x + y := by rw [infZero, sub_zero, ← addEqSup]

section OrderedRealVectorLattice

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

/-- Lattice absolute value of a scalar multiple of a nonnegative vector. -/
theorem abs_smul_of_nonnegative (c : ℝ) {x : F} (hx : 0 ≤ x) :
    |c • x| = |c| • x := by
  by_cases hc : 0 ≤ c
  · rw [latticeAbs_smul_of_nonneg c hc, abs_of_nonneg hc,
      abs_of_nonneg hx]
  · have hc' : 0 ≤ -c := neg_nonneg.mpr (le_of_not_ge hc)
    rw [show c • x = -((-c) • x) by simp, abs_neg,
      latticeAbs_smul_of_nonneg (-c) hc', abs_of_nonneg hx,
      abs_of_nonpos (le_of_not_ge hc)]

private theorem inf_smul_eq_zero {a b : ℝ} {x y : F}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ⊓ y = 0) :
    (a • x) ⊓ (b • y) = 0 := by
  have hac : a ≤ a + b := le_add_of_nonneg_right hb
  have hbc : b ≤ a + b := le_add_of_nonneg_left ha
  apply le_antisymm
  · calc
      (a • x) ⊓ (b • y) ≤
          ((a + b) • x) ⊓ ((a + b) • y) := by
        apply inf_le_inf
        · exact smul_le_smul_of_nonneg_right hac hx
        · exact smul_le_smul_of_nonneg_right hbc hy
      _ = (a + b) • (x ⊓ y) := by
        rw [smul_latticeInf_of_nonneg (a + b) (add_nonneg ha hb)]
      _ = 0 := by rw [hxy, smul_zero]
  · exact le_inf (smul_nonneg ha hx) (smul_nonneg hb hy)

/-- Arbitrary real scalar multiples of nonnegative lattice-disjoint vectors
remain lattice-disjoint. -/
theorem smul {x y : F} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : LatticeDisjoint x y) (a b : ℝ) :
    LatticeDisjoint (a • x) (b • y) := by
  unfold LatticeDisjoint at hxy ⊢
  rw [abs_smul_of_nonnegative a hx, abs_smul_of_nonnegative b hy]
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at hxy
  exact inf_smul_eq_zero (abs_nonneg a) (abs_nonneg b) hx hy hxy

end OrderedRealVectorLattice

end LatticeDisjoint

end

end GurarijBanachLattice
