import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Banach-lattice foundations

This file records the Mathlib typeclass vocabulary used for real Banach
lattices.  It begins with small API checks; later passes should replace these
checks with the bounded language and term semantics needed by the manuscript.
-/

namespace GurarijBanachLattice

/-! ## The ambient real Banach-lattice class -/

/-- The exact Mathlib assumptions used in this project for a real Banach
lattice.  `NormedAddCommGroup`, `NormedSpace ℝ`, and `Lattice` provide the
ambient normed real vector space and lattice.  This class adds completeness,
translation invariance of the order, compatibility with nonnegative real
scalars, and solidity of the norm.

Mathlib currently has the ingredients but no single bundled Banach-lattice
class.  Keeping the three data-bearing structures as explicit parameters
avoids introducing a competing norm, vector-space, or lattice structure. -/
class RealBanachLattice (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] : Prop
    extends CompleteSpace E, IsOrderedAddMonoid E, IsOrderedModule ℝ E,
      HasSolidNorm E

/-- The real line is the basic real Banach lattice. -/
instance instRealRealBanachLattice : RealBanachLattice ℝ where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The supremum norm on a finite product is solid when the coordinate norm
is solid. -/
instance instPiHasSolidNorm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] :
    HasSolidNorm (ι → E) where
  solid {x y} hxy := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i
    exact (HasSolidNorm.solid (hxy i)).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp le_rfl i)

/-- Finite products of real Banach lattices, equipped with the supremum norm
and coordinatewise order, are real Banach lattices. -/
instance instPiRealBanachLattice {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E] : RealBanachLattice (ι → E) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid :=
    { add_le_add_left := fun _ _ hab c i => add_le_add_left (hab i) (c i) }
  toIsOrderedModule :=
    { toPosSMulMono :=
        { smul_le_smul_of_nonneg_left := by
            intro a ha b₁ b₂ hab i
            exact smul_le_smul_of_nonneg_left (hab i) ha }
      toSMulPosMono :=
        { smul_le_smul_of_nonneg_right := by
            intro b hb a₁ a₂ hab i
            exact smul_le_smul_of_nonneg_right hab (hb i) } }
  toHasSolidNorm := inferInstance

/-- The supremum-norm product of two real Banach lattices is a real Banach
lattice.  Unlike the finite-Pi instance, this also covers heterogeneous
products such as `E × ℝ`. -/
instance instProdHasSolidNorm {E F : Type*}
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F] :
    HasSolidNorm (E × F) where
  solid {x y} hxy := by
    rw [Prod.norm_def, Prod.norm_def]
    apply max_le_max
    · apply HasSolidNorm.solid
      exact hxy.1
    · apply HasSolidNorm.solid
      exact hxy.2

/-- Heterogeneous finite products inherit the coordinatewise Banach-lattice
structure and the supremum norm. -/
instance instProdRealBanachLattice {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [RealBanachLattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [RealBanachLattice F] : RealBanachLattice (E × F) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid :=
    { add_le_add_left := fun _ _ hab c =>
        ⟨add_le_add_left hab.1 c.1, add_le_add_left hab.2 c.2⟩ }
  toIsOrderedModule :=
    { toPosSMulMono :=
        { smul_le_smul_of_nonneg_left := by
            intro a ha b₁ b₂ hab
            exact ⟨smul_le_smul_of_nonneg_left hab.1 ha,
              smul_le_smul_of_nonneg_left hab.2 ha⟩ }
      toSMulPosMono :=
        { smul_le_smul_of_nonneg_right := by
            intro b hb a₁ a₂ hab
            exact ⟨smul_le_smul_of_nonneg_right hab (hb.1),
              smul_le_smul_of_nonneg_right hab (hb.2)⟩ } }
  toHasSolidNorm := inferInstance

example : RealBanachLattice ℝ := inferInstance

example (n : ℕ) : RealBanachLattice (Fin n → ℝ) := inferInstance

section NormedLattice

variable {E : Type*}
  [NormedAddCommGroup E]
  [Lattice E]
  [IsOrderedAddMonoid E]
  [HasSolidNorm E]

/-- In Mathlib's normed-lattice vocabulary, lattice absolute value preserves
the norm.  This is the first smoke test for the intended Banach-lattice API. -/
theorem norm_latticeAbs_eq (x : E) : ‖|x|‖ = ‖x‖ :=
  norm_abs_eq_norm x

/-- Lattice absolute value is nonexpansive in the ambient norm. -/
theorem norm_latticeAbs_sub_le (x y : E) : ‖|x| - |y|‖ ≤ ‖x - y‖ :=
  norm_abs_sub_abs x y

/-- Lattice absolute value is `1`-Lipschitz. -/
theorem lipschitzWith_latticeAbs : LipschitzWith 1 (fun x : E => |x|) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact norm_latticeAbs_sub_le x y

/-- The joint modulus used for the binary supremum symbol. -/
theorem dist_sup_le_add_dist (x₁ x₂ y₁ y₂ : E) :
    dist (x₁ ⊔ x₂) (y₁ ⊔ y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := by
  simpa only [dist_eq_norm] using norm_sup_sub_sup_le_add_norm x₁ x₂ y₁ y₂

/-- The joint modulus used for the binary infimum symbol. -/
theorem dist_inf_le_add_dist (x₁ x₂ y₁ y₂ : E) :
    dist (x₁ ⊓ x₂) (y₁ ⊓ y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := by
  simpa only [dist_eq_norm] using norm_inf_sub_inf_le_add_norm x₁ x₂ y₁ y₂

/-- Positive part is `1`-Lipschitz. -/
theorem lipschitzWith_latticePosPart : LipschitzWith 1 (posPart : E → E) :=
  lipschitzWith_posPart

/-- Negative part is `1`-Lipschitz. -/
theorem lipschitzWith_latticeNegPart : LipschitzWith 1 (negPart : E → E) :=
  lipschitzWith_negPart

/-- A useful coarse output-radius bound for supremum. -/
theorem norm_latticeSup_le (x y : E) : ‖x ⊔ y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_sup_le_add x y

/-- A useful coarse output-radius bound for infimum. -/
theorem norm_latticeInf_le (x y : E) : ‖x ⊓ y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_inf_le_add x y

end NormedLattice

section OrderedRealVectorLattice

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [Lattice E]
  [IsOrderedAddMonoid E]
  [IsOrderedModule ℝ E]

omit [IsOrderedModule ℝ E] in
/-- The manuscript's supremum identity, in the orientation supplied by
Mathlib's lattice-ordered additive-group API. -/
theorem sup_eq_half_smul_add_add_abs_sub (x y : E) :
    x ⊔ y = (2⁻¹ : ℝ) • (x + y + |y - x|) :=
  sup_eq_half_smul_add_add_abs_sub' ℝ x y

omit [IsOrderedModule ℝ E] in
/-- The companion infimum identity. -/
theorem inf_eq_half_smul_add_sub_abs_sub (x y : E) :
    x ⊓ y = (2⁻¹ : ℝ) • (x + y - |y - x|) :=
  inf_eq_half_smul_add_sub_abs_sub' ℝ x y

omit [IsOrderedAddMonoid E] in
/-- Nonnegative real scalar multiplication preserves lattice supremum. -/
theorem smul_latticeSup_of_nonneg (c : ℝ) (hc : 0 ≤ c) (x y : E) :
    c • (x ⊔ y) = c • x ⊔ c • y := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · let e : E ≃o E := OrderIso.smulRight (lt_of_le_of_ne hc (Ne.symm hc0))
    exact e.map_sup x y

omit [IsOrderedAddMonoid E] in
/-- Nonnegative real scalar multiplication preserves lattice infimum. -/
theorem smul_latticeInf_of_nonneg (c : ℝ) (hc : 0 ≤ c) (x y : E) :
    c • (x ⊓ y) = c • x ⊓ c • y := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · let e : E ≃o E := OrderIso.smulRight (lt_of_le_of_ne hc (Ne.symm hc0))
    exact e.map_inf x y

omit [IsOrderedAddMonoid E] in
/-- Lattice absolute value commutes with nonnegative real scalars. -/
theorem latticeAbs_smul_of_nonneg (c : ℝ) (hc : 0 ≤ c) (x : E) :
    |c • x| = c • |x| := by
  rw [abs, ← smul_neg, ← smul_latticeSup_of_nonneg c hc]
  rfl

omit [IsOrderedAddMonoid E] in
/-- Lattice absolute value commutes with arbitrary real scalar
multiplication. -/
theorem latticeAbs_smul_real (scalar : ℝ) (point : E) :
    |scalar • point| = |scalar| • |point| := by
  by_cases scalarNonnegative : 0 ≤ scalar
  · rw [abs_of_nonneg scalarNonnegative,
      latticeAbs_smul_of_nonneg scalar scalarNonnegative]
  · have scalarNonpositive : scalar ≤ 0 := le_of_not_ge scalarNonnegative
    calc
      |scalar • point| = |- (scalar • point)| := (abs_neg _).symm
      _ = |(-scalar) • point| := by rw [neg_smul]
      _ = (-scalar) • |point| :=
        latticeAbs_smul_of_nonneg (-scalar)
          (neg_nonneg.2 scalarNonpositive) point
      _ = |scalar| • |point| := by rw [abs_of_nonpos scalarNonpositive]

end OrderedRealVectorLattice

end GurarijBanachLattice
