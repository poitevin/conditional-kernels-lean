import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Normed.Module.Completion
import GurarijBanachLattice.Foundations.LatticeEmbedding

/-!
# Directed algebraic limits of Banach lattices

This file begins the direct proof that the bounded unit-ball theory is
inductive.  It constructs the norm and lattice absolute value on the
algebraic direct limit of a directed system of lattice-linear isometries.
Completion is deliberately separated from this algebraic step.
-/

namespace GurarijBanachLattice

noncomputable section

universe u v

namespace DirectedLatticeLimit

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (G : ι → Type v)
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  [∀ i, Lattice (G i)]
  (transition : ∀ i j, i ≤ j → LatticeLinearIsometry (G i) (G j))
  [DirectedSystem G (fun i j h => (transition i j h).toLinearIsometry)]

/-- The underlying algebraic direct limit of the real vector spaces. -/
abbrev AlgebraicLimit :=
  DirectLimit G (fun i j h => (transition i j h).toLinearIsometry)

/-- The canonical real-linear map from a component into the algebraic
direct limit. -/
def of (i : ι) : G i →ₗ[ℝ] AlgebraicLimit G transition :=
  DirectLimit.Module.of ℝ ι G
    (fun i j h => (transition i j h).toLinearIsometry) i

@[simp]
theorem of_apply (i : ι) (point : G i) :
    of G transition i point =
      (⟦⟨i, point⟩⟧ : AlgebraicLimit G transition) :=
  rfl

@[simp]
theorem of_transition {i j : ι} (h : i ≤ j) (point : G i) :
    of G transition j (transition i j h point) =
      of G transition i point :=
  DirectLimit.Module.of_f

/-- The component norm descends to the algebraic direct limit because every
transition map is an isometry. -/
def limitNorm : AlgebraicLimit G transition → ℝ :=
  DirectLimit.lift
    (fun i j h => (transition i j h).toLinearIsometry)
    (fun _ point => ‖point‖)
    (fun _ _ _ point => (transition _ _ _).norm_map point |>.symm)

@[simp]
theorem limitNorm_of (i : ι) (point : G i) :
    limitNorm G transition (of G transition i point) = ‖point‖ :=
  rfl

/-- Positive definiteness, symmetry, and the triangle inequality descend
from a common component of the directed system. -/
def limitAddGroupNorm : AddGroupNorm (AlgebraicLimit G transition) where
  toFun := limitNorm G transition
  map_zero' := by
    rw [DirectLimit.zero_def (Classical.arbitrary ι)]
    exact norm_zero
  add_le' := by
    intro left right
    induction left, right using DirectLimit.induction₂ with
    | _ i left right =>
        simp only [← of_apply G transition, ← map_add, limitNorm_of]
        exact norm_add_le left right
  neg' := by
    intro point
    induction point using DirectLimit.induction with
    | _ i point =>
        simp only [← of_apply G transition, ← map_neg, limitNorm_of,
          norm_neg]
  eq_zero_of_map_eq_zero' := by
    intro point pointNormZero
    induction point using DirectLimit.induction with
    | _ i point =>
        rw [← of_apply G transition, limitNorm_of] at pointNormZero
        rw [norm_eq_zero.mp pointNormZero]
        exact (DirectLimit.zero_def i).symm

instance instNormedAddCommGroup :
    NormedAddCommGroup (AlgebraicLimit G transition) :=
  (limitAddGroupNorm G transition).toNormedAddCommGroup

@[simp]
theorem norm_of (i : ι) (point : G i) :
    ‖of G transition i point‖ = ‖point‖ :=
  rfl

instance instNormedSpace : NormedSpace ℝ (AlgebraicLimit G transition) where
  norm_smul_le scalar point := by
    induction point using DirectLimit.induction with
    | _ i point =>
        simp only [← of_apply G transition, ← map_smul, norm_of,
          norm_smul]
        exact le_rfl

/-- Lattice absolute value descends componentwise to the algebraic direct
limit because all transition maps preserve it. -/
def latticeAbs (point : AlgebraicLimit G transition) :
    AlgebraicLimit G transition :=
  DirectLimit.map
    (fun i j h => (transition i j h).toLinearIsometry)
    (fun i j h => (transition i j h).toLinearIsometry)
    (fun _ point => |point|)
    (fun _ _ _ point => (transition _ _ _).map_latticeAbs point)
    point

@[simp]
theorem latticeAbs_of (i : ι) (point : G i) :
    latticeAbs G transition (of G transition i point) =
      of G transition i |point| :=
  rfl

/-- Supremum reconstructed from the descended absolute-value operation. -/
def latticeSup (left right : AlgebraicLimit G transition) :
    AlgebraicLimit G transition :=
  (2⁻¹ : ℝ) •
    (left + right + latticeAbs G transition (right - left))

/-- Infimum reconstructed from the descended absolute-value operation. -/
def latticeInf (left right : AlgebraicLimit G transition) :
    AlgebraicLimit G transition :=
  (2⁻¹ : ℝ) •
    (left + right - latticeAbs G transition (right - left))

variable [∀ i, IsOrderedAddMonoid (G i)]

@[simp]
theorem latticeSup_of (i : ι) (left right : G i) :
    latticeSup G transition (of G transition i left)
        (of G transition i right) =
      of G transition i (left ⊔ right) := by
  unfold latticeSup
  rw [← map_sub, latticeAbs_of, ← map_add, ← map_add, ← map_smul,
    ← sup_eq_half_smul_add_add_abs_sub]

@[simp]
theorem latticeInf_of (i : ι) (left right : G i) :
    latticeInf G transition (of G transition i left)
        (of G transition i right) =
      of G transition i (left ⊓ right) := by
  unfold latticeInf
  rw [← map_sub, latticeAbs_of, ← map_add, ← map_sub, ← map_smul,
    ← inf_eq_half_smul_add_sub_abs_sub]

instance instMax : Max (AlgebraicLimit G transition) :=
  ⟨latticeSup G transition⟩

instance instMin : Min (AlgebraicLimit G transition) :=
  ⟨latticeInf G transition⟩

theorem latticeSup_comm (left right : AlgebraicLimit G transition) :
    left ⊔ right = right ⊔ left := by
  induction left, right using DirectLimit.induction₂ with
  | _ i left right =>
      calc
        latticeSup G transition ⟦⟨i, left⟩⟧ ⟦⟨i, right⟩⟧ =
            ⟦⟨i, left ⊔ right⟩⟧ := by
          simpa only [of_apply] using
            latticeSup_of G transition i left right
        _ = ⟦⟨i, right ⊔ left⟩⟧ := by rw [sup_comm]
        _ = latticeSup G transition ⟦⟨i, right⟩⟧ ⟦⟨i, left⟩⟧ := by
          simpa only [of_apply] using
            (latticeSup_of G transition i right left).symm

theorem latticeInf_comm (left right : AlgebraicLimit G transition) :
    left ⊓ right = right ⊓ left := by
  induction left, right using DirectLimit.induction₂ with
  | _ i left right =>
      calc
        latticeInf G transition ⟦⟨i, left⟩⟧ ⟦⟨i, right⟩⟧ =
            ⟦⟨i, left ⊓ right⟩⟧ := by
          simpa only [of_apply] using
            latticeInf_of G transition i left right
        _ = ⟦⟨i, right ⊓ left⟩⟧ := by rw [inf_comm]
        _ = latticeInf G transition ⟦⟨i, right⟩⟧ ⟦⟨i, left⟩⟧ := by
          simpa only [of_apply] using
            (latticeInf_of G transition i right left).symm

theorem latticeSup_assoc
    (first second third : AlgebraicLimit G transition) :
    first ⊔ second ⊔ third = first ⊔ (second ⊔ third) := by
  induction first, second, third using DirectLimit.induction₃ with
  | _ i first second third =>
      calc
        latticeSup G transition
            (latticeSup G transition ⟦⟨i, first⟩⟧ ⟦⟨i, second⟩⟧)
            ⟦⟨i, third⟩⟧ = ⟦⟨i, (first ⊔ second) ⊔ third⟩⟧ := by
          rw [show latticeSup G transition ⟦⟨i, first⟩⟧ ⟦⟨i, second⟩⟧ =
              ⟦⟨i, first ⊔ second⟩⟧ by
                simpa only [of_apply] using
                  latticeSup_of G transition i first second]
          simpa only [of_apply] using
            latticeSup_of G transition i (first ⊔ second) third
        _ = ⟦⟨i, first ⊔ (second ⊔ third)⟩⟧ := by rw [sup_assoc]
        _ = latticeSup G transition ⟦⟨i, first⟩⟧
            (latticeSup G transition ⟦⟨i, second⟩⟧ ⟦⟨i, third⟩⟧) := by
          rw [show latticeSup G transition ⟦⟨i, second⟩⟧ ⟦⟨i, third⟩⟧ =
              ⟦⟨i, second ⊔ third⟩⟧ by
                simpa only [of_apply] using
                  latticeSup_of G transition i second third]
          simpa only [of_apply] using
            (latticeSup_of G transition i first (second ⊔ third)).symm

theorem latticeInf_assoc
    (first second third : AlgebraicLimit G transition) :
    first ⊓ second ⊓ third = first ⊓ (second ⊓ third) := by
  induction first, second, third using DirectLimit.induction₃ with
  | _ i first second third =>
      calc
        latticeInf G transition
            (latticeInf G transition ⟦⟨i, first⟩⟧ ⟦⟨i, second⟩⟧)
            ⟦⟨i, third⟩⟧ = ⟦⟨i, (first ⊓ second) ⊓ third⟩⟧ := by
          rw [show latticeInf G transition ⟦⟨i, first⟩⟧ ⟦⟨i, second⟩⟧ =
              ⟦⟨i, first ⊓ second⟩⟧ by
                simpa only [of_apply] using
                  latticeInf_of G transition i first second]
          simpa only [of_apply] using
            latticeInf_of G transition i (first ⊓ second) third
        _ = ⟦⟨i, first ⊓ (second ⊓ third)⟩⟧ := by rw [inf_assoc]
        _ = latticeInf G transition ⟦⟨i, first⟩⟧
            (latticeInf G transition ⟦⟨i, second⟩⟧ ⟦⟨i, third⟩⟧) := by
          rw [show latticeInf G transition ⟦⟨i, second⟩⟧ ⟦⟨i, third⟩⟧ =
              ⟦⟨i, second ⊓ third⟩⟧ by
                simpa only [of_apply] using
                  latticeInf_of G transition i second third]
          simpa only [of_apply] using
            (latticeInf_of G transition i first (second ⊓ third)).symm

theorem latticeSup_inf_self
    (left right : AlgebraicLimit G transition) :
    left ⊔ left ⊓ right = left := by
  induction left, right using DirectLimit.induction₂ with
  | _ i left right =>
      calc
        latticeSup G transition ⟦⟨i, left⟩⟧
            (latticeInf G transition ⟦⟨i, left⟩⟧ ⟦⟨i, right⟩⟧) =
            latticeSup G transition ⟦⟨i, left⟩⟧
              ⟦⟨i, left ⊓ right⟩⟧ := by
          rw [show latticeInf G transition ⟦⟨i, left⟩⟧ ⟦⟨i, right⟩⟧ =
              ⟦⟨i, left ⊓ right⟩⟧ by
                simpa only [of_apply] using
                  latticeInf_of G transition i left right]
        _ = ⟦⟨i, left ⊔ (left ⊓ right)⟩⟧ := by
          simpa only [of_apply] using
            latticeSup_of G transition i left (left ⊓ right)
        _ = ⟦⟨i, left⟩⟧ := by rw [sup_inf_self]

theorem latticeInf_sup_self
    (left right : AlgebraicLimit G transition) :
    left ⊓ (left ⊔ right) = left := by
  induction left, right using DirectLimit.induction₂ with
  | _ i left right =>
      calc
        latticeInf G transition ⟦⟨i, left⟩⟧
            (latticeSup G transition ⟦⟨i, left⟩⟧ ⟦⟨i, right⟩⟧) =
            latticeInf G transition ⟦⟨i, left⟩⟧
              ⟦⟨i, left ⊔ right⟩⟧ := by
          rw [show latticeSup G transition ⟦⟨i, left⟩⟧ ⟦⟨i, right⟩⟧ =
              ⟦⟨i, left ⊔ right⟩⟧ by
                simpa only [of_apply] using
                  latticeSup_of G transition i left right]
        _ = ⟦⟨i, left ⊓ (left ⊔ right)⟩⟧ := by
          simpa only [of_apply] using
            latticeInf_of G transition i left (left ⊔ right)
        _ = ⟦⟨i, left⟩⟧ := by rw [inf_sup_self]

/-- The componentwise lattice operations make the algebraic direct limit a
lattice. -/
instance instLattice : Lattice (AlgebraicLimit G transition) :=
  Lattice.mk' (latticeSup_comm G transition)
    (latticeSup_assoc G transition)
    (latticeInf_comm G transition)
    (latticeInf_assoc G transition)
    (latticeSup_inf_self G transition)
    (latticeInf_sup_self G transition)

@[simp]
theorem of_sup (i : ι) (left right : G i) :
    of G transition i (left ⊔ right) =
      of G transition i left ⊔ of G transition i right :=
  (latticeSup_of G transition i left right).symm

@[simp]
theorem of_inf (i : ι) (left right : G i) :
    of G transition i (left ⊓ right) =
      of G transition i left ⊓ of G transition i right :=
  (latticeInf_of G transition i left right).symm

/-- The descended operation agrees with lattice absolute value for the
reconstructed lattice. -/
theorem latticeAbs_eq_abs (point : AlgebraicLimit G transition) :
    latticeAbs G transition point = |point| := by
  induction point using DirectLimit.induction with
  | _ i point =>
      calc
        latticeAbs G transition ⟦⟨i, point⟩⟧ = ⟦⟨i, |point|⟩⟧ := by
          simpa only [of_apply] using latticeAbs_of G transition i point
        _ = ⟦⟨i, point ⊔ -point⟩⟧ := rfl
        _ = latticeSup G transition ⟦⟨i, point⟩⟧ ⟦⟨i, -point⟩⟧ := by
          simpa only [of_apply] using
            (latticeSup_of G transition i point (-point)).symm
        _ = |⟦⟨i, point⟩⟧| := by
          rw [abs]
          congr 1

/-- Each component embeds lattice-linearly and isometrically into the
algebraic direct limit. -/
def componentMap (i : ι) :
    LatticeLinearIsometry (G i) (AlgebraicLimit G transition) where
  toLinearIsometry :=
    { toLinearMap := of G transition i
      norm_map' := norm_of G transition i }
  map_latticeAbs' := by
    intro point
    change of G transition i |point| = |of G transition i point|
    rw [← latticeAbs_eq_abs G transition, latticeAbs_of]

@[simp]
theorem componentMap_apply (i : ι) (point : G i) :
    componentMap G transition i point = of G transition i point :=
  rfl

@[simp]
theorem componentMap_transition {i j : ι} (h : i ≤ j) (point : G i) :
    componentMap G transition j (transition i j h point) =
      componentMap G transition i point :=
  of_transition G transition h point

/-- Every algebraic-limit point already occurs in one component. -/
theorem exists_componentMap (point : AlgebraicLimit G transition) :
    ∃ i componentPoint,
      componentMap G transition i componentPoint = point := by
  induction point using DirectLimit.induction with
  | _ i componentPoint => exact ⟨i, componentPoint, rfl⟩

omit [∀ i, IsOrderedAddMonoid (G i)] in
/-- Translation commutes with the reconstructed algebraic supremum. -/
theorem latticeSup_add_right
    (left right translate : AlgebraicLimit G transition) :
    (left + translate) ⊔ (right + translate) =
      (left ⊔ right) + translate := by
  change latticeSup G transition (left + translate) (right + translate) =
    latticeSup G transition left right + translate
  unfold latticeSup
  rw [show right + translate - (left + translate) = right - left by abel]
  module

instance instIsOrderedAddMonoid :
    IsOrderedAddMonoid (AlgebraicLimit G transition) where
  add_le_add_left := by
    intro left right leftLeRight translate
    change (left + translate) ⊔ (right + translate) = right + translate
    rw [latticeSup_add_right, leftLeRight]

section AlgebraicScalarOrder

variable [∀ i, IsOrderedModule ℝ (G i)]

omit [∀ i, IsOrderedAddMonoid (G i)] in
/-- Nonnegative real scalar multiplication commutes with the descended
absolute-value operation. -/
theorem latticeAbs_smul_of_nonneg (scalar : ℝ) (scalarNonnegative : 0 ≤ scalar)
    (point : AlgebraicLimit G transition) :
    latticeAbs G transition (scalar • point) =
      scalar • latticeAbs G transition point := by
  induction point using DirectLimit.induction with
  | _ i point =>
      calc
        latticeAbs G transition (scalar • ⟦⟨i, point⟩⟧) =
            latticeAbs G transition ⟦⟨i, scalar • point⟩⟧ := by
          congr 1
        _ = ⟦⟨i, |scalar • point|⟩⟧ := by
          simpa only [of_apply] using
            latticeAbs_of G transition i (scalar • point)
        _ = ⟦⟨i, scalar • |point|⟩⟧ := by
          rw [GurarijBanachLattice.latticeAbs_smul_of_nonneg scalar
            scalarNonnegative]
        _ = scalar • latticeAbs G transition ⟦⟨i, point⟩⟧ := by
          rw [show latticeAbs G transition ⟦⟨i, point⟩⟧ =
              ⟦⟨i, |point|⟩⟧ by
                simpa only [of_apply] using
                  latticeAbs_of G transition i point]
          simpa only [of_apply] using
            map_smul (of G transition i) scalar |point|

omit [∀ i, IsOrderedAddMonoid (G i)] in
/-- Nonnegative real scalar multiplication preserves algebraic supremum. -/
theorem smul_latticeSup_of_nonneg (scalar : ℝ)
    (scalarNonnegative : 0 ≤ scalar)
    (left right : AlgebraicLimit G transition) :
    scalar • (left ⊔ right) = scalar • left ⊔ scalar • right := by
  change scalar • latticeSup G transition left right =
    latticeSup G transition (scalar • left) (scalar • right)
  unfold latticeSup
  rw [show scalar • right - scalar • left =
    scalar • (right - left) by module]
  rw [latticeAbs_smul_of_nonneg G transition scalar scalarNonnegative]
  module

instance instPosSMulMono : PosSMulMono ℝ (AlgebraicLimit G transition) where
  smul_le_smul_of_nonneg_left := by
    intro scalar scalarNonnegative left right leftLeRight
    change scalar • left ⊔ scalar • right = scalar • right
    rw [← smul_latticeSup_of_nonneg G transition scalar scalarNonnegative,
      leftLeRight]

instance instSMulPosMono : SMulPosMono ℝ (AlgebraicLimit G transition) where
  smul_le_smul_of_nonneg_right := by
    intro point pointNonnegative left right leftLeRight
    have correctionNonnegative :
        0 ≤ (right - left) • point :=
      smul_nonneg (sub_nonneg.mpr leftLeRight) pointNonnegative
    calc
      left • point ≤ left • point + (right - left) • point :=
        le_add_of_nonneg_right correctionNonnegative
      _ = right • point := by module

instance instIsOrderedModule :
    IsOrderedModule ℝ (AlgebraicLimit G transition) where
  toPosSMulMono := instPosSMulMono G transition
  toSMulPosMono := instSMulPosMono G transition

end AlgebraicScalarOrder

variable [∀ i, HasSolidNorm (G i)]

/-- Solidity of the norm descends from a common component. -/
instance instHasSolidNorm : HasSolidNorm (AlgebraicLimit G transition) where
  solid {left right} domination := by
    induction left, right using DirectLimit.induction₂ with
    | _ i left right =>
        have imageDomination :
            componentMap G transition i |left| ≤
              componentMap G transition i |right| := by
          simpa only [LatticeLinearIsometry.map_latticeAbs] using domination
        have componentDomination : |left| ≤ |right| := by
          rw [← sup_eq_right]
          apply (componentMap G transition i).toLinearIsometry.injective
          rw [(componentMap G transition i).map_sup,
            sup_eq_right.mpr imageDomination]
        simpa only [componentMap_apply, norm_of] using
          HasSolidNorm.solid componentDomination

/-! ## Metric completion of the algebraic limit -/

/-- The norm completion of the algebraic directed limit. -/
abbrev CompletedLimit :=
  UniformSpace.Completion (AlgebraicLimit G transition)

/-- The canonical linear isometry from the algebraic limit into its
completion. -/
def toCompletedLimit :
    AlgebraicLimit G transition →ₗᵢ[ℝ] CompletedLimit G transition :=
  UniformSpace.Completion.toComplₗᵢ

omit [∀ i, IsOrderedAddMonoid (G i)]
  [∀ i, HasSolidNorm (G i)] in
/-- The algebraic limit is dense in its metric completion. -/
theorem denseRange_toCompletedLimit :
    DenseRange (toCompletedLimit G transition) := by
  simpa only [toCompletedLimit,
    UniformSpace.Completion.coe_toComplₗᵢ] using
    (UniformSpace.Completion.denseRange_coe :
      DenseRange ((↑) : AlgebraicLimit G transition →
        CompletedLimit G transition))

/-- Lattice absolute value extended continuously to the completed direct
limit. -/
def completedLatticeAbs :
    CompletedLimit G transition → CompletedLimit G transition :=
  UniformSpace.Completion.map
    (fun point : AlgebraicLimit G transition => |point|)

@[simp]
theorem completedLatticeAbs_coe (point : AlgebraicLimit G transition) :
    completedLatticeAbs G transition point =
      (|point| : AlgebraicLimit G transition) := by
  apply UniformSpace.Completion.map_coe
  exact (lipschitzWith_latticeAbs :
    LipschitzWith 1
      (fun point : AlgebraicLimit G transition => |point|)).uniformContinuous

/-- The extended lattice absolute value is still nonexpansive. -/
theorem lipschitzWith_completedLatticeAbs :
    LipschitzWith 1 (completedLatticeAbs G transition) :=
  (lipschitzWith_latticeAbs :
    LipschitzWith 1
      (fun point : AlgebraicLimit G transition => |point|)).completion_map

/-- Supremum reconstructed on the completion from extended absolute value. -/
def completedLatticeSup (left right : CompletedLimit G transition) :
    CompletedLimit G transition :=
  (2⁻¹ : ℝ) •
    (left + right + completedLatticeAbs G transition (right - left))

/-- Infimum reconstructed on the completion from extended absolute value. -/
def completedLatticeInf (left right : CompletedLimit G transition) :
    CompletedLimit G transition :=
  (2⁻¹ : ℝ) •
    (left + right - completedLatticeAbs G transition (right - left))

@[simp]
theorem completedLatticeSup_coe
    (left right : AlgebraicLimit G transition) :
    completedLatticeSup G transition left right =
      ((left ⊔ right : AlgebraicLimit G transition) :
        CompletedLimit G transition) := by
  rw [completedLatticeSup, ← UniformSpace.Completion.coe_sub,
    completedLatticeAbs_coe, ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_smul,
    ← sup_eq_half_smul_add_add_abs_sub]

@[simp]
theorem completedLatticeInf_coe
    (left right : AlgebraicLimit G transition) :
    completedLatticeInf G transition left right =
      ((left ⊓ right : AlgebraicLimit G transition) :
        CompletedLimit G transition) := by
  rw [completedLatticeInf, ← UniformSpace.Completion.coe_sub,
    completedLatticeAbs_coe, ← UniformSpace.Completion.coe_add,
    ← UniformSpace.Completion.coe_sub,
    ← UniformSpace.Completion.coe_smul,
    ← inf_eq_half_smul_add_sub_abs_sub]

instance instCompletedLimitMax : Max (CompletedLimit G transition) :=
  ⟨completedLatticeSup G transition⟩

instance instCompletedLimitMin : Min (CompletedLimit G transition) :=
  ⟨completedLatticeInf G transition⟩

/-- The completed supremum is jointly continuous. -/
theorem continuous_completedLatticeSup :
    Continuous fun pair : CompletedLimit G transition ×
        CompletedLimit G transition => pair.1 ⊔ pair.2 := by
  change Continuous (fun pair : CompletedLimit G transition ×
    CompletedLimit G transition =>
      completedLatticeSup G transition pair.1 pair.2)
  unfold completedLatticeSup
  exact ((continuous_fst.add continuous_snd).add
    ((lipschitzWith_completedLatticeAbs G transition).continuous.comp
      (continuous_snd.sub continuous_fst))).const_smul (2⁻¹ : ℝ)

/-- The completed infimum is jointly continuous. -/
theorem continuous_completedLatticeInf :
    Continuous fun pair : CompletedLimit G transition ×
        CompletedLimit G transition => pair.1 ⊓ pair.2 := by
  change Continuous (fun pair : CompletedLimit G transition ×
    CompletedLimit G transition =>
      completedLatticeInf G transition pair.1 pair.2)
  unfold completedLatticeInf
  exact ((continuous_fst.add continuous_snd).sub
    ((lipschitzWith_completedLatticeAbs G transition).continuous.comp
      (continuous_snd.sub continuous_fst))).const_smul (2⁻¹ : ℝ)

theorem completedLatticeSup_comm
    (left right : CompletedLimit G transition) :
    left ⊔ right = right ⊔ left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq (continuous_completedLatticeSup G transition)
      exact (continuous_completedLatticeSup G transition).comp
        (continuous_snd.prodMk continuous_fst)
  | ih left right =>
      change completedLatticeSup G transition (↑left) (↑right) =
        completedLatticeSup G transition (↑right) (↑left)
      rw [completedLatticeSup_coe, completedLatticeSup_coe, sup_comm]

theorem completedLatticeInf_comm
    (left right : CompletedLimit G transition) :
    left ⊓ right = right ⊓ left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq (continuous_completedLatticeInf G transition)
      exact (continuous_completedLatticeInf G transition).comp
        (continuous_snd.prodMk continuous_fst)
  | ih left right =>
      change completedLatticeInf G transition (↑left) (↑right) =
        completedLatticeInf G transition (↑right) (↑left)
      rw [completedLatticeInf_coe, completedLatticeInf_coe, inf_comm]

theorem completedLatticeSup_assoc
    (first second third : CompletedLimit G transition) :
    first ⊔ second ⊔ third = first ⊔ (second ⊔ third) := by
  induction first, second, third using
      UniformSpace.Completion.induction_on₃ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completedLatticeSup G transition).comp
          (((continuous_completedLatticeSup G transition).comp
            (continuous_fst.prodMk continuous_snd.fst)).prodMk
              continuous_snd.snd)
      · exact (continuous_completedLatticeSup G transition).comp
          (continuous_fst.prodMk
            ((continuous_completedLatticeSup G transition).comp
              (continuous_snd.fst.prodMk continuous_snd.snd)))
  | ih first second third =>
      change completedLatticeSup G transition
          (completedLatticeSup G transition (↑first) (↑second)) (↑third) =
        completedLatticeSup G transition (↑first)
          (completedLatticeSup G transition (↑second) (↑third))
      rw [completedLatticeSup_coe, completedLatticeSup_coe,
        completedLatticeSup_coe, completedLatticeSup_coe, sup_assoc]

theorem completedLatticeInf_assoc
    (first second third : CompletedLimit G transition) :
    first ⊓ second ⊓ third = first ⊓ (second ⊓ third) := by
  induction first, second, third using
      UniformSpace.Completion.induction_on₃ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completedLatticeInf G transition).comp
          (((continuous_completedLatticeInf G transition).comp
            (continuous_fst.prodMk continuous_snd.fst)).prodMk
              continuous_snd.snd)
      · exact (continuous_completedLatticeInf G transition).comp
          (continuous_fst.prodMk
            ((continuous_completedLatticeInf G transition).comp
              (continuous_snd.fst.prodMk continuous_snd.snd)))
  | ih first second third =>
      change completedLatticeInf G transition
          (completedLatticeInf G transition (↑first) (↑second)) (↑third) =
        completedLatticeInf G transition (↑first)
          (completedLatticeInf G transition (↑second) (↑third))
      rw [completedLatticeInf_coe, completedLatticeInf_coe,
        completedLatticeInf_coe, completedLatticeInf_coe, inf_assoc]

theorem completedLatticeSup_inf_self
    (left right : CompletedLimit G transition) :
    left ⊔ left ⊓ right = left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completedLatticeSup G transition).comp
          (continuous_fst.prodMk
            ((continuous_completedLatticeInf G transition).comp
              (continuous_fst.prodMk continuous_snd)))
      · exact continuous_fst
  | ih left right =>
      change completedLatticeSup G transition (↑left)
          (completedLatticeInf G transition (↑left) (↑right)) = ↑left
      rw [completedLatticeInf_coe, completedLatticeSup_coe, sup_inf_self]

theorem completedLatticeInf_sup_self
    (left right : CompletedLimit G transition) :
    left ⊓ (left ⊔ right) = left := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_eq
      · exact (continuous_completedLatticeInf G transition).comp
          (continuous_fst.prodMk
            ((continuous_completedLatticeSup G transition).comp
              (continuous_fst.prodMk continuous_snd)))
      · exact continuous_fst
  | ih left right =>
      change completedLatticeInf G transition (↑left)
          (completedLatticeSup G transition (↑left) (↑right)) = ↑left
      rw [completedLatticeSup_coe, completedLatticeInf_coe, inf_sup_self]

/-- The continuously extended operations make the completion a lattice. -/
instance instCompletedLimitLattice : Lattice (CompletedLimit G transition) :=
  Lattice.mk' (completedLatticeSup_comm G transition)
    (completedLatticeSup_assoc G transition)
    (completedLatticeInf_comm G transition)
    (completedLatticeInf_assoc G transition)
    (completedLatticeSup_inf_self G transition)
    (completedLatticeInf_sup_self G transition)

@[norm_cast]
theorem coe_completedLimit_sup
    (left right : AlgebraicLimit G transition) :
    ((left ⊔ right : AlgebraicLimit G transition) :
        CompletedLimit G transition) =
      (left : CompletedLimit G transition) ⊔ right :=
  (completedLatticeSup_coe G transition left right).symm

@[norm_cast]
theorem coe_completedLimit_inf
    (left right : AlgebraicLimit G transition) :
    ((left ⊓ right : AlgebraicLimit G transition) :
        CompletedLimit G transition) =
      (left : CompletedLimit G transition) ⊓ right :=
  (completedLatticeInf_coe G transition left right).symm

@[norm_cast]
theorem coe_completedLimit_abs (point : AlgebraicLimit G transition) :
    ((|point| : AlgebraicLimit G transition) :
        CompletedLimit G transition) =
      |(point : CompletedLimit G transition)| := by
  rw [abs, abs, ← UniformSpace.Completion.coe_neg,
    coe_completedLimit_sup]

/-- The continuous extension is exactly absolute value for the completed
lattice. -/
theorem completedLatticeAbs_eq_abs (point : CompletedLimit G transition) :
    completedLatticeAbs G transition point = |point| := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (lipschitzWith_completedLatticeAbs G transition).continuous
      · exact (continuous_completedLatticeSup G transition).comp
          (continuous_id.prodMk continuous_neg)
  | ih point =>
      rw [completedLatticeAbs_coe, ← coe_completedLimit_abs]

omit [∀ i, HasSolidNorm (G i)] in
/-- Translation commutes with completed supremum. -/
theorem completedLatticeSup_add_right
    (left right translate : CompletedLimit G transition) :
    (left + translate) ⊔ (right + translate) =
      (left ⊔ right) + translate := by
  change completedLatticeSup G transition (left + translate)
      (right + translate) =
    completedLatticeSup G transition left right + translate
  unfold completedLatticeSup
  rw [show right + translate - (left + translate) = right - left by abel]
  module

instance instCompletedLimitIsOrderedAddMonoid :
    IsOrderedAddMonoid (CompletedLimit G transition) where
  add_le_add_left := by
    intro left right leftLeRight translate
    change (left + translate) ⊔ (right + translate) = right + translate
    rw [completedLatticeSup_add_right, leftLeRight]

section CompletedScalarOrder

variable [∀ i, IsOrderedModule ℝ (G i)]

/-- Nonnegative scalar multiplication commutes with continuously extended
absolute value. -/
theorem completedLatticeAbs_smul_of_nonneg (scalar : ℝ)
    (scalarNonnegative : 0 ≤ scalar)
    (point : CompletedLimit G transition) :
    completedLatticeAbs G transition (scalar • point) =
      scalar • completedLatticeAbs G transition point := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact (lipschitzWith_completedLatticeAbs G transition).continuous.comp
          (continuous_const_smul scalar)
      · exact (lipschitzWith_completedLatticeAbs G transition).continuous
          |>.const_smul scalar
  | ih point =>
      rw [← UniformSpace.Completion.coe_smul,
        completedLatticeAbs_coe, completedLatticeAbs_coe,
        ← UniformSpace.Completion.coe_smul,
        GurarijBanachLattice.latticeAbs_smul_of_nonneg scalar
          scalarNonnegative]

/-- Nonnegative scalar multiplication preserves completed supremum. -/
theorem smul_completedLatticeSup_of_nonneg (scalar : ℝ)
    (scalarNonnegative : 0 ≤ scalar)
    (left right : CompletedLimit G transition) :
    scalar • (left ⊔ right) = scalar • left ⊔ scalar • right := by
  change scalar • completedLatticeSup G transition left right =
    completedLatticeSup G transition (scalar • left) (scalar • right)
  unfold completedLatticeSup
  rw [show scalar • right - scalar • left =
    scalar • (right - left) by module]
  rw [completedLatticeAbs_smul_of_nonneg G transition scalar
    scalarNonnegative]
  module

instance instCompletedLimitPosSMulMono :
    PosSMulMono ℝ (CompletedLimit G transition) where
  smul_le_smul_of_nonneg_left := by
    intro scalar scalarNonnegative left right leftLeRight
    change scalar • left ⊔ scalar • right = scalar • right
    rw [← smul_completedLatticeSup_of_nonneg G transition scalar
      scalarNonnegative, leftLeRight]

instance instCompletedLimitSMulPosMono :
    SMulPosMono ℝ (CompletedLimit G transition) where
  smul_le_smul_of_nonneg_right := by
    intro point pointNonnegative left right leftLeRight
    have correctionNonnegative :
        0 ≤ (right - left) • point :=
      smul_nonneg (sub_nonneg.mpr leftLeRight) pointNonnegative
    calc
      left • point ≤ left • point + (right - left) • point :=
        le_add_of_nonneg_right correctionNonnegative
      _ = right • point := by module

instance instCompletedLimitIsOrderedModule :
    IsOrderedModule ℝ (CompletedLimit G transition) where
  toPosSMulMono := instCompletedLimitPosSMulMono G transition
  toSMulPosMono := instCompletedLimitSMulPosMono G transition

omit [∀ i, IsOrderedModule ℝ (G i)] in
/-- Absolute value is continuous for the completed lattice structure. -/
theorem continuous_completedLimit_abs :
    Continuous fun point : CompletedLimit G transition => |point| := by
  have extendedContinuous :=
    (lipschitzWith_completedLatticeAbs G transition).continuous
  convert extendedContinuous using 1
  funext point
  exact (completedLatticeAbs_eq_abs G transition point).symm

omit [∀ i, IsOrderedModule ℝ (G i)] in
/-- Absolute value preserves norm in the completed lattice. -/
theorem norm_completedLimit_abs (point : CompletedLimit G transition) :
    ‖|point|‖ = ‖point‖ := by
  induction point using UniformSpace.Completion.induction_on with
  | hp =>
      apply isClosed_eq
      · exact continuous_norm.comp (continuous_completedLimit_abs G transition)
      · exact continuous_norm
  | ih point =>
      rw [← coe_completedLimit_abs,
        UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, norm_abs_eq_norm]

omit [∀ i, IsOrderedModule ℝ (G i)] in
/-- A closed inequality sufficient to pass solidity from the algebraic
limit to its completion. -/
theorem norm_completedLimit_inf_abs_le_right
    (left right : CompletedLimit G transition) :
    ‖|left| ⊓ |right|‖ ≤ ‖right‖ := by
  induction left, right using UniformSpace.Completion.induction_on₂ with
  | hp =>
      apply isClosed_le
      · exact continuous_norm.comp <|
          (continuous_completedLatticeInf G transition).comp
            (((continuous_completedLimit_abs G transition).comp
              continuous_fst).prodMk
                ((continuous_completedLimit_abs G transition).comp
                  continuous_snd))
      · exact continuous_norm.comp continuous_snd
  | ih left right =>
      rw [← coe_completedLimit_abs G transition left,
        ← coe_completedLimit_abs G transition right,
        ← coe_completedLimit_inf G transition,
        UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe]
      apply HasSolidNorm.solid
      rw [abs_of_nonneg (le_inf (abs_nonneg left) (abs_nonneg right))]
      exact inf_le_right

/-- The completed norm is solid. -/
instance instCompletedLimitHasSolidNorm :
    HasSolidNorm (CompletedLimit G transition) where
  solid {left right} domination := by
    calc
      ‖left‖ = ‖|left|‖ := (norm_completedLimit_abs G transition left).symm
      _ = ‖|left| ⊓ |right|‖ :=
        congr_arg norm (inf_eq_left.mpr domination).symm
      _ ≤ ‖right‖ :=
        norm_completedLimit_inf_abs_le_right G transition left right

/-- The completed algebraic directed limit is a real Banach lattice. -/
instance instCompletedLimitRealBanachLattice :
    RealBanachLattice (CompletedLimit G transition) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := instCompletedLimitIsOrderedAddMonoid G transition
  toIsOrderedModule := instCompletedLimitIsOrderedModule G transition
  toHasSolidNorm := instCompletedLimitHasSolidNorm G transition

/-- The canonical dense map into the completion, now with its lattice law. -/
def completionMap :
    LatticeLinearIsometry (AlgebraicLimit G transition)
      (CompletedLimit G transition) where
  toLinearIsometry := toCompletedLimit G transition
  map_latticeAbs' := coe_completedLimit_abs G transition

omit [∀ i, IsOrderedModule ℝ (G i)] in
@[simp]
theorem completionMap_apply (point : AlgebraicLimit G transition) :
    completionMap G transition point = (point : CompletedLimit G transition) :=
  rfl

omit [∀ i, IsOrderedModule ℝ (G i)] in
/-- The canonical lattice-linear isometry has dense range. -/
theorem completionMap_denseRange :
    DenseRange (completionMap G transition) :=
  denseRange_toCompletedLimit G transition

omit [∀ i, IsOrderedModule ℝ (G i)] in
/-- The unit ball of the algebraic limit is dense in the completed unit
ball, including the manuscript's metric scaling. -/
theorem completionUnitBallMap_denseRange :
    DenseRange (completionMap G transition).unitBallMap :=
  (completionMap G transition).unitBallMap_denseRange
    (completionMap_denseRange G transition)

omit [∀ i, IsOrderedModule ℝ (G i)] [∀ i, HasSolidNorm (G i)] in
/-- Every algebraic closed-unit-ball point already comes from the closed
unit ball of one component. -/
theorem exists_componentUnitBall (point : ClosedUnitBall
    (AlgebraicLimit G transition)) :
    ∃ (i : ι) (componentPoint : ClosedUnitBall (G i)),
      (componentMap G transition i).unitBallMap componentPoint = point := by
  obtain ⟨i, componentPoint, componentPoint_eq⟩ :=
    exists_componentMap G transition point.1
  have componentPoint_unit : ‖componentPoint‖ ≤ 1 := by
    rw [← (componentMap G transition i).norm_map, componentPoint_eq]
    exact point.2
  refine ⟨i, ⟨componentPoint, componentPoint_unit⟩, ?_⟩
  apply Subtype.ext
  exact componentPoint_eq

omit [∀ i, IsOrderedModule ℝ (G i)] in
/-- The union of the component unit balls is dense in the completed unit
ball.  This is the concrete fullness assertion in the direct proof of
inductivity. -/
theorem dense_componentUnitBalls
    (point : ClosedUnitBall (CompletedLimit G transition))
    (radius : ℝ) (radiusPositive : 0 < radius) :
    ∃ (i : ι) (componentPoint : ClosedUnitBall (G i)),
      dist ((completionMap G transition).unitBallMap
        ((componentMap G transition i).unitBallMap componentPoint)) point <
          radius := by
  obtain ⟨algebraicPoint, algebraicPoint_close⟩ :=
    Metric.denseRange_iff.mp
      (completionUnitBallMap_denseRange G transition)
      point radius radiusPositive
  obtain ⟨i, componentPoint, componentPoint_eq⟩ :=
    exists_componentUnitBall G transition algebraicPoint
  refine ⟨i, componentPoint, ?_⟩
  rw [componentPoint_eq]
  simpa only [dist_comm] using algebraicPoint_close

/-! ## The completed unit-ball cocone -/

/-- Concrete directed-colimit data for the bounded unit-ball semantics.  The
target is an honest real Banach lattice, the component maps are compatible
lattice-linear isometries, and their unit-ball images are jointly dense in
the target unit ball.  Thus this structure records both the model carrier and
the embedding/fullness data used in the semantic proof of inductivity. -/
structure UnitBallDirectedColimit where
  /-- The completed Banach-lattice carrier of the cocone. -/
  Carrier : Type (max u v)
  [normedAddCommGroupCarrier : NormedAddCommGroup Carrier]
  [normedSpaceCarrier : NormedSpace ℝ Carrier]
  [latticeCarrier : Lattice Carrier]
  [realBanachLatticeCarrier : RealBanachLattice Carrier]
  /-- The compatible embedding of each component into the target. -/
  component : ∀ i, LatticeLinearIsometry (G i) Carrier
  /-- The component embeddings respect every transition map. -/
  commutes : ∀ {i j} (h : i ≤ j) (point : G i),
    component j (transition i j h point) = component i point
  /-- The union of the component unit balls is dense in the target unit
  ball, which is the bounded-language fullness condition. -/
  denseUnitBalls : ∀ (point : ClosedUnitBall Carrier) (radius : ℝ),
    0 < radius →
      ∃ (i : ι) (componentPoint : ClosedUnitBall (G i)),
        dist ((component i).unitBallMap componentPoint) point < radius

namespace UnitBallDirectedColimit

attribute [local instance] normedAddCommGroupCarrier normedSpaceCarrier
  latticeCarrier realBanachLatticeCarrier

end UnitBallDirectedColimit

/-- The completion constructed above, together with the composites of the
algebraic component maps and the completion map, is the required concrete
unit-ball directed colimit. -/
def completedUnitBallDirectedColimit :
    UnitBallDirectedColimit G transition where
  Carrier := CompletedLimit G transition
  normedAddCommGroupCarrier := inferInstance
  normedSpaceCarrier := inferInstance
  latticeCarrier := inferInstance
  realBanachLatticeCarrier := inferInstance
  component i := LatticeLinearIsometry.comp (completionMap G transition)
    (componentMap G transition i)
  commutes := by
    intro i j h point
    simp only [LatticeLinearIsometry.comp_apply,
      componentMap_transition G transition h point]
  denseUnitBalls := by
    intro point radius radiusPositive
    simpa only [LatticeLinearIsometry.comp_apply] using
      dense_componentUnitBalls G transition point radius radiusPositive

/-- Every universe-bounded directed system of real Banach lattices and
lattice-linear isometries has concrete completed unit-ball colimit data. -/
def HasUnitBallDirectedColimits : Prop :=
  ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → Type v)
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    [∀ i, Lattice (G i)] [∀ i, RealBanachLattice (G i)]
    (transition : ∀ i j, i ≤ j → LatticeLinearIsometry (G i) (G j))
    [DirectedSystem G
      (fun i j h => (transition i j h).toLinearIsometry)],
      Nonempty (UnitBallDirectedColimit G transition)

/-- The algebraic-limit and completion construction proves the concrete
directed-colimit property needed by the bounded unit-ball semantics. -/
theorem hasUnitBallDirectedColimits :
    HasUnitBallDirectedColimits.{u, v} := by
  intro ι _ _ _ G _ _ _ _ transition _
  exact ⟨completedUnitBallDirectedColimit G transition⟩

end CompletedScalarOrder

end DirectedLatticeLimit

end

end GurarijBanachLattice
