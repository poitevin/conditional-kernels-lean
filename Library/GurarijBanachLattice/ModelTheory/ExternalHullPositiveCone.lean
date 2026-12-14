import GurarijBanachLattice.ModelTheory.ExternalHullLatticeHomogeneity
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Module.Defs

/-!
# The positive cone on the reconstructed hull

The explicit rational `(BL2)` and `(BL4)` axioms transfer from common-scale
external representatives to the reconstructed real Banach space.  Together
with real homogeneity and evenness of lattice absolute value, they make its
fixed-point set a pointed additive cone.  This file installs the resulting
partial order and proves that both addition and nonnegative real scalar
multiplication preserve it.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- The concrete rational `(BL2)` axiom says that the midpoint of two
external absolute values is positive. -/
theorem latticeAbs_midpoint_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (left right : model.Carrier) :
    model.latticeAbs
        (model.midpoint (model.latticeAbs left) (model.latticeAbs right)) =
      model.midpoint (model.latticeAbs left) (model.latticeAbs right) := by
  have latticeAxiomMem : bl2Sentence ∈ rationalLatticeAxiomTheory :=
    Or.inr (Or.inl rfl)
  have axiomMem : bl2Sentence ∈ rationalRealBanachLatticeAxiomTheory :=
    Or.inr latticeAxiomMem
  have identity := evalTerm_eq_of_termEqualitySentence_mem modelTheory
    axiomMem ![left, right]
  simpa only [bl2Sentence, nonnegativeSentence, bl2Term, evalTerm,
    Matrix.cons_val_zero, Matrix.cons_val_one] using identity

/-- The concrete rational `(BL4)` axiom says that the external positive-part
term is positive. -/
theorem latticeAbs_midpoint_latticeAbs_self_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.latticeAbs (model.midpoint (model.latticeAbs point) point) =
      model.midpoint (model.latticeAbs point) point := by
  have latticeAxiomMem : bl4Sentence ∈ rationalLatticeAxiomTheory :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have axiomMem : bl4Sentence ∈ rationalRealBanachLatticeAxiomTheory :=
    Or.inr latticeAxiomMem
  have identity := evalTerm_eq_of_termEqualitySentence_mem modelTheory
    axiomMem (fun _ : Fin 1 => point)
  simpa only [bl4Sentence, nonnegativeSentence, bl4Term, evalTerm] using identity

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- At every fixed scale, an external midpoint embeds as the average of its
two endpoints. -/
theorem atScale_midpoint (exponent : ℕ) (left right : model.Carrier) :
    atScale modelTheory exponent (model.midpoint left right) =
      (1 / 2 : ℝ) •
        (atScale modelTheory exponent left +
          atScale modelTheory exponent right) := by
  calc
    atScale modelTheory exponent (model.midpoint left right) =
        ((2 : ℝ) ^ exponent) •
          ofCarrier modelTheory (model.midpoint left right) :=
      atScale_eq_pow_smul_ofCarrier modelTheory exponent _
    _ = ((2 : ℝ) ^ exponent) •
          ((1 / 2 : ℝ) •
            (ofCarrier modelTheory left + ofCarrier modelTheory right)) := by
      rw [ofCarrier_midpoint modelTheory]
    _ = (1 / 2 : ℝ) •
          (((2 : ℝ) ^ exponent) • ofCarrier modelTheory left +
            ((2 : ℝ) ^ exponent) • ofCarrier modelTheory right) := by
      module
    _ = (1 / 2 : ℝ) •
          (atScale modelTheory exponent left +
            atScale modelTheory exponent right) := by
      rw [← atScale_eq_pow_smul_ofCarrier modelTheory,
        ← atScale_eq_pow_smul_ofCarrier modelTheory]

/-- The hull form of `(BL2)`: the average of two hull absolute values is
fixed by lattice absolute value. -/
theorem latticeAbs_half_add_latticeAbs
    (first second : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory
        ((1 / 2 : ℝ) •
          (latticeAbs modelTheory first + latticeAbs modelTheory second)) =
      (1 / 2 : ℝ) •
        (latticeAbs modelTheory first + latticeAbs modelTheory second) := by
  refine Quotient.ind₂' ?_ first second
  intro firstRepresentative secondRepresentative
  let commonExponent :=
    firstRepresentative.exponent + secondRepresentative.exponent
  let firstPoint := radialContractionPow model
    secondRepresentative.exponent firstRepresentative.point
  let secondPoint := radialContractionPow model
    firstRepresentative.exponent secondRepresentative.point
  have firstEq :
      atScale modelTheory commonExponent firstPoint =
        Quotient.mk'' firstRepresentative :=
    atScale_radialContractionPow_eq_mk modelTheory firstRepresentative
      secondRepresentative.exponent
  have secondEq :
      atScale modelTheory commonExponent secondPoint =
        Quotient.mk'' secondRepresentative := by
    rw [show commonExponent = secondRepresentative.exponent +
      firstRepresentative.exponent by
        dsimp only [commonExponent]
        omega]
    exact atScale_radialContractionPow_eq_mk modelTheory secondRepresentative
      firstRepresentative.exponent
  rw [← firstEq, ← secondEq]
  change latticeAbs modelTheory
      ((1 / 2 : ℝ) •
        (atScale modelTheory commonExponent (model.latticeAbs firstPoint) +
          atScale modelTheory commonExponent
            (model.latticeAbs secondPoint))) =
    (1 / 2 : ℝ) •
      (atScale modelTheory commonExponent (model.latticeAbs firstPoint) +
        atScale modelTheory commonExponent (model.latticeAbs secondPoint))
  rw [← atScale_midpoint modelTheory]
  change atScale modelTheory commonExponent
      (model.latticeAbs
        (model.midpoint (model.latticeAbs firstPoint)
          (model.latticeAbs secondPoint))) = _
  rw [latticeAbs_midpoint_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]

/-- The hull form of `(BL4)`: the positive-part expression is fixed by
lattice absolute value. -/
theorem latticeAbs_half_add_self
    (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory
        ((1 / 2 : ℝ) • (latticeAbs modelTheory point + point)) =
      (1 / 2 : ℝ) • (latticeAbs modelTheory point + point) := by
  refine Quotient.ind' ?_ point
  rintro ⟨exponent, carrierPoint⟩
  change latticeAbs modelTheory
      ((1 / 2 : ℝ) •
        (atScale modelTheory exponent (model.latticeAbs carrierPoint) +
          atScale modelTheory exponent carrierPoint)) =
    (1 / 2 : ℝ) •
      (atScale modelTheory exponent (model.latticeAbs carrierPoint) +
        atScale modelTheory exponent carrierPoint)
  rw [← atScale_midpoint modelTheory]
  change atScale modelTheory exponent
      (model.latticeAbs
        (model.midpoint (model.latticeAbs carrierPoint) carrierPoint)) = _
  rw [latticeAbs_midpoint_latticeAbs_self_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]

/-- Intrinsic nonnegativity before installing the reconstructed order. -/
def IsPositive (point : DyadicBalancedHull model modelTheory) : Prop :=
  latticeAbs modelTheory point = point

theorem isPositive_zero :
    IsPositive modelTheory (0 : DyadicBalancedHull model modelTheory) :=
  latticeAbs_zero modelTheory

/-- Intrinsic positivity is closed under addition, by `(BL2)` and real
homogeneity. -/
theorem IsPositive.add {first second : DyadicBalancedHull model modelTheory}
    (firstPositive : IsPositive modelTheory first)
    (secondPositive : IsPositive modelTheory second) :
    IsPositive modelTheory (first + second) := by
  unfold IsPositive at firstPositive secondPositive ⊢
  have halfPositive := latticeAbs_half_add_latticeAbs modelTheory first second
  rw [firstPositive, secondPositive] at halfPositive
  calc
    latticeAbs modelTheory (first + second) =
        latticeAbs modelTheory
          ((2 : ℝ) • ((1 / 2 : ℝ) • (first + second))) := by
      congr 1
      module
    _ = (2 : ℝ) •
          latticeAbs modelTheory ((1 / 2 : ℝ) • (first + second)) :=
      latticeAbs_smul_of_nonneg modelTheory 2 (by norm_num) _
    _ = (2 : ℝ) • ((1 / 2 : ℝ) • (first + second)) := by
      rw [halfPositive]
    _ = first + second := by module

/-- Intrinsic positivity is closed under nonnegative real scalar
multiplication, by real `(BL1)`. -/
theorem IsPositive.smul {point : DyadicBalancedHull model modelTheory}
    (pointPositive : IsPositive modelTheory point) (coefficient : ℝ)
    (coefficientNonnegative : 0 ≤ coefficient) :
    IsPositive modelTheory (coefficient • point) := by
  unfold IsPositive at pointPositive ⊢
  rw [latticeAbs_smul_of_nonneg modelTheory coefficient
    coefficientNonnegative, pointPositive]

/-- The `(BL4)` positive-part expression is intrinsically positive. -/
theorem isPositive_half_add_self
    (point : DyadicBalancedHull model modelTheory) :
    IsPositive modelTheory
      ((1 / 2 : ℝ) • (latticeAbs modelTheory point + point)) :=
  latticeAbs_half_add_self modelTheory point

/-- The intrinsic positive cone is pointed, using evenness of lattice
absolute value and characteristic zero of the reconstructed real module. -/
theorem eq_zero_of_isPositive_of_neg_isPositive
    {point : DyadicBalancedHull model modelTheory}
    (pointPositive : IsPositive modelTheory point)
    (negPointPositive : IsPositive modelTheory (-point)) :
    point = 0 := by
  have negEq : -point = point := by
    calc
      -point = latticeAbs modelTheory (-point) := negPointPositive.symm
      _ = latticeAbs modelTheory point := latticeAbs_neg modelTheory point
      _ = point := pointPositive
  have addSelfZero : point + point = 0 := by
    calc
      point + point = -point + point := by rw [negEq]
      _ = 0 := neg_add_cancel point
  calc
    point = (1 / 2 : ℝ) • (point + point) := by module
    _ = 0 := by rw [addSelfZero, smul_zero]

/-- The cone of hull points fixed by lattice absolute value. -/
def positiveCone : AddGroupCone (DyadicBalancedHull model modelTheory) where
  carrier := {point | IsPositive modelTheory point}
  zero_mem' := isPositive_zero modelTheory
  add_mem' := fun firstPositive secondPositive =>
    firstPositive.add modelTheory secondPositive
  eq_zero_of_mem_of_neg_mem' := fun pointPositive negPointPositive =>
    eq_zero_of_isPositive_of_neg_isPositive modelTheory
      pointPositive negPointPositive

/-- Install the partial order determined by the intrinsic positive cone. -/
noncomputable instance instPartialOrder :
    PartialOrder (DyadicBalancedHull model modelTheory) :=
  PartialOrder.mkOfAddGroupCone (positiveCone modelTheory)

/-- The reconstructed order is translation invariant. -/
noncomputable instance instIsOrderedAddMonoid :
    IsOrderedAddMonoid (DyadicBalancedHull model modelTheory) :=
  IsOrderedAddMonoid.mkOfCone (positiveCone modelTheory)

@[simp]
theorem nonnegative_iff_isPositive
    {point : DyadicBalancedHull model modelTheory} :
    0 ≤ point ↔ IsPositive modelTheory point := by
  change point - 0 ∈ positiveCone modelTheory ↔ _
  simp only [sub_zero]
  rfl

/-- The installed order is exactly the manuscript's difference-is-positive
relation. -/
@[simp]
theorem le_iff_latticeAbs_sub_eq
    (first second : DyadicBalancedHull model modelTheory) :
    first ≤ second ↔
      latticeAbs modelTheory (second - first) = second - first := by
  change second - first ∈ positiveCone modelTheory ↔ _
  rfl

/-- The reconstructed scalar action preserves nonnegativity. -/
noncomputable instance instIsOrderedModuleReal :
    IsOrderedModule ℝ (DyadicBalancedHull model modelTheory) :=
  IsOrderedModule.of_smul_nonneg fun coefficient coefficientNonnegative point
      pointNonnegative => by
    rw [nonnegative_iff_isPositive] at pointNonnegative ⊢
    exact pointNonnegative.smul modelTheory coefficient coefficientNonnegative

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
