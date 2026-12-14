import GurarijBanachLattice.ModelTheory.ExternalDyadicHull
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Normed.Group.Seminorm

/-!
# Additive group structure on the dyadic hull

The symmetric-convex axioms force the direct-limit addition to be an
abelian-group operation.  This file derives the needed negation laws on the
external carrier, proves the representative identities, and installs the
resulting normed additive commutative group on `DyadicBalancedHull`.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- Midpoint with a fixed right endpoint is injective. -/
theorem midpoint_right_injective
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (right : model.Carrier) :
    Function.Injective (fun left => model.midpoint left right) := by
  intro first second equality
  have scaledDistance :=
    dist_midpoint_same_right_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory first second right
  change model.midpoint first right = model.midpoint second right at equality
  rw [equality, dist_self] at scaledDistance
  apply dist_eq_zero.mp
  nlinarith [show 0 ≤ dist first second from dist_nonneg]

/-- External negation fixes zero, derived from `(SYM)` and midpoint
injectivity. -/
theorem neg_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :
    model.neg model.zero = model.zero := by
  apply midpoint_right_injective modelTheory model.zero
  change model.midpoint (model.neg model.zero) model.zero =
    model.midpoint model.zero model.zero
  rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.neg model.zero) model.zero,
    midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory model.zero,
    midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory model.zero]

/-- External negation is involutive. -/
theorem neg_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.neg (model.neg point) = point := by
  apply midpoint_right_injective modelTheory (model.neg point)
  change model.midpoint (model.neg (model.neg point)) (model.neg point) =
    model.midpoint point (model.neg point)
  rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.neg (model.neg point)) (model.neg point),
    midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.neg point),
    midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory point]

/-- External negation preserves primitive midpoints. -/
theorem neg_midpoint_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (left right : model.Carrier) :
    model.neg (model.midpoint left right) =
      model.midpoint (model.neg left) (model.neg right) := by
  apply midpoint_right_injective modelTheory (model.midpoint left right)
  calc
    model.midpoint (model.neg (model.midpoint left right))
        (model.midpoint left right) =
        model.midpoint (model.midpoint left right)
          (model.neg (model.midpoint left right)) :=
      midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory _ _
    _ = model.zero :=
      midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory _
    _ = model.midpoint model.zero model.zero :=
      (midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory model.zero).symm
    _ = model.midpoint
          (model.midpoint (model.neg left) left)
          (model.midpoint (model.neg right) right) := by
      rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory (model.neg left) left,
        midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory (model.neg right) right,
        midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory left,
        midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory right]
    _ = model.midpoint
          (model.midpoint left right)
          (model.midpoint (model.neg left) (model.neg right)) :=
      (midpoint_medial_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory left right (model.neg left) (model.neg right)).symm
    _ = model.midpoint
          (model.midpoint (model.neg left) (model.neg right))
          (model.midpoint left right) :=
      midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory _ _

/-- Radial contraction commutes with external negation. -/
theorem radialContraction_neg
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    radialContraction model (model.neg point) =
      model.neg (radialContraction model point) := by
  unfold radialContraction
  rw [neg_midpoint_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory,
    neg_zero_of_isModel_rationalRealBanachLatticeAxiomTheory modelTheory]

/-- Every iterated radial contraction commutes with external negation. -/
theorem radialContractionPow_neg
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier) :
    radialContractionPow model exponent (model.neg point) =
      model.neg (radialContractionPow model exponent point) := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [radialContractionPow_succ, radialContractionPow_succ, induction,
        radialContraction_neg modelTheory]

/-- Every iterated radial contraction fixes external zero. -/
theorem radialContractionPow_zero_point
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) :
    radialContractionPow model exponent model.zero = model.zero := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [radialContractionPow_succ, induction]
      unfold radialContraction
      exact midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory model.zero

/-- The norm predicate is invariant under the external negation supplied by
the concrete rational theory. -/
theorem normPredicate_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.normPredicate (model.neg point) = model.normPredicate point := by
  apply Subtype.ext
  have negatedNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.neg point)
  have pointNorm :=
    dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory point
  have negatedDistance :
      dist (model.neg point) model.zero = dist point model.zero := by
    calc
      dist (model.neg point) model.zero =
          dist (model.neg point) (model.neg model.zero) := by
        rw [neg_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory]
      _ = dist point model.zero := model.neg_isometry.dist_eq point model.zero
  nlinarith

namespace DyadicScalePoint

variable {model : ExternalStructure.{u}}

/-- The zero representative at scale zero. -/
def zero : DyadicScalePoint model := ⟨0, model.zero⟩

/-- Negate a representative without changing its dyadic scale. -/
def neg (representative : DyadicScalePoint model) : DyadicScalePoint model :=
  ⟨representative.exponent, model.neg representative.point⟩

/-- Every scale carrying the external zero represents hull zero. -/
theorem equivalent_zero_scale
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) :
    Equivalent (DyadicScalePoint.mk exponent model.zero) zero := by
  unfold Equivalent zero
  rw [radialContractionPow_zero,
    radialContractionPow_zero_point modelTheory]

/-- Representative negation respects cross-contraction equality. -/
theorem neg_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    {first second : DyadicScalePoint model}
    (equivalent : Equivalent first second) :
    Equivalent (neg first) (neg second) := by
  unfold Equivalent neg
  rw [radialContractionPow_neg modelTheory,
    radialContractionPow_neg modelTheory]
  exact congrArg model.neg equivalent

/-- Adding the zero representative merely moves to the next finer scale. -/
theorem add_zero_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (representative : DyadicScalePoint model) :
    Equivalent (add representative zero) representative := by
  unfold add zero Equivalent
  dsimp only
  rw [radialContractionPow_zero_point modelTheory,
    radialContractionPow_zero, radialContractionPow_succ,
    radialContractionPow_midpoint modelTheory,
    radialContractionPow_zero_point modelTheory]
  rfl

/-- Representative addition is commutative up to cross-contraction
equivalence. -/
theorem add_comm_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (first second : DyadicScalePoint model) :
    Equivalent (add first second) (add second first) := by
  have pointsEqual :
      (add first second).point = (add second first).point := by
    unfold add
    exact midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory _ _
  unfold Equivalent
  rw [pointsEqual]
  congr 1
  simp only [add]
  omega

/-- Representative addition is associative up to cross-contraction
equivalence. -/
theorem add_assoc_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (first second third : DyadicScalePoint model) :
    Equivalent (add (add first second) third)
      (add first (add second third)) := by
  have exponentsEqual :
      (add (add first second) third).exponent =
        (add first (add second third)).exponent := by
    simp only [add]
    omega
  unfold Equivalent
  rw [exponentsEqual]
  apply congrArg (radialContractionPow model
    (add first (add second third)).exponent)
  unfold add
  dsimp only
  rw [radialContractionPow_midpoint modelTheory,
    radialContractionPow_midpoint modelTheory]
  rw [← radialContractionPow_add, ← radialContractionPow_add,
    ← radialContractionPow_add, ← radialContractionPow_add]
  rw [radialContractionPow_succ, radialContractionPow_succ]
  unfold radialContraction
  rw [Nat.add_comm third.exponent second.exponent,
    Nat.add_comm third.exponent first.exponent]
  let x := radialContractionPow model
    (second.exponent + third.exponent) first.point
  let y := radialContractionPow model
    (first.exponent + third.exponent) second.point
  let z := radialContractionPow model
    (first.exponent + second.exponent) third.point
  change model.midpoint (model.midpoint x y) (model.midpoint z model.zero) =
    model.midpoint (model.midpoint x model.zero) (model.midpoint y z)
  calc
    model.midpoint (model.midpoint x y) (model.midpoint z model.zero) =
        model.midpoint (model.midpoint x y) (model.midpoint model.zero z) := by
      rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory z model.zero]
    _ = model.midpoint (model.midpoint model.zero x)
          (model.midpoint z y) :=
      midpoint_medial_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory x y model.zero z
    _ = model.midpoint (model.midpoint x model.zero)
          (model.midpoint y z) := by
      rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory model.zero x,
        midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory z y]

/-- A representative plus its negation represents zero. -/
theorem add_neg_equivalent_zero
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (representative : DyadicScalePoint model) :
    Equivalent (add (neg representative) representative) zero := by
  unfold add neg
  dsimp only
  rw [radialContractionPow_neg modelTheory,
    midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory (model.neg
        (radialContractionPow model representative.exponent
          representative.point)),
    midpoint_self_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory]
  exact equivalent_zero_scale modelTheory _

/-- Negation preserves the representative scaled norm. -/
theorem scaledNorm_neg
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (representative : DyadicScalePoint model) :
    scaledNorm (neg representative) = scaledNorm representative := by
  unfold scaledNorm neg
  dsimp only
  rw [normPredicate_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]

/-- The scaled norm vanishes exactly on representatives carrying external
zero. -/
theorem scaledNorm_eq_zero_iff
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (representative : DyadicScalePoint model) :
    scaledNorm representative = 0 ↔ representative.point = model.zero := by
  constructor
  · intro normZero
    have scalePositive : 0 < (2 : ℝ) ^ representative.exponent := by
      positivity
    have pointNormZero :
        (model.normPredicate representative.point : ℝ) = 0 := by
      unfold scaledNorm at normZero
      nlinarith
    apply dist_eq_zero.mp
    rw [dist_zero_eq_half_normPredicate_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory, pointNormZero]
    norm_num
  · intro pointZero
    unfold scaledNorm
    rw [pointZero,
      normPredicate_zero_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory,
      mul_zero]

end DyadicScalePoint

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Zero in the dyadic hull. -/
def zero : DyadicBalancedHull model modelTheory :=
  Quotient.mk'' DyadicScalePoint.zero

/-- Negation on the dyadic hull. -/
def neg (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  Quotient.map' DyadicScalePoint.neg
    (fun _ _ equivalent =>
      DyadicScalePoint.neg_equivalent modelTheory equivalent)
    point

@[simp]
theorem neg_mk (representative : DyadicScalePoint model) :
    neg modelTheory (Quotient.mk'' representative) =
      Quotient.mk'' (DyadicScalePoint.neg representative) :=
  rfl

/-- Hull addition is commutative. -/
theorem add_comm (first second : DyadicBalancedHull model modelTheory) :
    add modelTheory first second = add modelTheory second first := by
  refine Quotient.ind₂' ?_ first second
  intro firstRepresentative secondRepresentative
  exact Quotient.sound'
    (DyadicScalePoint.add_comm_equivalent modelTheory
      firstRepresentative secondRepresentative)

/-- Hull addition is associative. -/
theorem add_assoc (first second third : DyadicBalancedHull model modelTheory) :
    add modelTheory (add modelTheory first second) third =
      add modelTheory first (add modelTheory second third) := by
  refine Quotient.ind' ?_ first
  intro firstRepresentative
  refine Quotient.ind' ?_ second
  intro secondRepresentative
  refine Quotient.ind' ?_ third
  intro thirdRepresentative
  exact Quotient.sound'
    (DyadicScalePoint.add_assoc_equivalent modelTheory
      firstRepresentative secondRepresentative thirdRepresentative)

/-- Zero is a right identity for hull addition. -/
theorem add_zero (point : DyadicBalancedHull model modelTheory) :
    add modelTheory point (zero modelTheory) = point := by
  refine Quotient.ind' ?_ point
  intro representative
  exact Quotient.sound'
    (DyadicScalePoint.add_zero_equivalent modelTheory representative)

/-- Negation is a left additive inverse in the hull. -/
theorem neg_add_self (point : DyadicBalancedHull model modelTheory) :
    add modelTheory (neg modelTheory point) point = zero modelTheory := by
  refine Quotient.ind' ?_ point
  intro representative
  exact Quotient.sound'
    (DyadicScalePoint.add_neg_equivalent_zero modelTheory representative)

/-- The quotient norm is invariant under hull negation. -/
theorem norm_neg (point : DyadicBalancedHull model modelTheory) :
    norm modelTheory (neg modelTheory point) = norm modelTheory point := by
  refine Quotient.ind' ?_ point
  exact DyadicScalePoint.scaledNorm_neg modelTheory

/-- The hull norm vanishes exactly at hull zero. -/
theorem norm_eq_zero_iff (point : DyadicBalancedHull model modelTheory) :
    norm modelTheory point = 0 ↔ point = zero modelTheory := by
  refine Quotient.ind' ?_ point
  intro representative
  change DyadicScalePoint.scaledNorm representative = 0 ↔
    Quotient.mk'' representative = Quotient.mk'' DyadicScalePoint.zero
  constructor
  · intro normZero
    have pointZero :=
      (DyadicScalePoint.scaledNorm_eq_zero_iff modelTheory representative).1
        normZero
    apply Quotient.sound'
    change DyadicScalePoint.Equivalent representative DyadicScalePoint.zero
    unfold DyadicScalePoint.Equivalent DyadicScalePoint.zero
    rw [radialContractionPow_zero, pointZero,
      radialContractionPow_zero_point modelTheory]
  · intro quotientEquality
    have equivalent := Quotient.exact' quotientEquality
    calc
      DyadicScalePoint.scaledNorm representative =
          DyadicScalePoint.scaledNorm DyadicScalePoint.zero :=
        DyadicScalePoint.scaledNorm_eq_of_equivalent modelTheory equivalent
      _ = 0 :=
        (DyadicScalePoint.scaledNorm_eq_zero_iff modelTheory
          DyadicScalePoint.zero).2 rfl

/-- Install the proved abelian-group operations on the dyadic hull. -/
instance instAdd : Add (DyadicBalancedHull model modelTheory) :=
  ⟨add modelTheory⟩

instance instZero : Zero (DyadicBalancedHull model modelTheory) :=
  ⟨zero modelTheory⟩

instance instNeg : Neg (DyadicBalancedHull model modelTheory) :=
  ⟨neg modelTheory⟩

/-- Install the proved abelian-group laws on the dyadic hull. -/
instance : AddCommGroup (DyadicBalancedHull model modelTheory) :=
  { AddGroup.ofLeftAxioms
      (add_assoc modelTheory)
      (fun point => by
        change add modelTheory (zero modelTheory) point = point
        rw [add_comm modelTheory, add_zero modelTheory])
      (neg_add_self modelTheory) with
    add_comm := add_comm modelTheory }

/-- The representative-independent size as an additive-group seminorm. -/
def addGroupSeminorm :
    AddGroupSeminorm (DyadicBalancedHull model modelTheory) where
  toFun := norm modelTheory
  map_zero' := by
    change norm modelTheory (zero modelTheory) = 0
    exact (norm_eq_zero_iff modelTheory (zero modelTheory)).2 rfl
  add_le' := norm_add_le modelTheory
  neg' := norm_neg modelTheory

/-- The dyadic hull carries the metric induced by its proved seminorm. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (DyadicBalancedHull model modelTheory) :=
  AddGroupSeminorm.toSeminormedAddCommGroup (addGroupSeminorm modelTheory)

/-- Definiteness upgrades the seminorm-induced pseudometric to a genuine
normed additive commutative group. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (DyadicBalancedHull model modelTheory) :=
  NormedAddCommGroup.ofSeparation fun point normZero => by
    apply (norm_eq_zero_iff modelTheory point).1
    exact normZero

/-- The hull metric restricts on the scale-zero carrier embedding to twice
the bounded-language metric, whose normalization is half the ambient norm. -/
@[simp]
theorem dist_ofCarrier (first second : model.Carrier) :
    dist (ofCarrier modelTheory first) (ofCarrier modelTheory second) =
      2 * dist first second := by
  rw [dist_eq_norm]
  change
    (2 : ℝ) ^ 1 *
        (model.normPredicate (model.midpoint first (model.neg second)) : ℝ) =
      2 * dist first second
  rw [← model.dist_eq_normPredicate_midpoint_neg]
  norm_num

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
