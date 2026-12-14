import GurarijBanachLattice.ModelTheory.ExternalDyadicExpansion

/-!
# The dyadic-scale hull of an external unit ball

A representative `(n,x)` denotes the formal unbounded value `2^n x`.
Representatives are identified when contraction to the common scale gives the
same carrier point.  This file constructs the quotient and its
representative-independent size, together with common-scale addition and its
triangle estimate.  The additive-group laws and scalar multiplication are
left to subsequent modules.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- One radial contraction preserves primitive midpoints. -/
theorem radialContraction_midpoint
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (left right : model.Carrier) :
    radialContraction model (model.midpoint left right) =
      model.midpoint (radialContraction model left)
        (radialContraction model right) := by
  unfold radialContraction
  calc
    model.midpoint (model.midpoint left right) model.zero =
        model.midpoint (model.midpoint left right)
          (model.midpoint model.zero model.zero) := by
      rw [midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory]
    _ = model.midpoint (model.midpoint model.zero left)
          (model.midpoint model.zero right) :=
      midpoint_medial_of_isModel_rationalRealBanachLatticeAxiomTheory
        modelTheory left right model.zero model.zero
    _ = model.midpoint (model.midpoint left model.zero)
          (model.midpoint right model.zero) := by
      rw [midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory model.zero left,
        midpoint_comm_of_isModel_rationalRealBanachLatticeAxiomTheory
          modelTheory model.zero right]

/-- Every iterated radial contraction preserves primitive midpoints. -/
theorem radialContractionPow_midpoint
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (left right : model.Carrier) :
    radialContractionPow model exponent (model.midpoint left right) =
      model.midpoint (radialContractionPow model exponent left)
        (radialContractionPow model exponent right) := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [radialContractionPow_succ, radialContractionPow_succ,
        radialContractionPow_succ, induction,
        radialContraction_midpoint modelTheory]

/-- A carrier point together with the power-of-two scale at which it is
viewed.  It formally represents `2^exponent • point` in the future ambient
space. -/
structure DyadicScalePoint (model : ExternalStructure.{u}) where
  exponent : ℕ
  point : model.Carrier

namespace DyadicScalePoint

variable {model : ExternalStructure.{u}}

/-- Cross-contraction equality for two dyadic-scale representatives.  For
formal values `2^n x` and `2^m y`, the equation is
`2⁻ᵐ x = 2⁻ⁿ y`. -/
def Equivalent (first second : DyadicScalePoint model) : Prop :=
  radialContractionPow model second.exponent first.point =
    radialContractionPow model first.exponent second.point

theorem equivalent_refl
    (representative : DyadicScalePoint model) :
    Equivalent representative representative :=
  rfl

theorem equivalent_symm
    {first second : DyadicScalePoint model}
    (equivalent : Equivalent first second) :
    Equivalent second first :=
  equivalent.symm

theorem equivalent_trans
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    {first second third : DyadicScalePoint model}
    (firstSecond : Equivalent first second)
    (secondThird : Equivalent second third) :
    Equivalent first third := by
  have firstSecondAtThird := congrArg
    (radialContractionPow model third.exponent) firstSecond
  rw [← radialContractionPow_add, ← radialContractionPow_add] at firstSecondAtThird
  have secondThirdAtFirst := congrArg
    (radialContractionPow model first.exponent) secondThird
  rw [← radialContractionPow_add, ← radialContractionPow_add] at secondThirdAtFirst
  apply radialContractionPow_injective modelTheory second.exponent
  rw [← radialContractionPow_add, ← radialContractionPow_add]
  calc
    radialContractionPow model
        (second.exponent + third.exponent) first.point =
        radialContractionPow model
          (third.exponent + second.exponent) first.point := by
      rw [Nat.add_comm]
    _ = radialContractionPow model
          (third.exponent + first.exponent) second.point :=
      firstSecondAtThird
    _ = radialContractionPow model
          (first.exponent + third.exponent) second.point := by
      rw [Nat.add_comm]
    _ = radialContractionPow model
          (first.exponent + second.exponent) third.point :=
      secondThirdAtFirst
    _ = radialContractionPow model
          (second.exponent + first.exponent) third.point := by
      rw [Nat.add_comm]

/-- Equivalent representatives remain equal after any further common radial
contraction. -/
theorem contractionPow_eq_of_equivalent
    {first second : DyadicScalePoint model}
    (equivalent : Equivalent first second) (shift : ℕ) :
    radialContractionPow model (shift + second.exponent) first.point =
      radialContractionPow model (shift + first.exponent) second.point := by
  have shifted := congrArg (radialContractionPow model shift) equivalent
  rwa [← radialContractionPow_add, ← radialContractionPow_add] at shifted

/-- Move a representative to a finer dyadic scale without changing its
formal value. -/
def finer (representative : DyadicScalePoint model) (shift : ℕ) :
    DyadicScalePoint model :=
  ⟨representative.exponent + shift,
    radialContractionPow model shift representative.point⟩

/-- Passing to a finer dyadic representative preserves the equivalence
class. -/
theorem equivalent_finer
    (representative : DyadicScalePoint model) (shift : ℕ) :
    Equivalent representative (finer representative shift) := by
  unfold Equivalent finer
  exact radialContractionPow_add model representative.exponent shift
    representative.point

/-- Representative-level addition.  Both points are first contracted to the
common scale `n+m`, and midpoint then records their sum at scale `n+m+1`. -/
def add (first second : DyadicScalePoint model) : DyadicScalePoint model :=
  ⟨first.exponent + second.exponent + 1,
    model.midpoint
      (radialContractionPow model second.exponent first.point)
      (radialContractionPow model first.exponent second.point)⟩

/-- Representative addition respects cross-contraction equivalence in both
arguments. -/
theorem add_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    {first first' second second' : DyadicScalePoint model}
    (firstEquivalent : Equivalent first first')
    (secondEquivalent : Equivalent second second') :
    Equivalent (add first second) (add first' second') := by
  unfold Equivalent add
  rw [radialContractionPow_midpoint modelTheory,
    radialContractionPow_midpoint modelTheory]
  rw [← radialContractionPow_add, ← radialContractionPow_add,
    ← radialContractionPow_add, ← radialContractionPow_add]
  apply congrArg₂ model.midpoint
  · have shifted := contractionPow_eq_of_equivalent
      firstEquivalent (second.exponent + second'.exponent + 1)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using shifted
  · have shifted := contractionPow_eq_of_equivalent
      secondEquivalent (first.exponent + first'.exponent + 1)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using shifted

/-- The cross-contraction relation is an equivalence relation. -/
def setoid
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :
    Setoid (DyadicScalePoint model) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm,
    equivalent_trans modelTheory⟩

/-- The representative size advertised by the formal notation `2^n x`. -/
def scaledNorm (representative : DyadicScalePoint model) : ℝ :=
  (2 : ℝ) ^ representative.exponent *
    (model.normPredicate representative.point : ℝ)

/-- Equivalent representatives have the same scaled norm. -/
theorem scaledNorm_eq_of_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    {first second : DyadicScalePoint model}
    (equivalent : Equivalent first second) :
    scaledNorm first = scaledNorm second := by
  have contractedNorms := congrArg
    (fun point : model.Carrier => (model.normPredicate point : ℝ)) equivalent
  change
    (model.normPredicate
        (radialContractionPow model second.exponent first.point) : ℝ) =
      (model.normPredicate
        (radialContractionPow model first.exponent second.point) : ℝ) at contractedNorms
  rw [normPredicate_radialContractionPow modelTheory,
    normPredicate_radialContractionPow modelTheory] at contractedNorms
  unfold scaledNorm
  rw [div_pow, div_pow] at contractedNorms
  norm_num at contractedNorms
  field_simp at contractedNorms ⊢
  nlinarith

/-- Representative addition satisfies the triangle inequality for the scaled
norm. -/
theorem scaledNorm_add_le
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (first second : DyadicScalePoint model) :
    scaledNorm (add first second) ≤ scaledNorm first + scaledNorm second := by
  have midpointBound :=
    normPredicate_midpoint_le_average_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory
      (radialContractionPow model second.exponent first.point)
      (radialContractionPow model first.exponent second.point)
  rw [normPredicate_radialContractionPow modelTheory,
    normPredicate_radialContractionPow modelTheory] at midpointBound
  unfold scaledNorm add
  dsimp only
  calc
    (2 : ℝ) ^ (first.exponent + second.exponent + 1) *
          (model.normPredicate
            (model.midpoint
              (radialContractionPow model second.exponent first.point)
              (radialContractionPow model first.exponent second.point)) : ℝ) ≤
        (2 : ℝ) ^ (first.exponent + second.exponent + 1) *
          (((1 / 2 : ℝ) ^ second.exponent *
              (model.normPredicate first.point : ℝ) +
            (1 / 2 : ℝ) ^ first.exponent *
              (model.normPredicate second.point : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_left midpointBound (by positivity)
    _ = (2 : ℝ) ^ first.exponent *
          (model.normPredicate first.point : ℝ) +
        (2 : ℝ) ^ second.exponent *
          (model.normPredicate second.point : ℝ) := by
      rw [div_pow, div_pow]
      norm_num
      field_simp
      ring

end DyadicScalePoint

/-- The carrier of the algebraic dyadic-scale hull, before its eventual
additive-group and scalar-action instances are installed. -/
def DyadicBalancedHull
    (model : ExternalStructure.{u})
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory) :=
  Quotient (DyadicScalePoint.setoid modelTheory)

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Embed the original bounded carrier at scale zero. -/
def ofCarrier (point : model.Carrier) :
    DyadicBalancedHull model modelTheory :=
  Quotient.mk'' (DyadicScalePoint.mk 0 point)

/-- The scale-zero embedding is injective. -/
theorem ofCarrier_injective : Function.Injective (ofCarrier modelTheory) := by
  intro first second equality
  have equivalent := Quotient.exact' equality
  exact equivalent

/-- The representative-independent nonnegative size on the dyadic hull. -/
def norm (point : DyadicBalancedHull model modelTheory) : ℝ :=
  point.liftOn' DyadicScalePoint.scaledNorm
    (fun _ _ equivalent =>
      DyadicScalePoint.scaledNorm_eq_of_equivalent modelTheory equivalent)

/-- The hull norm has the expected value on a representative. -/
@[simp]
theorem norm_mk (representative : DyadicScalePoint model) :
    norm modelTheory (Quotient.mk'' representative) =
      DyadicScalePoint.scaledNorm representative :=
  rfl

/-- The scale-zero embedding preserves the external norm predicate. -/
@[simp]
theorem norm_ofCarrier (point : model.Carrier) :
    norm modelTheory (ofCarrier modelTheory point) =
      (model.normPredicate point : ℝ) := by
  change (2 : ℝ) ^ 0 * (model.normPredicate point : ℝ) =
    (model.normPredicate point : ℝ)
  norm_num

/-- The dyadic-hull size is nonnegative. -/
theorem norm_nonneg (point : DyadicBalancedHull model modelTheory) :
    0 ≤ norm modelTheory point := by
  refine Quotient.ind' ?_ point
  intro representative
  change 0 ≤ DyadicScalePoint.scaledNorm representative
  unfold DyadicScalePoint.scaledNorm
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    (model.normPredicate representative.point).2.1

/-- Addition on the dyadic hull, induced by common-scale midpoint addition
on representatives. -/
def add (first second : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  Quotient.map₂' DyadicScalePoint.add
    (fun _ _ firstEquivalent _ _ secondEquivalent =>
      DyadicScalePoint.add_equivalent modelTheory firstEquivalent
        secondEquivalent)
    first second

/-- Addition has the advertised common-scale representative. -/
@[simp]
theorem add_mk (first second : DyadicScalePoint model) :
    add modelTheory (Quotient.mk'' first) (Quotient.mk'' second) =
      Quotient.mk'' (DyadicScalePoint.add first second) :=
  rfl

/-- The representative-independent hull norm satisfies the triangle
inequality for the newly defined addition. -/
theorem norm_add_le (first second : DyadicBalancedHull model modelTheory) :
    norm modelTheory (add modelTheory first second) ≤
      norm modelTheory first + norm modelTheory second := by
  refine Quotient.ind₂' ?_ first second
  intro firstRepresentative secondRepresentative
  change
    DyadicScalePoint.scaledNorm
        (DyadicScalePoint.add firstRepresentative secondRepresentative) ≤
      DyadicScalePoint.scaledNorm firstRepresentative +
        DyadicScalePoint.scaledNorm secondRepresentative
  exact DyadicScalePoint.scaledNorm_add_le modelTheory firstRepresentative
    secondRepresentative

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
