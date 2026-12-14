import GurarijBanachLattice.ModelTheory.ExternalRealScalarModule
import GurarijBanachLattice.ModelTheory.ExternalLatticeAxioms

/-!
# Homogeneous lattice absolute value on the reconstructed hull

The external lattice-absolute-value symbol commutes with radial contraction
by the explicit dyadic `(BL1)` axiom.  It therefore descends through the
dyadic-scale quotient.  This file starts the lattice reconstruction by
defining that descended operation and proving its representative formula.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace

/-- The explicit rational `(BL1)` axiom at coefficient `1/2` says that
external lattice absolute value commutes with radial contraction. -/
theorem latticeAbs_radialContraction_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.latticeAbs (radialContraction model point) =
      radialContraction model (model.latticeAbs point) := by
  let coefficient := UnitDyadic.invTwoPow 1
  have axiomMem : bl1Sentence coefficient ∈
      rationalRealBanachLatticeAxiomTheory :=
    Or.inr (Or.inl ⟨coefficient, rfl⟩)
  have identity := evalTerm_eq_of_termEqualitySentence_mem modelTheory
    axiomMem (fun _ : Fin 1 => point)
  simpa [coefficient, bl1Sentence, bl1LeftTerm, bl1RightTerm,
    UnitDyadic.magnitude, radialContraction] using identity

/-- Every iterated radial contraction commutes with external lattice absolute
value. -/
theorem latticeAbs_radialContractionPow_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (exponent : ℕ) (point : model.Carrier) :
    model.latticeAbs (radialContractionPow model exponent point) =
      radialContractionPow model exponent (model.latticeAbs point) := by
  induction exponent with
  | zero => rfl
  | succ exponent induction =>
      rw [radialContractionPow_succ,
        latticeAbs_radialContraction_of_isModel_rationalRealBanachLatticeAxiomTheory
          (modelTheory := modelTheory),
        induction, radialContractionPow_succ]

/-- The explicit rational norm half of `(BL3)` makes external lattice
absolute value norm-preserving. -/
theorem normPredicate_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.normPredicate (model.latticeAbs point) =
      model.normPredicate point := by
  have axiomMem : bl3NormSentence ∈
      rationalRealBanachLatticeAxiomTheory :=
    Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have identity :
      model.evalQF (.norm (.variable 0)) (fun _ : Fin 1 => point) =
        model.evalQF (.norm (.latticeAbs (.variable 0)))
          (fun _ : Fin 1 => point) := by
    apply evalQF_eq_of_qfEqualitySentence_mem modelTheory
    simpa only [bl3NormSentence, bl3NormFormula] using axiomMem
  simpa only [evalQF, evalTerm] using identity.symm

/-- The explicit rational `(BL2)` axiom makes external lattice absolute value
idempotent. -/
theorem latticeAbs_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.latticeAbs (model.latticeAbs point) = model.latticeAbs point := by
  have axiomMem : bl2Sentence ∈
      rationalRealBanachLatticeAxiomTheory :=
    Or.inr (Or.inr (Or.inl rfl))
  have identity :
      model.evalTerm (.latticeAbs bl2Term) (fun _ : Fin 2 => point) =
        model.evalTerm bl2Term (fun _ : Fin 2 => point) :=
    evalTerm_eq_of_termEqualitySentence_mem modelTheory axiomMem _
  simp only [bl2Term, evalTerm] at identity
  rw [midpoint_self_of_isModel_rationalRealBanachLatticeAxiomTheory
      modelTheory] at identity
  exact identity

/-- The `-1` instance of explicit rational `(BL1)` makes external lattice
absolute value even. -/
theorem latticeAbs_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
    {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    (point : model.Carrier) :
    model.latticeAbs (model.neg point) = model.latticeAbs point := by
  let coefficient : UnitDyadic := .neg .one
  have axiomMem : bl1Sentence coefficient ∈
      rationalRealBanachLatticeAxiomTheory :=
    Or.inr (Or.inl ⟨coefficient, rfl⟩)
  have identity := evalTerm_eq_of_termEqualitySentence_mem modelTheory
    axiomMem (fun _ : Fin 1 => point)
  norm_num [coefficient, bl1Sentence, bl1LeftTerm, bl1RightTerm,
    UnitDyadic.magnitude] at identity
  simpa only [
    neg_neg_of_isModel_rationalRealBanachLatticeAxiomTheory modelTheory]
    using identity

namespace DyadicScalePoint

variable {model : ExternalStructure.{u}}

/-- Apply external lattice absolute value without changing the displayed
dyadic scale. -/
def latticeAbs (representative : DyadicScalePoint model) :
    DyadicScalePoint model :=
  ⟨representative.exponent, model.latticeAbs representative.point⟩

/-- Representative lattice absolute value respects cross-contraction
equivalence. -/
theorem latticeAbs_equivalent
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)
    {first second : DyadicScalePoint model}
    (equivalent : Equivalent first second) :
    Equivalent (latticeAbs first) (latticeAbs second) := by
  unfold Equivalent latticeAbs
  dsimp only
  rw [← latticeAbs_radialContractionPow_of_isModel_rationalRealBanachLatticeAxiomTheory
      (modelTheory := modelTheory),
    ← latticeAbs_radialContractionPow_of_isModel_rationalRealBanachLatticeAxiomTheory
      (modelTheory := modelTheory)]
  exact congrArg model.latticeAbs equivalent

end DyadicScalePoint

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- Lattice absolute value on the reconstructed hull, descended from the
external symbol at every dyadic scale. -/
def latticeAbs (point : DyadicBalancedHull model modelTheory) :
    DyadicBalancedHull model modelTheory :=
  Quotient.map' DyadicScalePoint.latticeAbs
    (fun _ _ equivalent =>
      DyadicScalePoint.latticeAbs_equivalent modelTheory equivalent)
    point

@[simp]
theorem latticeAbs_mk (representative : DyadicScalePoint model) :
    latticeAbs modelTheory (Quotient.mk'' representative) =
      Quotient.mk'' (DyadicScalePoint.latticeAbs representative) :=
  rfl

/-- On the scale-zero copy of the external carrier, hull lattice absolute
value is exactly the original bounded-language operation. -/
@[simp]
theorem latticeAbs_ofCarrier (point : model.Carrier) :
    latticeAbs modelTheory (ofCarrier modelTheory point) =
      ofCarrier modelTheory (model.latticeAbs point) :=
  rfl

/-- Hull lattice absolute value preserves the reconstructed norm exactly. -/
theorem norm_latticeAbs (point : DyadicBalancedHull model modelTheory) :
    ‖latticeAbs modelTheory point‖ = ‖point‖ := by
  refine Quotient.ind' ?_ point
  intro representative
  change DyadicScalePoint.scaledNorm
      (DyadicScalePoint.latticeAbs representative) =
    DyadicScalePoint.scaledNorm representative
  unfold DyadicScalePoint.scaledNorm DyadicScalePoint.latticeAbs
  dsimp only
  rw [normPredicate_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    (modelTheory := modelTheory)]

/-- Hull lattice absolute value fixes zero. -/
theorem latticeAbs_zero :
    latticeAbs modelTheory
      (0 : DyadicBalancedHull model modelTheory) = 0 := by
  apply norm_eq_zero.mp
  rw [norm_latticeAbs modelTheory, norm_zero]

/-- Hull lattice absolute value is idempotent. -/
theorem latticeAbs_latticeAbs
    (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory (latticeAbs modelTheory point) =
      latticeAbs modelTheory point := by
  refine Quotient.ind' ?_ point
  rintro ⟨exponent, carrierPoint⟩
  change Quotient.mk'' (DyadicScalePoint.mk exponent
      (model.latticeAbs (model.latticeAbs carrierPoint))) =
    Quotient.mk'' (DyadicScalePoint.mk exponent
      (model.latticeAbs carrierPoint))
  rw [latticeAbs_latticeAbs_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]

/-- Hull lattice absolute value is even. -/
theorem latticeAbs_neg (point : DyadicBalancedHull model modelTheory) :
    latticeAbs modelTheory (-point) = latticeAbs modelTheory point := by
  refine Quotient.ind' ?_ point
  rintro ⟨exponent, carrierPoint⟩
  change Quotient.mk'' (DyadicScalePoint.mk exponent
      (model.latticeAbs (model.neg carrierPoint))) =
    Quotient.mk'' (DyadicScalePoint.mk exponent
      (model.latticeAbs carrierPoint))
  rw [latticeAbs_neg_of_isModel_rationalRealBanachLatticeAxiomTheory
    modelTheory]

/-- Moving a representative to a finer scale gives a fixed-scale insertion
equal to its original quotient class. -/
theorem atScale_radialContractionPow_eq_mk
    (representative : DyadicScalePoint model) (shift : ℕ) :
    atScale modelTheory (representative.exponent + shift)
        (radialContractionPow model shift representative.point) =
      Quotient.mk'' representative := by
  exact (Quotient.sound'
    (DyadicScalePoint.equivalent_finer representative shift)).symm

/-- Hull lattice absolute value is nonexpansive.  Both representatives are
moved to one common scale, where this is exactly the primitive external
Lipschitz axiom. -/
theorem dist_latticeAbs_le (first second :
    DyadicBalancedHull model modelTheory) :
    dist (latticeAbs modelTheory first) (latticeAbs modelTheory second) ≤
      dist first second := by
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
        Quotient.mk'' firstRepresentative := by
    exact atScale_radialContractionPow_eq_mk modelTheory firstRepresentative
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
  have absFirstEq :
      atScale modelTheory commonExponent (model.latticeAbs firstPoint) =
        latticeAbs modelTheory (Quotient.mk'' firstRepresentative) := by
    rw [latticeAbs_mk]
    rw [show model.latticeAbs firstPoint =
      radialContractionPow model secondRepresentative.exponent
        (model.latticeAbs firstRepresentative.point) by
          exact latticeAbs_radialContractionPow_of_isModel_rationalRealBanachLatticeAxiomTheory
            (modelTheory := modelTheory) _ _]
    exact atScale_radialContractionPow_eq_mk modelTheory
      (DyadicScalePoint.latticeAbs firstRepresentative)
      secondRepresentative.exponent
  have absSecondEq :
      atScale modelTheory commonExponent (model.latticeAbs secondPoint) =
        latticeAbs modelTheory (Quotient.mk'' secondRepresentative) := by
    rw [latticeAbs_mk]
    rw [show commonExponent = secondRepresentative.exponent +
      firstRepresentative.exponent by
        dsimp only [commonExponent]
        omega]
    rw [show model.latticeAbs secondPoint =
      radialContractionPow model firstRepresentative.exponent
        (model.latticeAbs secondRepresentative.point) by
          exact latticeAbs_radialContractionPow_of_isModel_rationalRealBanachLatticeAxiomTheory
            (modelTheory := modelTheory) _ _]
    exact atScale_radialContractionPow_eq_mk modelTheory
      (DyadicScalePoint.latticeAbs secondRepresentative)
      firstRepresentative.exponent
  rw [← absFirstEq, ← absSecondEq, ← firstEq, ← secondEq,
    dist_atScale modelTheory, dist_atScale modelTheory]
  have externalDistance := model.latticeAbs_lipschitz.dist_le_mul
    firstPoint secondPoint
  norm_num at externalDistance
  exact mul_le_mul_of_nonneg_left externalDistance (by positivity)

/-- Hull lattice absolute value is globally one-Lipschitz. -/
theorem latticeAbs_lipschitz :
    LipschitzWith 1 (latticeAbs modelTheory) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  norm_num
  exact dist_latticeAbs_le modelTheory first second

end DyadicBalancedHull

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
