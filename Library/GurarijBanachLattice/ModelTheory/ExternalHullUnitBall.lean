import GurarijBanachLattice.ModelTheory.ExternalHullBanachLattice

/-!
# Recovering the external unit ball from its reconstructed hull

The scale-zero carrier map is promoted to an equivalence onto the closed unit
ball of the reconstructed real Banach lattice.  Its metric normalization and
the five primitive bounded-language symbols are identified explicitly.  This
supplies the previously isolated reconstruction direction for the concrete
rational axiom theory.
-/

namespace GurarijBanachLattice

noncomputable section

universe u

namespace BoundedUnitBall.ExternalStructure

attribute [local instance] metricSpace completeSpace
attribute [local instance] BoundedUnitBall.Structure.normedAddCommGroup
  BoundedUnitBall.Structure.normedSpace BoundedUnitBall.Structure.lattice
  BoundedUnitBall.Structure.realBanachLattice

namespace DyadicBalancedHull

variable {model : ExternalStructure.{u}}
    (modelTheory : model.IsModel rationalRealBanachLatticeAxiomTheory)

/-- The reconstructed real Banach lattice, bundled for the bounded-language
interpretation. -/
def reconstructedStructure : BoundedUnitBall.Structure.{u} :=
  BoundedUnitBall.Structure.ofRealBanachLattice
    (DyadicBalancedHull model modelTheory)

/-- The scale-zero copy of an external point, regarded as a point of the
closed unit ball of the reconstructed hull. -/
def ofCarrierUnitBall (point : model.Carrier) :
    (reconstructedStructure modelTheory).Ball :=
  ⟨ofCarrier modelTheory point, by
    change norm modelTheory (ofCarrier modelTheory point) ≤ 1
    rw [norm_ofCarrier]
    exact (model.normPredicate point).2.2⟩

/-- The scale-zero unit-ball map is injective. -/
theorem ofCarrierUnitBall_injective :
    Function.Injective (ofCarrierUnitBall modelTheory) := by
  intro first second equality
  apply ofCarrier_injective modelTheory
  exact congrArg Subtype.val equality

/-- Every point of the reconstructed closed unit ball is represented at
external scale zero. -/
theorem ofCarrierUnitBall_surjective :
    Function.Surjective (ofCarrierUnitBall modelTheory) := by
  intro point
  have pointBound : ‖point.1‖ ≤ (2 : ℝ) ^ 0 := by
    simpa only [pow_zero] using point.2
  obtain ⟨carrierPoint, carrierPointEq⟩ :=
    exists_atScale_of_norm_le modelTheory 0 point.1 pointBound
  refine ⟨carrierPoint, Subtype.ext ?_⟩
  exact carrierPointEq

/-- The external carrier is equivalent to the reconstructed closed unit
ball through its scale-zero copy. -/
def ofCarrierUnitBallEquiv :
    model.Carrier ≃ (reconstructedStructure modelTheory).Ball :=
  Equiv.ofBijective (ofCarrierUnitBall modelTheory)
    ⟨ofCarrierUnitBall_injective modelTheory,
      ofCarrierUnitBall_surjective modelTheory⟩

/-- The scale-zero equivalence preserves the bounded metric and every
primitive symbol. -/
def reconstructedIsomorphism :
    ExternalStructure.Isomorphism model
      (ExternalStructure.ofBundled (reconstructedStructure modelTheory)) where
  toEquiv := ofCarrierUnitBallEquiv modelTheory
  dist_eq := by
    intro first second
    change dist (ofCarrierUnitBall modelTheory first)
      (ofCarrierUnitBall modelTheory second) = dist first second
    rw [ClosedUnitBall.dist_eq_half_norm, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← dist_eq_norm]
    change (1 / 2 : ℝ) *
      dist (ofCarrier modelTheory first) (ofCarrier modelTheory second) =
        dist first second
    rw [dist_ofCarrier modelTheory]
    ring
  map_zero := by
    apply Subtype.ext
    rfl
  map_neg := by
    intro point
    apply Subtype.ext
    rfl
  map_midpoint := by
    intro left right
    apply Subtype.ext
    exact ofCarrier_midpoint modelTheory left right
  map_latticeAbs := by
    intro point
    apply Subtype.ext
    change ofCarrier modelTheory (model.latticeAbs point) =
      |ofCarrier modelTheory point|
    rw [abs_eq_latticeAbs modelTheory, latticeAbs_ofCarrier]
  map_normPredicate := by
    intro point
    apply Subtype.ext
    change norm modelTheory (ofCarrier modelTheory point) =
      (model.normPredicate point : ℝ)
    exact norm_ofCarrier modelTheory point

end DyadicBalancedHull

/-- Every model of the concrete rational axioms is the closed unit ball of
the real Banach lattice reconstructed by its dyadic balanced hull. -/
theorem modelsReconstructFromRationalAxiomTheory :
    ModelsReconstructFromRationalAxiomTheory.{u} := by
  intro model modelTheory
  exact ⟨DyadicBalancedHull.reconstructedStructure modelTheory,
    ⟨DyadicBalancedHull.reconstructedIsomorphism modelTheory⟩⟩

/-- The concrete rational axioms characterize the intended external unit
balls in both directions. -/
theorem identifiesRationalRealBanachLatticeAxiomTheory :
    IdentifiesRationalRealBanachLatticeAxiomTheory.{u} :=
  identifiesRationalRealBanachLatticeAxiomTheory_iff_reconstructs.mpr
    modelsReconstructFromRationalAxiomTheory

/-- The larger finite-inductive semantic theory inherits the concrete
reconstruction theorem. -/
theorem modelsReconstructFromFiniteInductiveTheory :
    ModelsReconstructFromFiniteInductiveTheory.{u} :=
  modelsReconstructFromFiniteInductiveTheory_of_rationalAxioms
    modelsReconstructFromRationalAxiomTheory

/-- The finite-inductive semantic theory also characterizes intended unit
balls in both directions. -/
theorem identifiesFiniteInductiveRealBanachLatticeTheory :
    IdentifiesFiniteInductiveRealBanachLatticeTheory.{u} :=
  identifiesFiniteInductive_iff_reconstructs.mpr
    modelsReconstructFromFiniteInductiveTheory

end BoundedUnitBall.ExternalStructure

end

end GurarijBanachLattice
