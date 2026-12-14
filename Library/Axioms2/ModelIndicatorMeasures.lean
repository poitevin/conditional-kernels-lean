import Axioms2.IndicatorDerivativeMeasure

/-! Apply the indicator-measure construction to the compiled Nakano theory. -/

namespace Axioms2

open ContinuousLogic Nakano.ContinuousLogic GurarijBanachLattice
open Set

noncomputable section

universe v

private def pullbackScalingModular
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {r s : ℝ} (Θ : ScalingModular F r s) (J : LatticeLinearIsometry E F) :
    ScalingModular E r s where
  value x := Θ.value (J x)
  continuous := Θ.continuous.comp J.toLinearIsometry.continuous
  nonneg x := Θ.nonneg (J x)
  eq_zero_iff x := (Θ.eq_zero_iff (J x)).trans (by
    rw [← J.map_zero]
    exact J.toLinearIsometry.injective.eq_iff)
  disjoint_add := by
    intro x y hd
    change Θ.value (J (x + y)) = Θ.value (J x) + Θ.value (J y)
    rw [J.map_add]
    apply Θ.disjoint_add
    rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, hd, J.map_zero]
  monotone_abs := by
    intro x y hxy
    apply Θ.monotone_abs
    rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← sup_eq_right, ← J.map_sup,
      sup_eq_right.mpr hxy]
  convex := by
    have h := Θ.convex.comp_linearMap J.toLinearIsometry.toLinearMap
    simpa only [Set.preimage_univ] using h
  power_window := by
    intro t ht x
    rw [J.map_smul]
    exact Θ.power_window t ht (J x)

variable {parameters : LanguageParameters} {interval : WeightedDefect.ExponentInterval}
  {M : Structure.{0, 0, 0, v} (nakanoSignature parameters)}
  (hM : Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => BanachLatticeTheory.ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)

local instance : RealBanachLattice E where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The ambient model modular with its real convexity and scaling window. -/
def modelScalingModular : ScalingModular E interval.lower interval.upper where
  value := modelModular hM
  continuous := continuous_modelModular hM
  nonneg := modelModular_nonneg hM
  eq_zero_iff := modelModular_eq_zero_iff hM
  disjoint_add := fun _ _ hd => modelModular_disjoint_add hM hd
  monotone_abs := fun _ _ hxy => modelModular_mono_abs hM hxy
  convex := modelModular_convex hM
  power_window := modelModular_scale hM

local instance : ConditionallyCompleteLattice E := modelConditionallyCompleteLattice hM

/-- The model modular restricted to the represented principal band. -/
def modelPrincipalBandScalingModular (u : E) (hu : 0 ≤ u) :=
  let S := principalBandSublattice u hu
  letI := S.spaceRealBanachLattice
  pullbackScalingModular (modelScalingModular hM) S.inclusion

/-- The two finite measures and the bounded exponent on the complete
coordinate space of a principal band of the model. -/
def modelPrincipalBandIndicatorMeasures (u : E) (hu : 0 ≤ u) :=
  let S := principalBandSublattice u hu
  letI := S.spaceRealBanachLattice
  let R := modelPrincipalBandRepresentation hM u hu
  let Θ := modelPrincipalBandScalingModular hM u hu
  let hb := principalBand_disjointSequences_normNull (model_disjointSequences_normNull hM) hu
  let hr : 0 ≤ interval.lower := zero_le_one.trans interval.one_le_lower
  let hrs := interval.lower_le_upper
  (indicatorMeasure R Θ.toIndicatorModular hb, indicatorDerivativeMeasure R Θ hb hr hrs,
    indicatorExponent R Θ hb hr hrs)

end
end Axioms2
