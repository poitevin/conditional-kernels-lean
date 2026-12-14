import ConditionalKernelsPaper.Thresholds

namespace NakanoLattices.NormalizedLebesgueProduct

open Axioms2 BooleanNakanoSpace ConditionalKernelsNondividing MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false



variable {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W]
  (μ : Measure Z) (ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

local notation "ρ" => μ.prod ν
local instance : CompleteBooleanAlgebra (MeasureAlgebra ρ) := coordinateModelBooleanAlgebra ρ
local instance : BooleanAlgebra (MeasureAlgebra ρ) := (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra
local instance : Min (MeasureAlgebra ρ) :=
  (coordinateModelBooleanAlgebra ρ).toBooleanAlgebra.toLattice.toSemilatticeInf.toMin
local notation "β" => canonicalCoordinate ρ
local notation "π" => firstCoordinate ρ
local notation "M" => coordinateModelMeasureData ρ
local notation "j" => coordinateModelCountableSup ρ
local notation "hj" => coordinateModelCountableSup_isLUB ρ
local notation "H" => firstCoordinateSubalgebra ρ
local notation "hH" => firstCoordinateSubalgebra_countableSupClosed ρ
local notation "hfin" => MeasureAlgebra.mass_ne_top ρ ⊤
local notation "Pr" => booleanEventProbability M hfin H hH
local notation "χ" => booleanScalarIndicator j hj


private theorem column_intersection {U : Set Z} {S : Set W}
    (hU : MeasurableSet U) (hS : MeasurableSet S) :
    (π).value U hU ⊓ (β).value (univ ×ˢ S) (MeasurableSet.univ.prod hS) =
      (β).value (U ×ˢ S) (hU.prod hS) := by
  change (β).value (Prod.fst ⁻¹' U) (measurable_fst hU) ⊓ _ = _
  rw [← (β).map_inter hj _ _ (measurable_fst hU) (MeasurableSet.univ.prod hS)]
  congr 1
  ext x
  simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and]

private theorem column_probability {S : Set W}
    (hS : MeasurableSet S) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hmass : ν S = ENNReal.ofReal r) :
    Pr ((β).value (univ ×ˢ S) (MeasurableSet.univ.prod hS)) = booleanScalarConst j hj r := by
  apply paper_constant_probability M hfin H hH _ hr hr₁
  intro d hd
  obtain ⟨V, hV, rfl⟩ := (mem_firstCoordinateSubalgebra_iff ρ d).mp hd
  rw [rectangle_inter_cylinder_mass μ ν hV MeasurableSet.univ hS, inter_univ, hmass]
  change μ V * ENNReal.ofReal r = ENNReal.ofReal r * MeasureAlgebra.mass ρ
    (MeasureAlgebra.ofSet ρ (Prod.fst ⁻¹' V) (measurable_fst hV))
  rw [MeasureAlgebra.mass_ofSet, measurePreserving_fst.measure_preimage hV.nullMeasurableSet, mul_comm]

/-- The conditional mass at one is the second-factor mass on the first-coordinate event
`U`, and zero on its complement. -/
theorem paper_rectangle_probability {U : Set Z} {S : Set W}
    (hU : MeasurableSet U) (hS : MeasurableSet S) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hmass : ν S = ENNReal.ofReal r) :
    Pr ((β).value (U ×ˢ S) (hU.prod hS)) =
      booleanScalarMul j hj (χ ((π).value U hU)) (booleanScalarConst j hj r) := by
  rw [← column_intersection μ ν hU hS,
    booleanEventProbability_inf_of_mem M hfin H hH _ _
      ((mem_firstCoordinateSubalgebra_iff ρ _).mpr ⟨U, hU, rfl⟩),
    column_probability μ ν hS r hr hr₁ hmass]

/-- Every moving threshold in the uniform factor has the required
conditional mass, with no restriction on the first probability space. -/
theorem paper_uniform_probability (r : unitInterval) :
    let ω := μ.prod (volume : Measure unitInterval)
    letI : CompleteBooleanAlgebra (MeasureAlgebra ω) := coordinateModelBooleanAlgebra ω
    booleanEventProbability (coordinateModelMeasureData ω) (MeasureAlgebra.mass_ne_top ω ⊤)
      (firstCoordinateSubalgebra ω) (firstCoordinateSubalgebra_countableSupClosed ω)
      ((canonicalCoordinate ω).value (univ ×ˢ Iic r) (MeasurableSet.univ.prod measurableSet_Iic)) =
        booleanScalarConst (coordinateModelCountableSup ω) (coordinateModelCountableSup_isLUB ω) r := by
  exact column_probability μ volume measurableSet_Iic r r.2.1 r.2.2 (unitInterval.volume_Iic r)

end
end NakanoLattices.NormalizedLebesgueProduct
