import NakanoLattices.MetricImaginaries.BinaryProductRange

/-! The two Boolean partitions in Proposition 11.9. In the selector
argument false denotes the first bit and true the second. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

def digit (k : Bool) (x : Sample K) : Bool := if k then x.2.1 else x.1.2

theorem digit_preserving (k : Bool) : MeasurePreserving (digit K k) (μ K) bit := by
  cases k
  · exact (measurePreserving_snd (μ := ρ K) (ν := bit)).comp measurePreserving_fst
  · exact (measurePreserving_fst (μ := bit) (ν := (volume : Measure unitInterval))).comp
      measurePreserving_snd

def bitSet (k i : Bool) := digit K k ⁻¹' {i}

theorem measurable_bitSet (k i : Bool) : MeasurableSet (bitSet K k i) :=
  (digit_preserving K k).measurable (measurableSet_singleton _)

def bitEvent (k i : Bool) : Events K :=
  (β).value (bitSet K k i) (measurable_bitSet K k i)

abbrev H := bitEvent K false true
abbrev J := bitEvent K true true

theorem bit_compl (k i : Bool) : (bitEvent K k i)ᶜ = bitEvent K k (!i) := by
  rw [bitEvent, bitEvent, ← (β).map_compl]
  congr 1
  ext x
  simp only [bitSet, mem_compl_iff, mem_preimage, mem_singleton_iff]
  cases digit K k x <;> cases i <;> decide

theorem bitEvent_mass (k i : Bool) : (massData).mass (bitEvent K k i) = 1 / 2 := by
  change MeasureAlgebra.mass (μ K) (MeasureAlgebra.ofSet (μ K) _ (measurable_bitSet K k i)) = _
  rw [MeasureAlgebra.mass_ofSet, bitSet, (digit_preserving K k).measure_preimage
    (measurableSet_singleton i).nullMeasurableSet, bit_mass, div_eq_mul_inv, one_mul]

theorem cylinder_cell_mass (i j : Bool) {U : Set K.values} (hU : MeasurableSet U) :
    (massData).mass ((exponentEvents K).value U hU ⊓
      (bitEvent K false i ⊓ bitEvent K true j)) = ρ K U / 4 := by
  have hq := (exponent_preserving K).measurable hU
  change (massData).mass ((β).value _ hq ⊓ _) = _
  rw [bitEvent, bitEvent, ← (β).map_inter hj, ← (β).map_inter hj]
  change MeasureAlgebra.mass (μ K) (MeasureAlgebra.ofSet (μ K) _
    (hq.inter ((measurable_bitSet K false i).inter (measurable_bitSet K true j)))) = _
  rw [MeasureAlgebra.mass_ofSet]
  have he : exponentCoord K ⁻¹' U ∩ (bitSet K false i ∩ bitSet K true j) =
      (U ×ˢ {i}) ×ˢ ({j} ×ˢ univ) := by
    ext x
    simp [bitSet, digit, exponentCoord, and_assoc]
  rw [he, μ, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
    bit_mass, bit_mass, mul_one, mul_assoc, div_eq_mul_inv,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
  norm_num

theorem cell_mass (i j : Bool) :
    (massData).mass (bitEvent K false i ⊓ bitEvent K true j) = 1 / 4 := by
  simpa only [(exponentEvents K).map_univ, top_inf_eq, measure_univ] using
    cylinder_cell_mass K i j MeasurableSet.univ

/-- The independence identity used later to compare the two coefficients. -/
theorem cylinder_bit_mass (i : Bool) {U : Set K.values} (hU : MeasurableSet U) :
    (massData).mass (bitEvent K false i ⊓ (exponentEvents K).value U hU) = ρ K U / 2 := by
  have hq := (exponent_preserving K).measurable hU
  change (massData).mass (_ ⊓ (β).value _ hq) = _
  rw [bitEvent, ← (β).map_inter hj]
  change MeasureAlgebra.mass (μ K) (MeasureAlgebra.ofSet (μ K) _
    ((measurable_bitSet K false i).inter hq)) = _
  rw [MeasureAlgebra.mass_ofSet]
  have he : bitSet K false i ∩ exponentCoord K ⁻¹' U = (U ×ˢ {i}) ×ˢ univ := by
    ext x
    simp [bitSet, digit, exponentCoord, and_comm]
  rw [he, μ, Measure.prod_prod, Measure.prod_prod, measure_univ, bit_mass, mul_one, div_eq_mul_inv]

end
end NakanoLattices.MetricImaginaries.BinaryProduct
