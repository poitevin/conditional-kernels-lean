import NakanoLattices.MetricImaginaries.BinaryProductCells
import NakanoLattices.MetricImaginaries.BinaryProductModel
import NakanoLattices.ParameterBands.SupportComponents
import NakanoLattices.Conditioning.ConditionalEventProbability

/-! The unit and its four components in Proposition 11.9. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "β" => canonicalCoordinate (μ K)
local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

local notation "χ" => booleanScalarIndicator joins hj
local notation "σ" => booleanScalarSupport joins hj

def ind (b : Events K) : Space K :=
  ⟨χ b, (booleanNakanoModular_indicator joins hj massData b (exponent K).scalar).trans_lt
    (finite K b).lt_top⟩

theorem modular_ind (b : Events K) : cutModular (ind K b) = (massData).mass b :=
  booleanNakanoModular_indicator joins hj massData b (exponent K).scalar

theorem support_ind (b : Events K) : σ (ind K b).scalar = b :=
  booleanScalarSupport_indicator joins hj b

abbrev a := ind K ⊤
abbrev part (k i : Bool) := ind K (bitEvent K k i)
abbrev u := part K false true
abbrev v := part K false false
abbrev w := part K true true

theorem unit_scalar :
    (a K).scalar = (coordinateModelScalar (μ K) (fun _ => (1 : ℝ)) measurable_const).toRational := by
  simpa only [(β).map_univ, indicator_univ] using
    booleanScalarIndicator_coordinate (β) univ MeasurableSet.univ

theorem unit_modular : cutModular (a K) = 1 := by
  rw [a, modular_ind, ← (β).map_univ]
  change MeasureAlgebra.mass (μ K) (MeasureAlgebra.ofSet (μ K) univ MeasurableSet.univ) = _
  rw [MeasureAlgebra.mass_ofSet, measure_univ]

theorem unit_norm : ‖a K‖ = 1 := by
  have hu := (norm_le_one_iff_modular_le_one (a K)).mpr (unit_modular K).le
  refine le_antisymm hu ?_
  have hb := (booleanNakanoLuxemburgGauge_modular_bounds joins hj massData (exponent K).scalar
    (exponent K).one_le_lower (exponent K).lower_le_upper (exponent K).full
    (a K).scalar (a K).finite_modular).2
  rw [← norm_eq_gauge (a K), ← cutModular, unit_modular, ENNReal.one_le_ofReal] at hb
  exact hb.trans (max_le
    (Real.rpow_le_self_of_le_one (norm_nonneg _) hu (exponent K).one_le_lower)
    (Real.rpow_le_self_of_le_one (norm_nonneg _) hu
      ((exponent K).one_le_lower.trans (exponent K).lower_le_upper)))

theorem unit_nonneg : 0 ≤ a K := by
  apply scalar_le_iff.mpr
  intro r
  change (0 : Space K).scalar.cut r ≤ (χ ⊤).cut r
  rw [scalar_zero, booleanScalarConst_cut, booleanScalarIndicator_cut]
  by_cases hr : r < 0
  · simp [hr, Rat.cast_lt_zero.mpr hr]
  · simp [hr, mt Rat.cast_lt_zero.mp hr]

theorem ind_projection (b : Events K) : ind K b = eventProjection b (a K) := by
  apply BooleanNakanoSpace.ext
  rw [scalar_eventProjection]
  change χ b = booleanScalarOnEvent (cSup := joins) (hcSup := hj) b (χ ⊤)
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanScalarOnEvent_cut, booleanScalarIndicator_cut, booleanScalarIndicator_cut]
  split_ifs <;> simp

theorem component (b : Events K) :
    0 ≤ ind K b ∧ ind K b ≤ a K ∧ ind K b ⊓ (a K - ind K b) = 0 := by
  have hb : b ≤ σ (a K).scalar := by rw [a, support_ind]; exact le_top
  rw [ind_projection]
  exact (supportComponent (a K) (unit_nonneg K) ⟨b, hb⟩).property

/-- Norm monotonicity puts all four components in the unit ball. -/
theorem ind_norm_le (b : Events K) : ‖ind K b‖ ≤ 1 := by
  have h := component K b
  refine le_trans (norm_le_norm_of_abs_le_abs (show |ind K b| ≤ |a K| from ?_)) (unit_norm K).le
  rw [abs_of_nonneg h.1, abs_of_nonneg (unit_nonneg K)]
  exact h.2.1

theorem sum_parts (k i : Bool) : part K k i + part K k (!i) = a K := by
  rw [part, part, ← bit_compl, ind_projection, ind_projection, eventProjection_add_compl]

theorem other_part (k i : Bool) : a K - part K k i = part K k (!i) :=
  sub_eq_of_eq_add' (sum_parts K k i).symm

theorem part_positive (k i : Bool) : 0 < part K k i := by
  refine lt_of_le_of_ne (component K _).1 ?_
  intro hz
  have h : cutModular (part K k i) = 1 / 2 :=
    (modular_ind K _).trans (bitEvent_mass K k i)
  rw [← hz, cutModular, scalar_zero, booleanNakanoModular_zero] at h
  exact (show (0 : ℝ≥0∞) < 1 / 2 from ENNReal.div_pos (by norm_num) (by norm_num)).ne h

theorem parts_disjoint (k i : Bool) : LatticeDisjoint (part K k i) (part K k (!i)) := by
  apply (disjoint_iff_support _ _).mpr
  change σ (part K k i).scalar ⊓ σ (part K k (!i)).scalar = ⊥
  rw [part, part, support_ind, support_ind, ← bit_compl, inf_compl_eq_bot]

theorem components :
    0 < u K ∧ 0 < v K ∧ LatticeDisjoint (u K) (v K) ∧ u K + v K = a K ∧
    ‖u K‖ ≤ 1 ∧ ‖v K‖ ≤ 1 ∧ ‖w K‖ ≤ 1 ∧ ‖a K - w K‖ ≤ 1 := by
  refine ⟨part_positive K _ _, part_positive K _ _, parts_disjoint K false true,
    sum_parts K false true, ind_norm_le K _, ind_norm_le K _, ind_norm_le K _, ?_⟩
  rw [w, other_part]
  exact ind_norm_le K _

end
end NakanoLattices.MetricImaginaries.BinaryProduct
