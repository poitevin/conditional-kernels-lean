import NakanoLattices.MetricImaginaries.BinaryProductRatios
import NakanoLattices.ParameterBands.ScaledSupportComponentDifference

/-! The two matchings in Proposition 11.9. The true index matches u
with w, the false index matches u with a − w. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "joins" => coordinateModelCountableSup (μ K)
local notation "hj" => coordinateModelCountableSup_isLUB (μ K)
local notation "massData" => coordinateModelMeasureData (μ K)

local notation "σ" => booleanScalarSupport joins hj

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open scoped symmDiff

local notation "D" => fun i => H K ∆ bitEvent K true i
local notation "cell" => fun i j => bitEvent K false i ⊓ bitEvent K true j
local notation "diff" => fun i => u K - part K true i
local notation "r" => K.lower
local notation "bound" => ((2 : ℝ) ^ (-1 / r))

/-- For the given order these are cells (1,0) and (0,1). For the
transposed order they are (1,1) and (0,0). -/
theorem difference_cells (i : Bool) : D i = cell true (!i) ⊔ cell false i := by
  change H K ∆ bitEvent K true i = _
  rw [H, symmDiff_def, sdiff_eq, sdiff_eq, bit_compl, bit_compl, inf_comm (bitEvent K true i)]
  rfl

theorem differences :
    H K ∆ J K = cell true false ⊔ cell false true ∧
    H K ∆ (J K)ᶜ = cell true true ⊔ cell false false := by
  rw [J, bit_compl]
  exact ⟨difference_cells K true, difference_cells K false⟩

theorem difference_mass (i : Bool) : (massData).mass (D i) = 1 / 2 := by
  have hd : Disjoint (cell true (!i)) (cell false i) := by
    refine Disjoint.mono inf_le_left inf_le_left ?_
    rw [show bitEvent K false false = (H K)ᶜ from (bit_compl K false true).symm]
    exact disjoint_compl_right
  rw [difference_cells, booleanMeasureMass_sup_of_disjoint joins hj massData hd,
    cell_mass, cell_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem abs_difference (i : Bool) : |diff i| = ind K (D i) := by
  have hl : (liftEvent K (H K) ∆ liftEvent K (bitEvent K true i)).1 = D i := by
    simp only [symmDiff_eq_sup_sdiff_inf, sdiff_eq]
    change (H K ⊔ bitEvent K true i) ⊓
      (σ (a K).scalar ⊓ (H K ⊓ bitEvent K true i)ᶜ) = _
    rw [full_support, top_inf_eq]
  change |ind K (H K) - ind K (bitEvent K true i)| = _
  rw [ind_projection, ind_projection, ind_projection, ← hl]
  exact abs_sub_supportComponents (a K) (unit_nonneg K) (liftEvent K (H K))
    (liftEvent K (bitEvent K true i))

theorem modular_difference (i : Bool) : cutModular (diff i) = 1 / 2 := by
  calc
    _ = cutModular |diff i| := by
      rw [cutModular, cutModular, scalar_abs, booleanNakanoModular_abs]
    _ = _ := by rw [abs_difference, modular_ind, difference_mass]

theorem other_difference (i : Bool) : v K - part K true (!i) = -(diff i) := by
  apply eq_neg_of_add_eq_zero_left
  change v K - part K true (!i) + (u K - part K true i) = 0
  rw [add_comm, sub_add_sub_comm, (components K).2.2.2.1, sum_parts, sub_self]

theorem bound_pos : 0 < bound := Real.rpow_pos_of_pos (by norm_num) _

/-- The lower exponent is the minimum of K. Since the modular is
one half, the maximum in the upper modular bound is the lower power. -/
theorem norm_bounds (i : Bool) : bound ≤ ‖diff i‖ ∧ ‖diff i‖ ≤ 1 := by
  have hr : 0 < r := zero_lt_one.trans_le (K.one_le K.isLeast_lower.1)
  have hu : ‖diff i‖ ≤ 1 := by
    apply (norm_le_one_iff_modular_le_one _).mpr
    rw [← cutModular, modular_difference]
    norm_num
  have hb := (booleanNakanoLuxemburgGauge_modular_bounds joins hj massData (exponent K).scalar
    (exponent K).one_le_lower (exponent K).lower_le_upper (exponent K).full
    (diff i).scalar (diff i).finite_modular).2
  have hn : 0 < ‖diff i‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hm := modular_difference K i
    rw [hz, cutModular, scalar_zero, booleanNakanoModular_zero] at hm
    exact (show (0 : ℝ≥0∞) < 1 / 2 from ENNReal.div_pos (by norm_num) (by norm_num)).ne hm
  have hpow := Real.rpow_le_rpow_of_exponent_ge hn hu (exponent K).lower_le_upper
  rw [← norm_eq_gauge (diff i), ← cutModular, modular_difference, max_eq_left hpow] at hb
  have hlo := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at hlo
  refine ⟨(Real.rpow_le_rpow_iff (bound_pos K).le (norm_nonneg _) hr).mp ?_, hu⟩
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hr.ne',
    Real.rpow_neg_one, ← one_div]
  exact hlo

end
end NakanoLattices.MetricImaginaries.BinaryProduct
