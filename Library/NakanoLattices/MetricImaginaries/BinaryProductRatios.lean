import NakanoLattices.MetricImaginaries.BinaryProductComponents
import NakanoLattices.MeasureAlgebras.MarginalFactorization
import NakanoLattices.ParameterBands.PositiveGeneratorExponent
import NakanoLattices.ParameterBands.RelativeProductComponents
import NakanoLattices.ParameterBands.RatioTrace

/-! Proposition 11.9. The two ratios on the support of the unit and
the exponent events determined by the unit alone. -/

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

local instance productCompleteLattice : CompleteLattice (Events K) := (productComplete K).toCompleteLattice
local instance productInf : SemilatticeInf (Events K) := (productLattice K).toSemilatticeInf
local instance productMin : Min (Events K) := (productInf K).toMin
local instance productSup : SemilatticeSup (Events K) := (productLattice K).toSemilatticeSup
local instance productMax : Max (Events K) := (productSup K).toMax

local instance relative {C : Type*} [CompleteBooleanAlgebra C] (d : C) :
    CompleteBooleanAlgebra (Iic d) := principalIdealCompleteBooleanAlgebra d

local notation "s" => σ (a K).scalar
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "hj₀" => fun _ => isLUB_iSup
local notation "R" => supportRatioAlgebra ({u K, v K} : Set (Space K)) (a K)
local notation "R₀" => supportRatioAlgebra ({a K} : Set (Space K)) (a K)
local notation "Q" => positiveGeneratorExponentCoordinate (a K) K.compact.measurableSet (exponent_full K)
local notation "π" => firstCoordinate (μ K)
local notation "A" => firstCoordinateSubalgebra (μ K)

theorem generated : a K ∈ ClosedBanachSublattice.generated ({u K, v K} : Set (Space K)) := by
  rw [← (components K).2.2.2.1]
  exact (ClosedBanachSublattice.generated _).toClosedSubmodule.add_mem
    (ClosedBanachSublattice.subset_generated _ (by simp))
    (ClosedBanachSublattice.subset_generated _ (by simp))

theorem full_support : s = ⊤ := support_ind K ⊤

def liftEvent (b : Events K) : Iic s := ⟨b, le_top.trans_eq (full_support K).symm⟩

/-- Division by the unit does not change a cut when it is read back
in the original algebra. -/
theorem ratio_cut (x : Space K) (r : ℚ) :
    ((supportRatio (a K) x).cut r).1 = x.scalar.cut r := by
  obtain ⟨f, hf, he⟩ := exists_coordinateModelScalar_toRational_eq (μ K) x.scalar
  rw [supportRatio_coordinate (a K) (β) (fun _ => 1) f measurable_const hf x
    (unit_scalar K).symm he, ← he]
  change s ⊓ (β).value ((fun z => f z / 1) ⁻¹' Ioi (r : ℝ)) ((hf.div measurable_const) measurableSet_Ioi) =
    (β).value (f ⁻¹' Ioi (r : ℝ)) (hf measurableSet_Ioi)
  rw [full_support, top_inf_eq]
  simp only [div_one]

theorem ratio_part (i : Bool) : supportRatio (a K) (part K false i) =
    booleanScalarIndicator j hj₀ (liftEvent K (bitEvent K false i)) := by
  rw [part, ind_projection]
  exact supportRatio_anchorComponent (a K) (liftEvent K (bitEvent K false i))

theorem ratios :
    supportRatio (a K) (u K) = booleanScalarIndicator j hj₀ (liftEvent K (H K)) ∧
    supportRatio (a K) (v K) = booleanScalarIndicator j hj₀ (liftEvent K (H K)ᶜ) ∧
    supportRatio (a K) (a K) = booleanScalarConst j hj₀ 1 := by
  refine ⟨ratio_part K true, ?_, supportRatio_anchor (a K)⟩
  rw [H, bit_compl]
  exact ratio_part K false

theorem exponent_event {U : Set K.values} (hU : MeasurableSet U) :
    ((Q).value U hU).1 = (exponentEvents K).value U hU := by
  have hm := (MeasurableEmbedding.subtype_coe K.compact.measurableSet).measurableSet_image' hU
  change ((booleanScalarEvaluation j hj₀ (conditionalScaleSupportExponent (a K))).value
    (Subtype.val '' U) hm).1 = _
  rw [conditionalScaleSupportExponent, booleanScalarEvaluation_restrict_value joins hj s (exponent K).scalar j hj₀ hm,
    full_support, top_inf_eq]
  rw [show booleanScalarEvaluation joins hj (exponent K).scalar = _ from evaluation K]
  change (exponentEvents K).value (Subtype.val ⁻¹' (Subtype.val '' U)) (measurable_subtype_coe hm) = _
  congr 1
  exact preimage_image_eq _ Subtype.val_injective

theorem singleton_algebra (b : Iic s) :
    b ∈ R₀ ↔ ∃ U : Set K.values, ∃ hU : MeasurableSet U, (exponentEvents K).value U hU = b.1 := by
  rw [mem_supportRatioAlgebra_singleton_iff_exponentEvent (a K) K.compact.measurableSet (exponent_full K)]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, (exponent_event K hU).symm⟩
  · rintro ⟨U, hU, he⟩
    exact ⟨U, hU, Subtype.ext ((exponent_event K hU).trans he)⟩

end
end NakanoLattices.MetricImaginaries.BinaryProduct
