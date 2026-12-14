import NakanoLattices.MetricImaginaries.BinaryProductRatios

/-! Proposition 11.9. On the support of the unit, the algebra of the
ordered parameters is exactly that of the marginal (q,i). -/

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

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

local notation "s" => σ (a K).scalar
local notation "j" => fun f : ℕ → _ => ⨆ n, f n
local notation "hj₀" => fun _ => isLUB_iSup
local notation "R" => supportRatioAlgebra ({u K, v K} : Set (Space K)) (a K)
local notation "R₀" => supportRatioAlgebra ({a K} : Set (Space K)) (a K)
local notation "Q" => positiveGeneratorExponentCoordinate (a K) K.compact.measurableSet (exponent_full K)
local notation "π" => firstCoordinate (μ K)
local notation "A" => firstCoordinateSubalgebra (μ K)

/-- An event on this full support can be read unchanged in the original algebra. -/
def forget : BoundedLatticeHom (Iic s) (Events K) where
  toFun b := b.1
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := full_support K
  map_bot' := rfl

private theorem marginal_closed : IsCountableSupClosed j ((A).comap (forget K)) := by
  intro f hf
  change (⨆ n, f n).1 ∈ A
  rw [Iic.coe_iSup]
  exact firstCoordinateSubalgebra_countableSupClosed (μ K) (fun n => (f n).1) hf

theorem marginal_bit (i : Bool) : bitEvent K false i ∈ A :=
  (mem_firstCoordinateSubalgebra_iff (μ K) _).mpr
    ⟨Prod.snd ⁻¹' {i}, measurable_snd (measurableSet_singleton i), rfl⟩

theorem marginal_exponent (r : ℚ) :
    ((conditionalScaleSupportExponent (a K)).cut r).1 ∈ A := by
  change s ⊓ (exponent K).scalar.cut r ∈ A
  rw [full_support, top_inf_eq]
  exact (mem_firstCoordinateSubalgebra_iff (μ K) _).mpr
    ⟨Prod.fst ⁻¹' (Subtype.val ⁻¹' Ioi (r : ℝ)),
      measurable_fst (measurable_subtype_coe measurableSet_Ioi), rfl⟩

theorem ordered_le_marginal : R ≤ (A).comap (forget K) := by
  apply booleanSigmaClosure_le (marginal_closed K)
  have hpart (i : Bool) (r : ℚ) :
      (supportRatio (a K) (part K false i)).cut r ∈ (A).comap (forget K) := by
    rw [ratio_part, booleanScalarIndicator_cut]
    split_ifs
    · exact BooleanSubalgebra.top_mem
    · exact marginal_bit K i
    · exact BooleanSubalgebra.bot_mem
  rintro _ (⟨r, rfl⟩ | ⟨x, hx, r, rfl⟩)
  · exact marginal_exponent K r
  · rcases hx with rfl | hx
    · exact hpart true r
    · rw [mem_singleton_iff.mp hx]
      exact hpart false r

theorem singleton_le_ordered : R₀ ≤ R := by
  apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed _ _)
  rintro _ (⟨r, rfl⟩ | ⟨x, hx, r, rfl⟩)
  · exact subset_booleanSigmaClosure (Or.inl (mem_range_self r))
  · rw [mem_singleton_iff.mp hx, supportRatio_anchor, booleanScalarConst_cut]
    split_ifs
    · exact BooleanSubalgebra.top_mem
    · exact BooleanSubalgebra.bot_mem

theorem bit_mem (i : Bool) : liftEvent K (bitEvent K false i) ∈ R := by
  have hpart : part K false i ∈ ({u K, v K} : Set (Space K)) := by
    cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hcut : (supportRatio (a K) (part K false i)).cut 0 ∈ R :=
    subset_booleanSigmaClosure (Or.inr ⟨_, hpart, 0, rfl⟩)
  simpa only [ratio_part, booleanScalarIndicator_cut, lt_self_iff_false, if_false, zero_lt_one,
    if_true] using hcut

theorem exponent_mem {U : Set K.values} (hU : MeasurableSet U) :
    liftEvent K ((exponentEvents K).value U hU) ∈ R :=
  singleton_le_ordered K ((singleton_algebra K _).mpr ⟨U, hU, rfl⟩)

/-- Split a Borel set of (q,i) into its two Borel sections. -/
theorem marginal_mem {D : Set (K.values × Bool)} (hD : MeasurableSet D) :
    liftEvent K ((π).value D hD) ∈ R := by
  let U (i : Bool) := (fun q : K.values => (q, i)) ⁻¹' D
  have hm (i : Bool) : MeasurableSet (U i) :=
    (measurable_id.prodMk measurable_const) hD
  let b (i : Bool) := liftEvent K ((exponentEvents K).value (U i) (hm i)) ⊓
    liftEvent K (bitEvent K false i)
  have hb (i : Bool) : b i ∈ R := (R).inf_mem (exponent_mem K (hm i)) (bit_mem K i)
  suffices he : liftEvent K ((π).value D hD) = b true ⊔ b false by
    rw [he]
    exact (R).sup_mem (hb true) (hb false)
  apply Subtype.ext
  have hq (i : Bool) := (exponent_preserving K).measurable (hm i)
  change (β).value (Prod.fst ⁻¹' D) (measurable_fst hD) =
    ((β).value _ (hq true) ⊓ bitEvent K false true) ⊔
    ((β).value _ (hq false) ⊓ bitEvent K false false)
  rw [bitEvent, bitEvent, ← (β).map_inter hj, ← (β).map_inter hj, ← (β).map_union hj]
  congr 1
  ext x
  simp only [mem_preimage, mem_union, mem_inter_iff, bitSet, digit, Bool.false_eq_true,
    if_false, mem_singleton_iff, U, exponentCoord]
  rcases x with ⟨⟨q, i⟩, y⟩
  cases i <;> simp

theorem ordered_algebra (b : Iic s) : b ∈ R ↔ b.1 ∈ A := by
  refine ⟨fun h => ordered_le_marginal K h, fun h => ?_⟩
  obtain ⟨D, hD, he⟩ := (mem_firstCoordinateSubalgebra_iff (μ K) _).mp h
  exact (show liftEvent K ((π).value D hD) = b from Subtype.ext he) ▸ marginal_mem K hD

/-- The same identity for the actual trace of the parameter algebra. -/
theorem ordered_trace (b : Iic s) :
    b ∈ restrictBooleanSubalgebra (anchorSupport_le_parameterSupport (generated K))
      (parameterRatioAlgebra ({u K, v K} : Set (Space K)) K.compact.measurableSet) ↔ b.1 ∈ A := by
  rw [(parameterRatioAlgebra_restrictions _ _ (exponent_full K) _ (generated K) (unit_nonneg K)).1]
  exact ordered_algebra K b

end
end NakanoLattices.MetricImaginaries.BinaryProduct
