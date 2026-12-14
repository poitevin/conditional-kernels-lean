import NakanoLattices.MetricImaginaries.BinaryProductCoefficients
import NakanoLattices.MetricImaginaries.BinaryProductActions

/-! Comparing the two coefficients on H in Proposition 11.9. -/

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

local notation "Scalar" => IntrinsicRationalScalar (Events K) ⊥ ⊤
local notation "mulS" => booleanScalarMul joins hj
local notation "addS" => booleanScalarAdd joins hj
local notation "coef" => coordinateScalar (exponentEvents K) hj
local notation "ev" => coordinateModelScalar (μ K)

private theorem equal_iff {Z : Type} [MeasurableSpace Z]
    (c : SigmaBooleanEvaluation Z (Events K) joins)
    {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (coordinateScalar c hj f hf).toRational = (coordinateScalar c hj g hg).toRational ↔
      c.value {z | f z ≠ g z} (measurableSet_eq_fun hf hg).compl = ⊥ := by
  have h : {z | f z ≠ g z} = {z | g z < f z} ∪ {z | f z < g z} := by
    ext z
    exact (ne_iff_lt_or_gt.trans or_comm)
  have he : c.value {z | f z ≠ g z} (measurableSet_eq_fun hf hg).compl =
      c.value {z | g z < f z} (measurableSet_lt hg hf) ⊔
      c.value {z | f z < g z} (measurableSet_lt hf hg) := by
    rw [← c.map_union hj]
    congr 1
  rw [le_antisymm_iff, coordinateScalar_le_iff, coordinateScalar_le_iff, he, sup_eq_bot_iff]

variable {α γ : K.values → ℝ} (hα : Measurable α) (hγ : Measurable γ)

def piece (α γ : K.values → ℝ) (z : Sample K) :=
  if z.1.2 then α z.1.1 else γ z.1.1

include hα hγ in
theorem measurable_piece : Measurable (piece K α γ) :=
  Measurable.ite (measurable_bitSet K false true)
    (hα.comp (exponent_preserving K).measurable) (hγ.comp (exponent_preserving K).measurable)

theorem combination_piece :
    combination K hα hγ = (ev (piece K α γ) (measurable_piece K hα hγ)).toRational := by
  let h (z : K.values × Bool) := if z.2 then α z.1 else γ z.1
  have hh : Measurable h := Measurable.ite
    (measurable_snd (measurableSet_singleton true)) (hα.comp measurable_fst) (hγ.comp measurable_fst)
  exact (sections K hh).symm

theorem flip_combination (x : Space K) (hx : x.scalar = combination K hα hγ) :
    (pullback K false x).scalar = combination K hγ hα := by
  change (action K false).rationalScalarPullback x.scalar = _
  rw [hx, combination_piece, combination_piece,
    MeasurePreservingAEEquiv.rationalScalarPullback_coordinateModelScalar]
  have he : piece K α γ ∘ (action K false).forward = piece K γ α := by
    change piece K α γ ∘ permute K false = _
    funext z
    cases hi : z.1.2 <;> simp [piece, permute, hi]
  simp only [he]

theorem on_H :
    mulS (combination K hα hγ) (u K).scalar = mulS (coef α hα).toRational (u K).scalar := by
  let G := (bitSet K false true).indicator (fun _ => (1 : ℝ))
  have hg : Measurable G := measurable_const.indicator (measurable_bitSet K false true)
  have hu : (u K).scalar = (ev G hg).toRational := booleanScalarIndicator_coordinate (β) _ _
  rw [combination_piece, hu]
  change mulS _ _ = mulS (ev (α ∘ exponentCoord K)
    (hα.comp (exponent_preserving K).measurable)).toRational _
  rw [booleanScalarMul_coordinate, booleanScalarMul_coordinate]
  congr 2
  funext z
  cases hi : z.1.2 <;> simp [piece, bitSet, digit, exponentCoord, G, hi]

theorem restricted_equal :
    mulS (coef γ hγ).toRational (u K).scalar = mulS (coef α hα).toRational (u K).scalar ↔
    H K ⊓ (exponentEvents K).value {q | γ q ≠ α q} (measurableSet_eq_fun hγ hα).compl = ⊥ := by
  let G := (bitSet K false true).indicator (fun _ => (1 : ℝ))
  have hg : Measurable G := measurable_const.indicator (measurable_bitSet K false true)
  have hu : (u K).scalar = (ev G hg).toRational := booleanScalarIndicator_coordinate (β) _ _
  rw [hu]
  change mulS (ev (γ ∘ exponentCoord K) (hγ.comp (exponent_preserving K).measurable)).toRational _ =
    mulS (ev (α ∘ exponentCoord K) (hα.comp (exponent_preserving K).measurable)).toRational _ ↔
    (β).value _ (measurable_bitSet K false true) ⊓ (β).value _
      ((exponent_preserving K).measurable (measurableSet_eq_fun hγ hα).compl) = ⊥
  rw [booleanScalarMul_coordinate, booleanScalarMul_coordinate, equal_iff,
    ← (β).map_inter hj]
  have hsets : {z | (γ ∘ exponentCoord K) z * G z ≠ (α ∘ exponentCoord K) z * G z} =
      bitSet K false true ∩ exponentCoord K ⁻¹' {q | γ q = α q}ᶜ := by
    ext z
    cases hi : z.1.2 <;> simp [bitSet, digit, exponentCoord, G, hi]
  simp only [hsets]

theorem coefficients_equal
    (he : mulS (coef γ hγ).toRational (u K).scalar = mulS (coef α hα).toRational (u K).scalar) :
    (coef γ hγ).toRational = (coef α hα).toRational := by
  have hU : MeasurableSet {q | γ q ≠ α q} := (measurableSet_eq_fun hγ hα).compl
  have hz := (restricted_equal K hα hγ).mp he
  have hm := cylinder_bit_mass K true hU
  rw [show bitEvent K false true = H K from rfl, hz, ((massData).mass_eq_zero_iff _).mpr rfl] at hm
  rw [equal_iff, ← (massData).mass_eq_zero_iff, ← coordinateDistribution_apply _ hj, exponent_distribution]
  by_contra h
  exact (ENNReal.div_pos h (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).ne hm

theorem fixed_mem_anchor (x : Space K) (hx : x ∈ orderedVectors K) (hfix : pullback K false x = x) :
    x ∈ anchorVectors K := by
  obtain ⟨α, γ, hα, hγ, he⟩ := hx
  have hh := flip_combination K hα hγ x he
  rw [hfix, he] at hh
  have hcoeff := coefficients_equal K hα hγ (by rw [← on_H K hγ hα, ← hh, on_H])
  refine ⟨α, hα, ?_⟩
  have hc : x.scalar = combination K hα hα := by rw [he, combination, hcoeff]; rfl
  rw [hc, combination_piece, mul_unit]
  change (ev _ _).toRational = (ev (α ∘ exponentCoord K)
    (hα.comp (exponent_preserving K).measurable)).toRational
  congr 2
  funext z
  simp [piece, exponentCoord]

end
end NakanoLattices.MetricImaginaries.BinaryProduct
