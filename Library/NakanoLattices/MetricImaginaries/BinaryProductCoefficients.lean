import NakanoLattices.MetricImaginaries.BinaryProductAlgebra

/-! The Borel coefficient formulas in Proposition 11.9. We form the
expressions as scalars. Requiring equality with a vector imposes just
the finite modular condition in the statement. -/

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

local notation "Scalar" => IntrinsicRationalScalar (Events K) ⊥ ⊤
local notation "mulS" => booleanScalarMul joins hj
local notation "addS" => booleanScalarAdd joins hj
local notation "coef" => coordinateScalar (exponentEvents K) hj

def combination {α γ : K.values → ℝ} (hα : Measurable α) (hγ : Measurable γ) : Scalar :=
  addS (mulS (coef α hα).toRational (u K).scalar) (mulS (coef γ hγ).toRational (v K).scalar)

def orderedVectors : Set (Space K) :=
  {x | ∃ α γ : K.values → ℝ, ∃ hα : Measurable α, ∃ hγ : Measurable γ,
    x.scalar = combination K hα hγ}

def anchorVectors : Set (Space K) :=
  {x | ∃ α : K.values → ℝ, ∃ hα : Measurable α,
    x.scalar = mulS (coef α hα).toRational (a K).scalar}

/-- Evaluate the two coefficient functions on the two sections of the
first-coordinate marginal. -/
theorem sections {h : K.values × Bool → ℝ} (hh : Measurable h) :
    (firstCoordinateScalar (μ K) h hh).toRational =
    combination K (hh.comp (measurable_id.prodMk (measurable_const (a := true))))
      (hh.comp (measurable_id.prodMk (measurable_const (a := false)))) := by
  let F (i : Bool) (x : Sample K) := h (exponentCoord K x, i)
  let G (i : Bool) := (bitSet K false i).indicator (fun _ => (1 : ℝ))
  have hF (i : Bool) : Measurable (F i) :=
    hh.comp ((exponent_preserving K).measurable.prodMk measurable_const)
  have hG (i : Bool) : Measurable (G i) := measurable_const.indicator (measurable_bitSet K false i)
  have hg (i : Bool) : (part K false i).scalar =
      (coordinateScalar (β) hj (G i) (hG i)).toRational :=
    booleanScalarIndicator_coordinate (β) _ _
  rw [combination, u, v, hg, hg]
  change (coordinateScalar (β) hj (h ∘ Prod.fst) (hh.comp measurable_fst)).toRational =
    addS (mulS (coordinateScalar (β) hj (F true) (hF true)).toRational _)
      (mulS (coordinateScalar (β) hj (F false) (hF false)).toRational _)
  rw [booleanScalarMul_coordinate, booleanScalarMul_coordinate, booleanScalarAdd_coordinate]
  congr 2
  funext x
  rcases x with ⟨⟨y, i⟩, z⟩
  cases i <;> simp [G, F, bitSet, digit, exponentCoord]

theorem ordered_cuts (x : Space K) :
    (∀ r, (supportRatio (a K) x).cut r ∈ R) ↔ x ∈ orderedVectors K := by
  simp only [ordered_algebra, ratio_cut]
  constructor
  · intro hx
    obtain ⟨h, hh, he⟩ := exists_firstCoordinateScalar_toRational_eq (μ K) x.scalar hx
    exact ⟨fun q => h (q, true), fun q => h (q, false), _, _, he.symm.trans (sections K hh)⟩
  · rintro ⟨α, γ, hα, hγ, he⟩ r
    let h (z : K.values × Bool) := if z.2 then α z.1 else γ z.1
    have hh : Measurable h := Measurable.ite
      (measurable_snd (measurableSet_singleton true)) (hα.comp measurable_fst) (hγ.comp measurable_fst)
    have hval : x.scalar = (firstCoordinateScalar (μ K) h hh).toRational :=
      he.trans (sections K hh).symm
    rw [hval]
    exact firstCoordinateScalar_cut_mem (μ K) h hh r

theorem mul_unit {α : K.values → ℝ} (hα : Measurable α) :
    mulS (coef α hα).toRational (a K).scalar = (coef α hα).toRational := by
  let F := α ∘ exponentCoord K
  have hF := hα.comp (exponent_preserving K).measurable
  rw [unit_scalar]
  change mulS (coordinateScalar (β) hj F hF).toRational
    (coordinateScalar (β) hj (fun _ => (1 : ℝ)) measurable_const).toRational =
    (coordinateScalar (β) hj F hF).toRational
  rw [booleanScalarMul_coordinate]
  simp only [mul_one]

theorem anchor_cuts (x : Space K) :
    (∀ r, (supportRatio (a K) x).cut r ∈ R₀) ↔ x ∈ anchorVectors K := by
  simp only [singleton_algebra, ratio_cut]
  constructor
  · intro hx
    obtain ⟨α, hα, he⟩ := exists_coordinateScalar_of_liftable_rationalCuts
      (exponentEvents K) hj x.scalar hx
    exact ⟨α, hα, he.symm.trans (mul_unit K hα).symm⟩
  · rintro ⟨α, hα, he⟩ r
    rw [he, mul_unit]
    exact ⟨α ⁻¹' Ioi (r : ℝ), hα measurableSet_Ioi, rfl⟩

end
end NakanoLattices.MetricImaginaries.BinaryProduct
