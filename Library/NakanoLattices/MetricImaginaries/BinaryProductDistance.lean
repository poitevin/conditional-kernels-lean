import NakanoLattices.MetricImaginaries.BinaryProductNames
import NakanoLattices.MetricImaginaries.BinaryProductDifferences
import NakanoLattices.Stability.QuantifierFreeEstimate

/-! The normalized separation of the two unordered pairs with sum a. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open BooleanNakanoSpace GurarijBanachLattice

variable (K : CompactNakanoRange)

attribute [local instance] productComplete productBoolean productLattice

local notation "massData" => coordinateModelMeasureData (μ K)

attribute [local instance] relative productCompleteLattice productInf productMin productSup productMax

open ContinuousLogic Nakano.ContinuousLogic

variable {D : Type} [CompleteBooleanAlgebra D]
    {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
    {d : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}
    {L : LanguageParameters} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hp : (2 : ℝ≥0∞) ^ d.upper ≤ L.k₀)
    (e : ElementaryEmbedding (originalBallStructure (m := coordinateModelMeasureData (μ K))
      (p := exponent K) L hK).toPrestructure (originalBallStructure (m := ν) (p := d) L hp).toPrestructure)

local notation "M" => originalBallStructure (m := massData) (p := exponent K) L hK
local notation "N" => originalBallStructure (m := ν) (p := d) L hp
open ContinuousLogic.UnorderedPairImaginary MetricImaginaries.Unordered

local notation "r₁" => (1 : BallRadius)
local notation "Aut" => Isomorphism (N).toPrestructure (N).toPrestructure

local notation "ord" => ordered K hK hp e

local notation "qsort" => Sum.inr (index N r₁)
local notation "code₀" => Unordered.image N r₁ ord
local notation "bound" => ((2 : ℝ) ^ (-1 / K.lower))

def matching (i : Bool) : (N).Assignment (pairContext r₁) :=
  ![e r₁ (ball K true i), e r₁ (ball K true (!i))]

theorem reverse_matching :
    swap (N).toPrestructure r₁ (matching K hK hp e true) = matching K hK hp e false := by
  funext j
  fin_cases j <;> rfl

theorem normalized_cost (x y : ClosedBall (Space K) 1) :
    (normalizedDistance (N).toPrestructure r₁ (e r₁ x) (e r₁ y) : ℝ) = ‖x.1 - y.1‖ / 2 := by
  have he : (normalizedDistance (M).toPrestructure r₁ x y : ℝ) = ‖x.1 - y.1‖ / 2 := by
    rw [originalBallStructure_normalizedDistance]
    norm_num
  rw [← he]
  simp only [normalizedDistance_coe, (e.toEmbedding.isometry r₁).nndist_eq]

theorem matching_cost (i : Bool) :
    orderedDistance (N).toPrestructure r₁ ord (matching K hK hp e i) =
      ‖u K - part K true i‖ / 2 := by
  change max (normalizedDistance (N).toPrestructure r₁ (e r₁ (ball K false true))
    (e r₁ (ball K true i)) : ℝ) (normalizedDistance (N).toPrestructure r₁
      (e r₁ (ball K false false)) (e r₁ (ball K true (!i))) : ℝ) = _
  rw [normalized_cost, normalized_cost]
  change max (‖u K - part K true i‖ / 2) (‖v K - part K true (!i)‖ / 2) = _
  rw [other_difference, norm_neg, max_self]

theorem transpose_image (g : Aut)
    (hg : ∀ t x, g t (e t x) = e t (ballMap K hK true t x)) :
    lift N g qsort code₀ = Unordered.image N r₁ (matching K hK hp e true) := by
  rw [map_image]
  apply congrArg (Unordered.image N r₁)
  have he (i : Bool) : g r₁ (e r₁ (ball K false i)) = e r₁ (ball K true i) := by
    rw [hg]
    exact congrArg (e r₁) (Subtype.ext (swap_part K i))
  refine (show (Unordered.restrict N (lift N g)).toEmbedding.mapAssignment ord =
    g.toEmbedding.mapAssignment ord from funext fun j => lift_real N g r₁ (ord j)).trans ?_
  funext j
  fin_cases j
  · exact he true
  · exact he false

theorem separation (g : Aut)
    (hg : ∀ t x, g t (e t x) = e t (ballMap K hK true t x)) :
    0 < 1 / 2 * bound ∧ 1 / 2 * bound ≤ dist code₀ (lift N g qsort code₀) := by
  rw [transpose_image K hK hp e g hg, image_distance, pairDistance, reverse_matching,
    matching_cost, matching_cost, one_div, inv_mul_eq_div]
  exact ⟨div_pos (bound_pos K) (by norm_num), le_min
    (div_le_div_of_nonneg_right (norm_bounds K true).1 (by norm_num))
    (div_le_div_of_nonneg_right (norm_bounds K false).1 (by norm_num))⟩

end
end NakanoLattices.MetricImaginaries.BinaryProduct
