import NakanoLattices.ParameterBands.PositiveGeneratorExponent
import NakanoLattices.ParameterBands.SupportExponentTransport

/-! Weighted exponent laws along embeddings of the original support algebras. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u v

variable {C : Type u} [CompleteBooleanAlgebra C] {D : Type v} [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {q : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "hjoins" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins hjoins
local instance exponentLawIdeal {E : Type*} [CompleteBooleanAlgebra E] (e : E) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

set_option maxHeartbeats 1200000 in
/-- The support embedding carries each Borel event of the restricted
exponent to the corresponding event in the target support. -/
theorem supportEventHom_exponentCoordinateValue
    (J : LatticeLinearIsometry (BooleanNakanoSpace μ p) (BooleanNakanoSpace ν q))
    (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)
    (hJ : ∀ x, cutModular (J x) = cutModular x) {K : Set ℝ} (hK : IsCompact K)
    (hp : (eval p.scalar).value K hK.measurableSet = ⊤)
    (hq : (eval q.scalar).value K hK.measurableSet = ⊤) {U : Set K} (hU : MeasurableSet U) :
    supportEventHom J a ha
      ((positiveGeneratorExponentCoordinate a hK.measurableSet hp).value U hU) =
      (positiveGeneratorExponentCoordinate (J a) hK.measurableSet hq).value U hU := by
  have hB := (MeasurableEmbedding.subtype_coe hK.measurableSet).measurableSet_image.mpr hU
  change supportEventHom J a ha
      ((eval (conditionalScaleSupportExponent a)).value (Subtype.val '' U) hB) =
    (eval (conditionalScaleSupportExponent (J a))).value (Subtype.val '' U) hB
  rw [← supportScalarMap_exponent J a ha hJ hK hp hq]
  exact (intrinsicScalarMap_booleanValue joins joins hjoins hjoins (supportEventHom J a ha)
    (supportEventHom_leftOrdContinuous J a ha hJ) (conditionalScaleSupportExponent a) hB).symm

set_option maxHeartbeats 1200000 in
/-- The law of the restricted exponent with the support weight is preserved
because the support map transports each Borel exponent event and its mass. -/
theorem supportEventHom_exponentDistribution
    (J : LatticeLinearIsometry (BooleanNakanoSpace μ p) (BooleanNakanoSpace ν q))
    (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)
    (hJ : ∀ x, cutModular (J x) = cutModular x) {K : Set ℝ} (hK : IsCompact K)
    (hp : (eval p.scalar).value K hK.measurableSet = ⊤)
    (hq : (eval q.scalar).value K hK.measurableSet = ⊤) :
    booleanExponentDistribution joins hjoins ν (J a).scalar q.scalar K =
      booleanExponentDistribution joins hjoins μ a.scalar p.scalar K := by
  rw [← positiveGeneratorExponentCoordinate_distribution (J a) hK.measurableSet hq,
    ← positiveGeneratorExponentCoordinate_distribution a hK.measurableSet hp]
  ext U hU
  rw [coordinateDistribution_apply _ _ _ hU, coordinateDistribution_apply _ _ _ hU]
  rw [← supportEventHom_exponentCoordinateValue J a ha hJ hK hp hq hU]
  exact supportEventHom_mass J a ha hJ _

end
end NakanoLattices.BooleanNakanoSpace
