import NakanoLattices.Conditioning.ConditionalQuantileSupports
import NakanoLattices.Conditioning.ConditionalExpectationDensity
import NakanoLattices.Conditioning.ConditionalExpectationTransport

/-! Order, density change and transport for lower conditional quantiles. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" A => IntrinsicRationalScalar A ⊥ ⊤
local notation "Mass" A => BooleanSigmaMeasureData A (fun a : ℕ → A => ⨆ n, a n)
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso

variable (μ : Mass C) (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH
local notation "PrH" => booleanEventProbability μ hμ H hH

theorem booleanConditionalLowerQuantile_mono_input (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    Monotone (fun Z : Scalar C => Q Z t ht₀ ht₁) := by
  intro Z Z' hZ r
  simp only [booleanConditionalLowerQuantile_cut, booleanConditionalCDF_eq_closedCut, booleanStrictLowerCut]
  apply booleanScalarReal_cut_le joinSeq joinLUB
  exact (scalar_neg_le_neg_iff _ _).2
    (booleanEventProbability_mono μ hμ H hH (compl_le_compl (hZ r)))

theorem booleanConditionalLowerQuantile_mono_level (Z : Scalar C) {s t : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (ht₀ : 0 < t) (ht₁ : t < 1) (hst : s ≤ t) :
    Q Z s hs₀ hs₁ ≤ Q Z t ht₀ ht₁ := by
  intro r
  simp only [booleanConditionalLowerQuantile_cut, booleanStrictLowerCut_value]
  exact coordinateValue_mono joinSeq joinLUB _ measurableSet_Iio measurableSet_Iio
    (Iio_subset_Iio hst)

/-- A positive integrable conditioning density does not change the
conditional probability of an original event. -/
theorem booleanEventProbability_withDensity (g : Scalar C) (hpos : g.cut 0 = ⊤)
    (hfin : booleanPositiveIntegral joinSeq joinLUB μ g ≠ ∞) (hg : ∀ q, g.cut q ∈ H) (a : C) :
    booleanEventProbability (booleanWeightedMeasureDataFull μ g hpos)
      (booleanWeightedMeasureDataFull_finite μ g hpos hfin) H hH a = PrH a := by
  unfold booleanEventProbability
  apply booleanConditionalExpectation_withDensity μ hμ H hH g hpos hfin hg

theorem booleanConditionalLowerQuantile_withDensity (g : Scalar C) (hpos : g.cut 0 = ⊤)
    (hfin : booleanPositiveIntegral joinSeq joinLUB μ g ≠ ∞) (hg : ∀ q, g.cut q ∈ H)
    (Z : Scalar C) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    booleanConditionalLowerQuantile (booleanWeightedMeasureDataFull μ g hpos)
      (booleanWeightedMeasureDataFull_finite μ g hpos hfin) H hH Z t ht₀ ht₁ = Q Z t ht₀ ht₁ := by
  apply IntrinsicRationalScalar.ext
  intro r
  simp only [booleanConditionalLowerQuantile_cut, booleanConditionalCDF_eq_closedCut,
    booleanEventProbability_withDensity μ hμ H hH g hpos hfin hg]

section Transport

variable {B : Type*} [CompleteBooleanAlgebra B] (ν : Mass B) (hν : ν.mass ⊤ ≠ ∞)
  (j : C ≃o B) (hj : ∀ a, ν.mass (j a) = μ.mass a)

local notation "JH" => H.map (booleanHomOfOrderIso j)
local notation "jhH" => IsCountableSupClosed.map_orderIso j hH
local notation "PrJH" => booleanEventProbability ν hν JH jhH

include hj in
/-- Transport of conditional event probabilities under a mass-preserving
isomorphism of the original Boolean algebras. -/
theorem booleanEventProbability_transport (a : C) : PrJH (j a) = liftScalar j (PrH a) := by
  have h := booleanEventProbability_spec ν hν JH jhH (j a)
  have ha := booleanEventProbability_spec μ hμ H hH a
  refine booleanConditionalExpectation_unique ν hν h.1
    (booleanScalarBoundedBy_transport j ha.1) h.2 ⟨?_, ?_⟩
  · intro r
    exact ⟨(PrH a).cut r, ha.2.1 r, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    have hJc : j c ∈ JH := ⟨c, hc, rfl⟩
    change booleanSignedEventIntegral ν (liftScalar j (PrH a)) (j c) =
      booleanSignedEventIntegral ν (booleanScalarIndicator joinSeq joinLUB (j a)) (j c)
    rw [booleanSignedEventIntegral_transport μ ν j hj, ← h.2.2 (j c) hJc,
      booleanEventProbability_eventIntegral μ hμ H hH a c hc,
      booleanEventProbability_eventIntegral ν hν JH jhH (j a) (j c) hJc,
      ← map_inf j, hj]

include hj in
theorem booleanConditionalLowerQuantile_transport (Z : Scalar C)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    liftScalar j (Q Z t ht₀ ht₁) =
      booleanConditionalLowerQuantile ν hν JH jhH (liftScalar j Z) t ht₀ ht₁ := by
  apply IntrinsicRationalScalar.ext
  intro r
  have hcompl : (j (Z.cut r))ᶜ = j ((Z.cut r)ᶜ) :=
    (map_compl' (booleanHomOfOrderIso j) (Z.cut r)).symm
  rw [intrinsicScalarOrderIsoOfBooleanIso_cut, booleanConditionalLowerQuantile_cut,
    booleanConditionalLowerQuantile_cut, booleanConditionalCDF_eq_closedCut,
    booleanConditionalCDF_eq_closedCut, intrinsicScalarOrderIsoOfBooleanIso_cut, hcompl,
    booleanEventProbability_transport μ hμ H hH ν hν j hj]
  simp only [booleanStrictLowerCut_value]
  exact (intrinsicScalarMap_booleanValue joinSeq joinSeq joinLUB joinLUB
    (booleanHomOfOrderIso j) (booleanHomOfOrderIso_continuous j) (PrH (Z.cut r)ᶜ)
    (measurableSet_Iio (a := t))).symm

end Transport

end
end NakanoLattices
