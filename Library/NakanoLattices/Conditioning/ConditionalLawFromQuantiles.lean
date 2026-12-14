import NakanoLattices.Conditioning.ConditionalLowerQuantiles
import NakanoFoundations.RationalProjections

/-! Rational linear-form quantiles determine the conditional law. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB
local notation "realS" => booleanScalarReal joinSeq joinLUB

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)) (hμ : μ.mass ⊤ ≠ ∞)
  (H : BooleanSubalgebra C) (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

local notation "Q" => booleanConditionalLowerQuantile μ hμ H hH
local notation "D" => booleanConditionalCDF μ hμ H hH

/-- Lower quantiles at rational levels determine the conditional CDF at
each rational threshold. The two conditioning algebras may differ. -/
theorem booleanConditionalCDF_eq_of_rationalQuantiles
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) K)
    (Z Z' : Scalar)
    (h : ∀ (t : ℚ) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1),
      Q Z (t : ℝ) ht₀ ht₁ = booleanConditionalLowerQuantile μ hμ K hK Z' (t : ℝ) ht₀ ht₁)
    (r : ℚ) : D Z (r : ℝ) = booleanConditionalCDF μ hμ K hK Z' (r : ℝ) := by
  apply IntrinsicRationalScalar.ext
  intro s
  have ha := booleanConditionalCDF_bounds μ hμ H hH Z (r : ℝ)
  have hb := booleanConditionalCDF_bounds μ hμ K hK Z' (r : ℝ)
  by_cases hs₀ : (s : ℝ) < 0
  · exact (top_unique (by simpa only [booleanScalarConst_cut, if_pos hs₀] using ha.1 s)).trans
      (top_unique (by simpa only [booleanScalarConst_cut, if_pos hs₀] using hb.1 s)).symm
  by_cases hs₁ : (s : ℝ) < 1
  · rw [← booleanScalarReal_rat joinSeq joinLUB (D Z (r : ℝ)) s,
      ← booleanScalarReal_rat joinSeq joinLUB (booleanConditionalCDF μ hμ K hK Z' (r : ℝ)) s,
      booleanConditionalCDF_realCut_eq_iSup_quantileCuts μ hμ H hH Z r (s : ℝ) (le_of_not_gt hs₀) hs₁,
      booleanConditionalCDF_realCut_eq_iSup_quantileCuts μ hμ K hK Z' r (s : ℝ) (le_of_not_gt hs₀) hs₁]
    exact congrArg iSup (funext fun t => congrArg (fun f : Scalar => (f.cut r)ᶜ) (h t.1 _ _))
  · exact (bot_unique (by simpa only [booleanScalarConst_cut, if_neg hs₁] using ha.2 s)).trans
      (bot_unique (by simpa only [booleanScalarConst_cut, if_neg hs₁] using hb.2 s)).symm

def booleanScalarRationalLinearForm {n : ℕ} (Z : Fin n → Scalar) (q : Fin n → ℚ) : Scalar :=
  intrinsicJointBorelApply joinSeq joinLUB Z (rationalLinearForm q) (measurable_rationalLinearForm q)

/-- The conditional CDF integrates to the corresponding ordinary CDF on
the value law of any original conditioning event. -/
theorem booleanConditionalCDF_rationalLinearForm_eventIntegral {n : ℕ}
    (Z : Fin n → Scalar) (q : Fin n → ℚ) (r : ℝ) (c : C) (hc : c ∈ H) :
    booleanSignedEventIntegral μ (D (booleanScalarRationalLinearForm Z q) r) c =
      (((coordinateEventDistribution (intrinsicJointBorel joinSeq joinLUB Z) μ c).map
        (rationalLinearForm q)) (Iic r)).toReal := by
  rw [booleanConditionalCDF_eventIntegral μ hμ H hH _ r c hc,
    Measure.map_apply (measurable_rationalLinearForm q) measurableSet_Iic,
    coordinateEventDistribution_apply _ μ c (measurable_rationalLinearForm q measurableSet_Iic)]
  simp only [booleanScalarRationalLinearForm, intrinsicJointBorelApply, booleanScalarEvaluation_coordinate]
  rfl

/-- The consequence of Lemmas 6.9 and 6.12. All rational linear-form
quantiles at rational levels determine the joint conditional Borel law. -/
theorem sameBooleanConditionalLaw_of_rationalLinearQuantiles {n : ℕ} (Z Z' : Fin n → Scalar)
    (h : ∀ (q : Fin n → ℚ) (t : ℚ) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1),
      Q (booleanScalarRationalLinearForm Z q) (t : ℝ) ht₀ ht₁ =
        Q (booleanScalarRationalLinearForm Z' q) (t : ℝ) ht₀ ht₁) :
    SameBooleanConditionalLaw Z μ hμ H hH Z' := by
  apply sameBooleanConditionalLaw_of_eventDistributions
  intro c hc
  let β := intrinsicJointBorel joinSeq joinLUB Z
  let β' := intrinsicJointBorel joinSeq joinLUB Z'
  letI := isFiniteMeasure_coordinateEventDistribution β μ hμ c
  letI := isFiniteMeasure_coordinateEventDistribution β' μ hμ c
  apply finiteMeasure_eq_of_rationalProjection_Iic
  intro q r
  have he := booleanConditionalCDF_eq_of_rationalQuantiles μ hμ H hH H hH
    (booleanScalarRationalLinearForm Z q) (booleanScalarRationalLinearForm Z' q) (h q) r
  have hi := congrArg (fun f : Scalar => booleanSignedEventIntegral μ f c) he
  change booleanSignedEventIntegral μ (D (booleanScalarRationalLinearForm Z q) (r : ℝ)) c =
    booleanSignedEventIntegral μ (D (booleanScalarRationalLinearForm Z' q) (r : ℝ)) c at hi
  rw [booleanConditionalCDF_rationalLinearForm_eventIntegral μ hμ H hH Z q (r : ℝ) c hc,
    booleanConditionalCDF_rationalLinearForm_eventIntegral μ hμ H hH Z' q (r : ℝ) c hc] at hi
  letI := Measure.isFiniteMeasure_map (μ := coordinateEventDistribution β μ c) (rationalLinearForm q)
  letI := Measure.isFiniteMeasure_map (μ := coordinateEventDistribution β' μ c) (rationalLinearForm q)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hi

end
end NakanoLattices
