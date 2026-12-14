import Axioms2.LocalizedNecessity
import ConditionalKernelsNondividing.PositiveGenerator
import ContinuousLogic.UniversalTheory
import NakanoLattices.MeasureAlgebras.DyadicMoments
import NakanoLattices.MeasureAlgebras.BooleanNakanoData
import NakanoLattices.Reconstruction.ModelOrderProduct

/-! The compact-containment sentences and their interpretation on strictly
localizable Nakano spaces. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The endpoints of the smallest closed interval containing the compact set. -/
def CompactNakanoRange.enclosingInterval (K : CompactNakanoRange) : WeightedDefect.ExponentInterval :=
  ⟨K.lower, K.upper, K.one_le K.isLeast_lower.1, K.isLeast_lower.2 K.isGreatest_upper.1⟩

theorem CompactNakanoRange.subset_enclosingInterval (K : CompactNakanoRange) :
    K.values ⊆ Icc K.lower K.upper :=
  fun _ h => ⟨K.isLeast_lower.2 h, K.isGreatest_upper.2 h⟩

/-- The error for the natural-number index corresponding to the chapter's `l = n + 1`. -/
def containmentTolerance (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private theorem containmentTolerance_pos (n : ℕ) : 0 < containmentTolerance n := by
  unfold containmentTolerance
  positivity

private theorem eq_zero_of_le_twice_containmentTolerance {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ n, d ≤ 2 * containmentTolerance n) : d = 0 := by
  have ht : Tendsto (fun n : ℕ => 2 * containmentTolerance n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [containmentTolerance, pow_succ, zero_mul, mul_zero] using
      (h.mul_const (1 / 2)).const_mul (2 : ℝ)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle) hd

private def compactDistance (K : CompactNakanoRange) : C(Icc K.lower K.upper, ℝ) :=
  ⟨fun q => Metric.infDist (q : ℝ) K.values, (Metric.continuous_infDist_pt _).comp continuous_subtype_val⟩

/-- A choice of the chapter's uniform polynomial approximations on the enclosing
interval. Index zero is the test with tolerance (2^{-1}). -/
structure CompactContainmentPolynomials (K : CompactNakanoRange) where
  polynomial : ℕ → Polynomial ℝ
  error_le : ∀ (n : ℕ) (q : Icc K.lower K.upper),
    |Metric.infDist (q : ℝ) K.values - (polynomial n).eval ((2 : ℝ) ^ (q : ℝ))| ≤
      containmentTolerance n

def CompactContainmentPolynomials.choose (K : CompactNakanoRange) :
    CompactContainmentPolynomials K := by
  letI : CompactSpace (Icc K.lower K.upper) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H := compactDistance K
  have h (n : ℕ) := exists_dyadicPolynomial_approx H (containmentTolerance_pos n)
  exact ⟨fun n => (h n).choose, fun n q => ((h n).choose_spec q).le⟩

private def dyadicRadius (j : ℕ) : BallRadius := ⟨2 ^ j, by positivity⟩

private theorem dyadicScaleBound (j : ℕ) :
    ((2 : ℚ) ^ j).nnabs * ((1 : BallRadius) : ℚ≥0) ≤ ((dyadicRadius j : ℕ) : ℚ≥0) := by
  change (((2 : ℚ) ^ j).nnabs * 1) ≤ ((2 ^ j : ℕ) : ℚ≥0)
  rw [mul_one, ← NNRat.coe_le_coe, Rat.coe_nnabs, abs_of_nonneg (by positivity)]
  norm_cast

/-- The term for a dyadic multiple of the variable in the unit ball. -/
def dyadicScaledTerm (L : LanguageParameters) (j : ℕ) :
    Term (nakanoSignature L) (pinningContext L) (dyadicRadius j) :=
  NakanoTerm.smul ((2 : ℚ) ^ j) 1 (dyadicRadius j) (dyadicScaleBound j) (pinningWholeTerm L)

/-- The signed polynomial sum uses the raw modular values recovered at their
own dyadic target balls. Clipping preserves the zero set of the excess. -/
private def containmentConnective (L : LanguageParameters) (P : Polynomial ℝ) (ε : ℝ) :
    Connective (P.natDegree + 1) :=
  Connective.ofContinuous
    (fun v => clampTruthValue (|∑ j : Fin (P.natDegree + 1),
      P.coeff j * (modularBound L (dyadicRadius j) * (v j : ℝ))| - ε))
    (continuous_clampTruthValue.comp
      ((continuous_finset_sum _ fun j _ => continuous_const.mul
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j)))).abs.sub continuous_const))

/-- The universal closed condition on (B_1) for one polynomial and tolerance. -/
def compactContainmentCondition (L : LanguageParameters) (P : Polynomial ℝ) (ε : ℝ) :
    ClosedCondition (nakanoSignature L) :=
  ClosedCondition.exact (Formula.iSupAll (pinningContext L) (.connective
    (containmentConnective L P ε) (fun j => modularFormula (dyadicScaledTerm L j))))

theorem compactContainmentCondition_satisfiedBy_iff (L : LanguageParameters) (P : Polynomial ℝ)
    (ε : ℝ) (M : Prestructure (nakanoSignature L)) :
    (compactContainmentCondition L P ε).SatisfiedBy M ↔
      ∀ a : M.Assignment (pinningContext L),
        |∑ j : Fin (P.natDegree + 1), P.coeff j * rawModularValue L M (dyadicRadius j)
          ((dyadicScaledTerm L j).realize M a)| ≤ ε := by
  rw [compactContainmentCondition, ClosedCondition.exact_satisfiedBy_iff,
    Formula.iSupAll_sentenceValue_eq_trueValue_iff]
  apply forall_congr'
  intro a
  change clampTruthValue (|∑ j : Fin (P.natDegree + 1),
    P.coeff j * rawModularValue L M (dyadicRadius j) ((dyadicScaledTerm L j).realize M a)| - ε)
      = trueValue ↔ _
  rw [clampTruthValue_eq_trueValue_iff, sub_nonpos]

/-- The countable compact-containment family for any fixed valid approximations. -/
def compactContainmentTheory (L : LanguageParameters) {K : CompactNakanoRange}
    (P : CompactContainmentPolynomials K) : Theory (nakanoSignature L) :=
  Set.range fun n => compactContainmentCondition L (P.polynomial n) (containmentTolerance n)

theorem compactContainmentTheory_countable (L : LanguageParameters) {K : CompactNakanoRange}
    (P : CompactContainmentPolynomials K) : (compactContainmentTheory L P).Countable :=
  Set.countable_range _

section Standard

variable {Ω : Type*} [MeasurableSpace Ω] (p : Exponent Ω) (μ : Measure Ω)
  (L : LanguageParameters) (hL : L.Compatible p)
  {K : CompactNakanoRange} (hp : K.enclosingInterval.Contains p)

local notation "M" => ContinuousLogic.Structure.toPrestructure (standardNakanoStructure L p μ hL)

private def compactModularSum (P : Polynomial ℝ) (x : p.Space μ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * p.realModular μ (((2 : ℝ) ^ j) • x)

private theorem standard_satisfies_compactCondition (P : Polynomial ℝ) (ε : ℝ) :
    (compactContainmentCondition L P ε).SatisfiedBy M ↔
      ∀ x : p.Space μ, ‖x‖ ≤ 1 → |compactModularSum p μ P x| ≤ ε := by
  rw [compactContainmentCondition_satisfiedBy_iff]
  have hval (a : (M).Assignment (pinningContext L)) (j : ℕ) :
      rawModularValue L M (dyadicRadius j) ((dyadicScaledTerm L j).realize M a) =
        p.realModular μ (((2 : ℝ) ^ j) • (a 0).1) := by
    rw [standard_rawModularValue]
    simp [dyadicScaledTerm, NakanoTerm.smul, pinningWholeTerm, standardNakanoStructure,
      standardFunctionInterpretation, ballSmul]
  simp_rw [hval]
  have hs (x : p.Space μ) :
      (∑ j : Fin (P.natDegree + 1), P.coeff j * p.realModular μ (((2 : ℝ) ^ (j : ℕ)) • x)) =
        compactModularSum p μ P x :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => P.coeff j * p.realModular μ (((2 : ℝ) ^ j) • x)) _
  simp_rw [hs]
  constructor
  · intro h x hx
    let xBall : ClosedBall (p.Space μ) 1 := ⟨x, by simpa using hx⟩
    exact h (fun _ => xBall)
  · intro h a
    have ha : ‖(a 0).1‖ ≤ (((1 : BallRadius) : ℕ) : ℝ) := (a 0).2
    exact h (a 0).1 (by simpa using ha)

include hp in
private theorem compactModularSum_error (P : CompactContainmentPolynomials K)
    (x : p.Space μ) (n : ℕ) :
    |(∫ w, Metric.infDist (p w) K.values ∂(p.modularMeasure μ x : Measure Ω)) -
      compactModularSum p μ (P.polynomial n) x| ≤ containmentTolerance n * p.realModular μ x := by
  let σ : Measure (Icc K.lower K.upper) := anchorExponentDistribution K.enclosingInterval p hp x
  letI : IsFiniteMeasure σ := anchorExponentDistributionFinite K.enclosingInterval p hp x
  letI : CompactSpace (Icc K.lower K.upper) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H := compactDistance K
  have integral_map_interval (F : Icc K.lower K.upper → ℝ) (hF : Measurable F) :
      (∫ q, F q ∂σ) = ∫ w, F (exponentCoordinate K.enclosingInterval p hp w)
        ∂(p.modularMeasure μ x : Measure Ω) :=
    integral_map (measurable_exponentCoordinate _ p hp).aemeasurable hF.aestronglyMeasurable
  have hmom (j : ℕ) :
      (∫ q : Icc K.lower K.upper, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂σ) =
        p.realModular μ (((2 : ℝ) ^ j) • x) := by
    rw [integral_map_interval (fun q => (2 : ℝ) ^ ((j : ℝ) * (q : ℝ))) (by fun_prop)]
    let c : ℝ := 2 ^ j
    have hc : 0 < c := by dsimp [c]; positivity
    have he := p.integral_exp_mul_modularMeasure μ x (Real.log c)
    rw [Real.exp_log hc] at he
    change _ = p.realModular μ (c • x)
    convert he using 1
    apply integral_congr_ae
    filter_upwards with w
    rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos hc]
    rfl
  have hmass : (σ univ).toReal = p.realModular μ x :=
    congrArg ENNReal.toReal (anchorExponentDistribution_univ K.enclosingInterval p hp x)
  simpa only [integral_map_interval H H.continuous.measurable, hmom, hmass, compactModularSum] using
    integral_dyadicPolynomial_error_le σ H (P.polynomial n) (P.error_le n)

include hp in
private theorem ae_mem_of_distance_zero (x : p.Space μ)
    (h : (∫ w, Metric.infDist (p w) K.values ∂(p.modularMeasure μ x : Measure Ω)) = 0) :
    ∀ᵐ w ∂(p.modularMeasure μ x : Measure Ω), p w ∈ K.values := by
  let H := compactDistance K
  letI : CompactSpace (Icc K.lower K.upper) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hi : Integrable (fun w => Metric.infDist (p w) K.values) (p.modularMeasure μ x : Measure Ω) :=
    (integrable_const ‖H‖).mono'
      (((Metric.continuous_infDist_pt K.values).measurable.comp p.measurable_toFun).aestronglyMeasurable)
      (Eventually.of_forall fun w => H.norm_coe_le_norm (exponentCoordinate K.enclosingInterval p hp w))
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => Metric.infDist_nonneg) hi).mp h
  exact ha.mono fun w hw => (K.compact.isClosed.mem_iff_infDist_zero K.nonempty).mpr hw

include hp in
/-- The polynomial sentences are equivalent to full measure of the compact set
on the original strictly localizable base. -/
theorem standard_models_compactContainment_iff (D : StrictLocalization μ)
    (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) M ↔ ∀ᵐ w ∂μ, p w ∈ K.values := by
  have htest :
      Theory.Models (compactContainmentTheory L P) M ↔
        ∀ n (x : p.Space μ), ‖x‖ ≤ 1 → |compactModularSum p μ (P.polynomial n) x| ≤ containmentTolerance n := by
    constructor
    · intro h n
      exact (standard_satisfies_compactCondition p μ L hL _ _).mp (h _ ⟨n, rfl⟩)
    · rintro h _ ⟨n, rfl⟩
      exact (standard_satisfies_compactCondition p μ L hL _ _).mpr (h n)
  have hbound (x : p.Space μ) (hx : ‖x‖ ≤ 1) : p.realModular μ x ≤ 1 :=
    (p.norm_le_one_iff_realModular_le_one μ x).mp hx
  rw [htest]
  constructor
  · intro h
    have hzero (x : p.Space μ) (hx : ‖x‖ ≤ 1) :
        (∫ w, Metric.infDist (p w) K.values ∂(p.modularMeasure μ x : Measure Ω)) = 0 := by
      let d := ∫ w, Metric.infDist (p w) K.values ∂(p.modularMeasure μ x : Measure Ω)
      have hnonneg : 0 ≤ d := integral_nonneg fun _ => Metric.infDist_nonneg
      have hle (n : ℕ) : d ≤ 2 * containmentTolerance n := by
        have he := (abs_le.mp (compactModularSum_error p μ hp P x n)).2
        have hs := (le_abs_self _).trans (h n x hx)
        linarith [mul_le_mul_of_nonneg_left (hbound x hx) (containmentTolerance_pos n).le]
      exact eq_zero_of_le_twice_containmentTolerance hnonneg hle
    by_contra hbad
    let s := p ⁻¹' K.valuesᶜ
    have hs : MeasurableSet s := K.compact.isClosed.measurableSet.compl.preimage p.measurable_toFun
    have hpos : 0 < μ s := by
      by_contra! hle
      exact hbad (ae_iff.mpr (nonpos_iff_eq_zero.mp hle))
    obtain ⟨b, hbs, hb, hbpos, hbfin⟩ := D.exists_finite_positive_subset hs hpos
    obtain ⟨x, hx, _, hsupport⟩ := exists_normOne_supported p μ hb hbpos hbfin
    have hmem := ae_mem_of_distance_zero p μ hp x (hzero x hx.le)
    rw [p.modularMeasure_toMeasure, ae_withDensity_iff
      (variablePower_measurable p.measurable_toFun x.1.measurable p.one_le)] at hmem
    have hz : (x.1 : Ω → ℝ) =ᵐ[μ] 0 := by
      filter_upwards [hmem, hsupport] with w hw hsup
      by_contra hwne
      apply hbs (hsup hwne)
      apply hw
      exact (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hwne)) (p.nonneg w)).ne'
    have hx0 : x = 0 := by
      apply Subtype.ext
      exact AEEqFun.ext (hz.trans (AEEqFun.coeFn_zero).symm)
    simp [hx0] at hx
  · intro h n x hx
    have hdist : (∫ w, Metric.infDist (p w) K.values ∂(p.modularMeasure μ x : Measure Ω)) = 0 := by
      have hz : (fun w => Metric.infDist (p w) K.values) =ᵐ[(p.modularMeasure μ x : Measure Ω)]
          fun _ => 0 :=
        (withDensity_absolutelyContinuous μ (variablePower p x)).ae_le
          (h.mono fun _ hw => Metric.infDist_zero_of_mem hw)
      exact (integral_congr_ae hz).trans (integral_zero Ω ℝ)
    have he := compactModularSum_error p μ hp P x n
    rw [hdist, zero_sub, abs_neg] at he
    exact he.trans (mul_le_of_le_one_right (containmentTolerance_pos n).le (hbound x hx))

end Standard

section OriginalProduct

universe v

variable {L : LanguageParameters} {K : CompactNakanoRange}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  (hM : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)
  [∀ n, CompleteSpace (M.Carrier n)]

local notation "E" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "embed" => ClosedBallModel.ballToCompletedSeparatedDirectedPoint (modelReduct hM)
local notation "J" => Icc K.lower K.upper

private def modelCompactModularSum (P : Polynomial ℝ) (x : E) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * modelModular hM (((2 : ℝ) ^ j) • x)

private theorem model_models_compactContainment_iff_tests (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) M.toPrestructure ↔
      ∀ n (x : E), ‖x‖ ≤ 1 → |modelCompactModularSum hM (P.polynomial n) x| ≤ containmentTolerance n := by
  letI : CompleteSpace ((modelReduct hM).model.Carrier (1 : BallRadius)) :=
    (inferInstance : CompleteSpace (M.Carrier (1 : BallRadius)))
  have hval (a : M.toPrestructure.Assignment (pinningContext L)) (j : ℕ) :
      rawModularValue L M.toPrestructure (dyadicRadius j)
        ((dyadicScaledTerm L j).realize M.toPrestructure a) =
        modelModular hM (((2 : ℝ) ^ j) • embed 1 (a 0)) := by
    change rawModularValue L M.toPrestructure (dyadicRadius j)
      ((modelReduct hM).ballSmul ((2 : ℚ) ^ j) 1 (dyadicRadius j) (dyadicScaleBound j) (a 0)) = _
    rw [← modelModular_ball hM, ClosedBallModel.ballToCompleted_ballSmul]
    norm_cast
  have htest (n : ℕ) :
      (compactContainmentCondition L (P.polynomial n) (containmentTolerance n)).SatisfiedBy
        M.toPrestructure ↔
      ∀ a : M.toPrestructure.Assignment (pinningContext L),
        |modelCompactModularSum hM (P.polynomial n) (embed 1 (a 0))| ≤ containmentTolerance n := by
    rw [compactContainmentCondition_satisfiedBy_iff]
    have hs (x : E) :
        (∑ j : Fin ((P.polynomial n).natDegree + 1),
          (P.polynomial n).coeff j * modelModular hM (((2 : ℝ) ^ (j : ℕ)) • x)) =
          modelCompactModularSum hM (P.polynomial n) x :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        (P.polynomial n).coeff j * modelModular hM (((2 : ℝ) ^ j) • x)) _
    simp_rw [hval, hs]
  constructor
  · intro h n x hx
    have hmem : x ∈ Metric.closedBall (0 : E) (((1 : BallRadius) : ℕ) : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [← (modelReduct hM).range_ballToCompletedSeparatedDirectedPoint_eq_closedBall] at hmem
    obtain ⟨a, rfl⟩ := hmem
    exact (htest n).mp (h _ ⟨n, rfl⟩) (fun _ => a)
  · rintro h _ ⟨n, rfl⟩
    apply (htest n).mpr
    intro a
    apply h n
    have hmem : embed 1 (a 0) ∈ range (embed 1) := mem_range_self (a 0)
    rw [(modelReduct hM).range_ballToCompletedSeparatedDirectedPoint_eq_closedBall] at hmem
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem

private theorem modelCompactModularSum_error (C : PrincipalBandCover E)
    (P : CompactContainmentPolynomials K) (x : E) (n : ℕ) :
    |(∫ q, compactDistance K q ∂modelOrderProductExponentLaw hM C x) -
      modelCompactModularSum hM (P.polynomial n) x| ≤ containmentTolerance n * modelModular hM x := by
  let σ : Measure J := modelOrderProductExponentLaw hM C x
  letI : IsFiniteMeasure σ := ⟨by
    change modelOrderProductExponentLaw hM C x univ < ∞
    rw [modelOrderProductExponentLaw_mass]
    exact ENNReal.ofReal_lt_top⟩
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmom (j : ℕ) : (∫ q : J, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂σ) =
      modelModular hM (((2 : ℝ) ^ j) • x) := by
    rw [modelOrderProduct_scaling hM C x (by positivity : 0 < (2 : ℝ) ^ j)]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) j q
  have hmass : (σ univ).toReal = modelModular hM x := by
    change (modelOrderProductExponentLaw hM C x univ).toReal = _
    rw [modelOrderProductExponentLaw_mass, ENNReal.toReal_ofReal (modelModular_nonneg hM x)]
  simpa only [hmom, hmass, modelCompactModularSum] using
    integral_dyadicPolynomial_error_le σ (compactDistance K) (P.polynomial n) (P.error_le n)

/-- The compact-containment sentences say that every law of a unit-ball vector
gives mass zero to the complement of `K`. -/
theorem modelOrderProduct_models_compactContainment_iff_law (C : PrincipalBandCover E)
    (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) M.toPrestructure ↔
      ∀ x : E, ‖x‖ ≤ 1 → modelOrderProductExponentLaw hM C x (Subtype.val ⁻¹' K.valuesᶜ) = 0 := by
  rw [model_models_compactContainment_iff_tests hM]
  have hbound (x : E) (hx : ‖x‖ ≤ 1) : modelModular hM x ≤ 1 :=
    (model_norm_le_one_iff_modular_le_one hM x).mp hx
  have hdist (x : E) :
      (∫ q, compactDistance K q ∂modelOrderProductExponentLaw hM C x) = 0 ↔
      modelOrderProductExponentLaw hM C x (Subtype.val ⁻¹' K.valuesᶜ) = 0 := by
    let σ : Measure J := modelOrderProductExponentLaw hM C x
    letI : IsFiniteMeasure σ := ⟨by
      change modelOrderProductExponentLaw hM C x univ < ∞
      rw [modelOrderProductExponentLaw_mass]
      exact ENNReal.ofReal_lt_top⟩
    letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
    have hi : Integrable (compactDistance K) σ := (integrable_const ‖compactDistance K‖).mono'
      (compactDistance K).continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun q => (compactDistance K).norm_coe_le_norm q)
    change (∫ q : J, Metric.infDist (q : ℝ) K.values ∂σ) = 0 ↔
      σ (Subtype.val ⁻¹' K.valuesᶜ) = 0
    have hmem : (∀ᵐ q : J ∂σ, (q : ℝ) ∈ K.values) ↔ σ (Subtype.val ⁻¹' K.valuesᶜ) = 0 := ae_iff
    rw [integral_eq_zero_iff_of_nonneg (fun _ => Metric.infDist_nonneg) hi, ← hmem]
    exact eventually_congr (Eventually.of_forall fun q =>
      (K.compact.isClosed.mem_iff_infDist_zero K.nonempty).symm)
  constructor
  · intro h x hx
    apply (hdist x).mp
    let d := ∫ q, compactDistance K q ∂modelOrderProductExponentLaw hM C x
    have hnonneg : 0 ≤ d := integral_nonneg fun _ => Metric.infDist_nonneg
    have hle (n : ℕ) : d ≤ 2 * containmentTolerance n := by
      have he := (abs_le.mp (modelCompactModularSum_error hM C P x n)).2
      have hs := (le_abs_self _).trans (h n x hx)
      linarith [mul_le_mul_of_nonneg_left (hbound x hx) (containmentTolerance_pos n).le]
    exact eq_zero_of_le_twice_containmentTolerance hnonneg hle
  · intro h n x hx
    have he := modelCompactModularSum_error hM C P x n
    rw [(hdist x).mpr (h x hx), zero_sub, abs_neg] at he
    exact he.trans (mul_le_of_le_one_right (containmentTolerance_pos n).le (hbound x hx))

attribute [local instance] modelOrderProductBandAlgebra

/-- Compact containment is exactly the Boolean-full value of `K` on the
original product of principal-band algebras. -/
theorem modelOrderProduct_models_compactContainment_iff (C : PrincipalBandCover E)
    (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) M.toPrestructure ↔
      modelOrderProductExponentValue hM C K.values K.compact.isClosed.measurableSet = ⊤ := by
  rw [modelOrderProduct_models_compactContainment_iff_law hM C P]
  let hK := K.compact.isClosed.measurableSet
  constructor
  · intro h
    by_contra hbad
    have hcompl : modelOrderProductExponentValue hM C K.valuesᶜ hK.compl ≠ ⊥ := by
      intro hz
      exact hbad (compl_eq_bot.mp ((modelOrderProductExponentValue_compl hM C hK).symm.trans hz))
    obtain ⟨x, hx, hpos⟩ := modelOrderProduct_exists_normOne_law_pos hM C hK.compl hcompl
    exact hpos.ne' (h x hx.le)
  · intro h x _
    apply modelOrderProductExponentLaw_preimage_eq_zero hM C x hK.compl
    rw [modelOrderProductExponentValue_compl hM C hK, h, compl_top]

end OriginalProduct

end
end NakanoLattices
