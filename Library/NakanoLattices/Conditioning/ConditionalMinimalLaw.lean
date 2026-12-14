import NakanoLattices.Conditioning.ConditionalQuantileAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The least original conditioning algebra retaining the Borel law of a tuple. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]
local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "mulS" => booleanScalarMul joinSeq joinLUB

/-- The finite Borel law obtained by testing the conditional distribution on an original event.
The pullout rule represents the test using the conditional probability of that event as a density. -/
def testedBooleanConditionalLaw (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) {n : ℕ}
    (Z : Fin n → Scalar) (c : C) : Measure (Fin n → ℝ) :=
  let U := booleanEventProbability μ hμ K hK c
  let γ := intrinsicJointBorel joinSeq joinLUB (Fin.cons U Z)
  ((coordinateEventDistribution γ μ ⊤).withDensity
    (fun x => ENNReal.ofReal (x 0))).map (fun x i => x i.succ)

set_option maxHeartbeats 800000 in
theorem testedBooleanConditionalLaw_spec (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) {n : ℕ}
    (Z : Fin n → Scalar) (c : C) :
    IsFiniteMeasure (testedBooleanConditionalLaw μ hμ K hK Z c) ∧
    ∀ (L : (Fin n → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ M),
      (∫ x, L x ∂testedBooleanConditionalLaw μ hμ K hK Z c) =
        booleanSignedEventIntegral μ (booleanConditionalLaw Z μ hμ K hK L hL M hM) c := by
  let U := booleanEventProbability μ hμ K hK c
  let W : Fin (n + 1) → Scalar := Fin.cons U Z
  let γ := intrinsicJointBorel joinSeq joinLUB W
  let β := intrinsicJointBorel joinSeq joinLUB Z
  let P (x : Fin (n + 1) → ℝ) (i : Fin n) := x i.succ
  let w (x : Fin (n + 1) → ℝ) := x 0
  let ν := coordinateEventDistribution γ μ ⊤
  let weighted := ν.withDensity (fun x => ENNReal.ofReal (w x))
  have hP : Measurable P := measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ)
  have hw : Measurable w := measurable_pi_apply 0
  have hU : (coordinateScalar γ joinLUB w hw).toRational = U := by
    simpa only [W, Fin.cons_zero] using jointCoordinate_eq W 0
  have hb := booleanEventProbability_bounds μ hμ K hK c
  have hwlo : (fun _ => (0 : ℝ)) ≤ᵐ[ν] w := by
    apply coordinateEventDistribution_ae_le γ μ ⊤ measurable_const hw
    exact (booleanScalarConst_coordinate joinSeq joinLUB γ 0).ge.trans (hb.1.trans hU.symm.le)
  have hwhi : w ≤ᵐ[ν] (fun _ => (1 : ℝ)) := by
    apply coordinateEventDistribution_ae_le γ μ ⊤ hw measurable_const
    exact hU.le.trans (hb.2.trans (booleanScalarConst_coordinate joinSeq joinLUB γ 1).le)
  letI : IsFiniteMeasure ν := isFiniteMeasure_coordinateEventDistribution γ μ hμ ⊤
  have hd : (fun x => ENNReal.ofReal (w x)) ≤ᵐ[ν] (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) := by
    filter_upwards [hwhi] with x hx
    simpa using ENNReal.ofReal_le_ofReal hx
  have hle : weighted ≤ ν := (withDensity_mono hd).trans (withDensity_one (μ := ν)).le
  letI : IsFiniteMeasure weighted := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top _ _)⟩
  refine ⟨Measure.isFiniteMeasure_map (μ := weighted) P, ?_⟩
  intro L hL M hM
  let F := L ∘ P
  have hF : Measurable F := hL.comp hP
  have hγ : ∀ {A : Set (Fin n → ℝ)} (hA : MeasurableSet A),
      (γ.comap P hP).value A hA = β.value A hA := by
    intro A hA
    apply intrinsicJointBorel_unique joinSeq joinLUB Z _ _ hA
    intro i q
    have hx := intrinsicJointBorel_coordinateCut joinSeq joinLUB W i.succ q
    simpa only [W, Fin.cons_succ] using hx
  have hcomp : (coordinateScalar γ joinLUB F hF).toRational =
      (coordinateScalar β joinLUB L hL).toRational := by
    apply IntrinsicRationalScalar.ext
    intro q
    exact hγ (hL measurableSet_Ioi)
  have hB := coordinate_boundedBy_of_pointwise γ F hF M (fun x => hM (P x))
  have hu := booleanEventProbability_spec μ hμ K hK c
  have hv := booleanConditionalLaw_bounded Z μ hμ K hK L hL M hM
  let f := (coordinateScalar β joinLUB L hL).toRational
  let v := booleanConditionalLaw Z μ hμ K hK L hL M hM
  have hf : BooleanScalarBoundedBy M f := coordinate_boundedBy_of_pointwise β L hL M hM
  have hV : IsBooleanConditionalExpectation μ K f v :=
    (booleanConditionalExpectation_spec μ hμ K hK f M hf).2
  have ht : booleanSignedEventIntegral μ (mulS U f) ⊤ = booleanSignedEventIntegral μ v c := by
    rw [← booleanSignedEventIntegral_mul_of_conditioning μ hμ K hK U f v 1 M hu.1 hf hv.1
      hu.2.1 hV ⊤ K.top_mem, booleanScalarMul_comm U v,
      booleanSignedEventIntegral_mul_of_conditioning μ hμ K hK v
        (booleanScalarIndicator joinSeq joinLUB c) U M 1 hv.1
        (booleanScalarIndicator_bounded c) hu.1 hv.2 hu.2 ⊤ K.top_mem,
      booleanScalarMul_comm v, booleanSignedEventIntegral_indicator_mul μ hμ c ⊤ v M hv.1, top_inf_eq]
  change (∫ x, L x ∂weighted.map P) = _
  rw [integral_map hP.aemeasurable hL.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (ENNReal.ofReal (w x)).toReal • F x) =ᵐ[ν] (fun x => w x * F x) := by
    filter_upwards [hwlo] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  change (∫ x, (ENNReal.ofReal (w x)).toReal • F x ∂ν) = _
  rw [integral_congr_ae heq]
  have hBw : BooleanScalarBoundedBy 1 (coordinateScalar γ joinLUB w hw).toRational := hU.symm ▸ hu.1
  have hprod := booleanScalarBoundedBy_mul μ hBw hB
  rw [booleanScalarMul_coordinate] at hprod
  rw [← booleanSignedEventIntegral_coordinate γ μ ⊤ _ (hw.mul hF)
    (eventCoordinate_integrable μ hμ γ ⊤ (hw.mul hF) hprod)]
  have hmuls := booleanScalarMul_coordinate joinSeq joinLUB γ w F hw hF
  dsimp only at hmuls
  rw [hU, hcomp] at hmuls
  exact (congrArg (fun g => booleanSignedEventIntegral μ g ⊤) hmuls.symm).trans ht

/-- The tower identifies the recovered CDF with the CDF over the smaller algebra. -/
theorem booleanConditionalCDF_eq_of_quantileCuts
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    (Z : Scalar)
    (h : ∀ (t : ℚ) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (r : ℚ),
      (booleanConditionalLowerQuantile μ hμ H hH Z t ht₀ ht₁).cut r ∈ K)
    (r : ℚ) :
    booleanConditionalCDF μ hμ H hH Z r = booleanConditionalCDF μ hμ K hK Z r := by
  have hcuts := booleanConditionalCDF_measurable_of_quantileCuts μ hμ H hH K hK Z h r
  let a := (booleanScalarEvaluation joinSeq joinLUB Z).value (Iic (r : ℝ)) measurableSet_Iic
  let u := booleanScalarIndicator joinSeq joinLUB a
  have hu := booleanScalarIndicator_bounded a
  let v := booleanEventProbability μ hμ H hH a
  have hv := (booleanEventProbability_spec μ hμ H hH a).1
  change v = booleanEventProbability μ hμ K hK a
  exact (booleanConditionalExpectation_fix μ hμ K hK v 1 hv hcuts).symm.trans
    (booleanConditionalExpectation_tower μ hμ H hH K hK hKH u 1 hu)

theorem booleanConditionalCDF_rationalLinearForm_eq_of_quantiles
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    {n : ℕ} (Z : Fin n → Scalar) (h : booleanConditionalQuantileAlgebra μ hμ H hH Z ≤ K)
    (q : Fin n → ℚ) (r : ℚ) :
    booleanConditionalCDF μ hμ H hH (booleanScalarRationalLinearForm Z q) r =
      booleanConditionalCDF μ hμ K hK (booleanScalarRationalLinearForm Z q) r :=
  booleanConditionalCDF_eq_of_quantileCuts μ hμ H hH K hK hKH (booleanScalarRationalLinearForm Z q)
    ((booleanConditionalQuantileAlgebra_le_iff μ hμ H hH K hK Z).mp h q) r

private theorem testedBooleanConditionalLaw_rationalProjection_Iic
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K)
    {n : ℕ} (Z : Fin n → Scalar) (c : C) (hc : c ∈ H) (q : Fin n → ℚ) (r : ℚ)
    (h : booleanConditionalCDF μ hμ H hH (booleanScalarRationalLinearForm Z q) r =
      booleanConditionalCDF μ hμ K hK (booleanScalarRationalLinearForm Z q) r) :
    ((coordinateEventDistribution (intrinsicJointBorel joinSeq joinLUB Z) μ c).map
        (rationalLinearForm q)) (Iic (r : ℝ)) =
      ((testedBooleanConditionalLaw μ hμ K hK Z c).map (rationalLinearForm q)) (Iic (r : ℝ)) := by
  let β := intrinsicJointBorel joinSeq joinLUB Z
  let ν := coordinateEventDistribution β μ c
  let η := testedBooleanConditionalLaw μ hμ K hK Z c
  letI : IsFiniteMeasure ν := isFiniteMeasure_coordinateEventDistribution β μ hμ c
  letI : IsFiniteMeasure η := (testedBooleanConditionalLaw_spec μ hμ K hK Z c).1
  let A := rationalLinearForm q ⁻¹' Iic (r : ℝ)
  have hA : MeasurableSet A := measurable_rationalLinearForm q measurableSet_Iic
  rw [Measure.map_apply (measurable_rationalLinearForm q) measurableSet_Iic,
    Measure.map_apply (measurable_rationalLinearForm q) measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν A) (measure_ne_top η A)).mp
  have ht := (testedBooleanConditionalLaw_spec μ hμ K hK Z c).2
    (A.indicator fun _ => 1) (measurable_const.indicator hA) 1
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
  change (∫ x, A.indicator (1 : (Fin n → ℝ) → ℝ) x ∂η) =
    booleanSignedEventIntegral μ (booleanConditionalLawIndicator Z μ hμ K hK A hA) c at ht
  rw [integral_indicator_one hA, Measure.real_def] at ht
  rw [ht, ← booleanConditionalCDF_rationalLinearForm_eq_indicator μ hμ K hK Z q r,
    ← h, booleanConditionalCDF_rationalLinearForm_eq_indicator μ hμ H hH Z q r,
    booleanConditionalLawIndicator_eventIntegral Z μ hμ H hH c hc A hA,
    coordinateEventDistribution_apply β μ c hA]

private theorem booleanConditionalLawAgreement_of_eventLaws
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    {n : ℕ} (Z : Fin n → Scalar)
    (heq : ∀ c ∈ H, coordinateEventDistribution (intrinsicJointBorel joinSeq joinLUB Z) μ c =
      testedBooleanConditionalLaw μ hμ K hK Z c) :
    BooleanConditionalLawAgreement Z μ hμ K H hK hH := by
  intro L hL M hM
  let β := intrinsicJointBorel joinSeq joinLUB Z
  let f := (coordinateScalar β joinLUB L hL).toRational
  have hb := coordinate_boundedBy_of_pointwise β L hL M hM
  have hu := booleanConditionalExpectation_spec μ hμ H hH f M hb
  have hv := booleanConditionalLaw_bounded Z μ hμ K hK L hL M hM
  refine booleanConditionalExpectation_unique μ hμ hu.1 hv.1 hu.2 ⟨fun r => hKH (hv.2 r), ?_⟩
  intro c hc
  rw [← (testedBooleanConditionalLaw_spec μ hμ K hK Z c).2 L hL M hM, ← heq c hc]
  exact (booleanSignedEventIntegral_coordinate β μ c L hL (eventCoordinate_integrable μ hμ β c hL hb)).symm

/-- Rational CDF tests determine whether two nested conditioning algebras give the same law. -/
theorem booleanConditionalLawAgreement_of_rationalCDF_eq
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    {n : ℕ} (Z : Fin n → Scalar)
    (h : ∀ (q : Fin n → ℚ) (r : ℚ),
      booleanConditionalCDF μ hμ H hH (booleanScalarRationalLinearForm Z q) r =
        booleanConditionalCDF μ hμ K hK (booleanScalarRationalLinearForm Z q) r) :
    BooleanConditionalLawAgreement Z μ hμ K H hK hH := by
  apply booleanConditionalLawAgreement_of_eventLaws μ hμ H hH K hK hKH Z
  intro c hc
  letI := isFiniteMeasure_coordinateEventDistribution (intrinsicJointBorel joinSeq joinLUB Z) μ hμ c
  letI := (testedBooleanConditionalLaw_spec μ hμ K hK Z c).1
  exact finiteMeasure_eq_of_rationalProjection_Iic (fun q r =>
    testedBooleanConditionalLaw_rationalProjection_Iic μ hμ H hH K hK Z c hc q r (h q r))

/-- The quantile algebra is the least closed algebra retaining all bounded Borel tests. -/
theorem booleanConditionalLawAgreement_iff_quantileAlgebra_le
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    {n : ℕ} (Z : Fin n → Scalar) :
    BooleanConditionalLawAgreement Z μ hμ K H hK hH ↔
      booleanConditionalQuantileAlgebra μ hμ H hH Z ≤ K := by
  refine ⟨booleanConditionalQuantileAlgebra_le_of_lawAgreement μ hμ H hH K hK Z, ?_⟩
  intro h
  exact booleanConditionalLawAgreement_of_rationalCDF_eq μ hμ H hH K hK hKH Z
    (booleanConditionalCDF_rationalLinearForm_eq_of_quantiles μ hμ H hH K hK hKH Z h)

theorem booleanConditionalQuantileAlgebra_le_iff_independence
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    {n : ℕ} (Z : Fin n → Scalar) :
    booleanConditionalQuantileAlgebra μ hμ H hH Z ≤ K ↔
      BooleanConditionalIndependence μ hμ K hK (booleanAdjoinTuple Z K) H :=
  (booleanConditionalLawAgreement_iff_quantileAlgebra_le μ hμ H hH K hK hKH Z).symm.trans
    (booleanConditionalLawAgreement_iff_independence μ hμ K H hK hH Z hKH)

/-- The cuts of all bounded Borel tests generate the same algebra as the quantiles. -/
theorem booleanConditionalQuantileAlgebra_eq_testCutClosure
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) {n : ℕ} (Z : Fin n → Scalar) :
    booleanConditionalQuantileAlgebra μ hμ H hH Z =
      booleanSigmaClosure {a : C | ∃ (L : (Fin n → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0)
          (hM : ∀ x, |L x| ≤ M) (r : ℚ), a = (booleanConditionalLaw Z μ hμ H hH L hL M hM).cut r} := by
  let T := {a : C | ∃ (L : (Fin n → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0)
      (hM : ∀ x, |L x| ≤ M) (r : ℚ), a = (booleanConditionalLaw Z μ hμ H hH L hL M hM).cut r}
  let Q := booleanConditionalQuantileAlgebra μ hμ H hH Z
  have hQ := booleanConditionalQuantileAlgebra_countableSupClosed μ hμ H hH Z
  have hQH := booleanConditionalQuantileAlgebra_le μ hμ H hH Z
  have hTH : booleanSigmaClosure T ≤ H := booleanSigmaClosure_le hH (by
    rintro _ ⟨L, hL, M, hM, r, rfl⟩
    exact (booleanConditionalLaw_bounded Z μ hμ H hH L hL M hM).2 r)
  have hTC := booleanSigmaClosure_countableSupClosed T
  apply le_antisymm
  · apply (booleanConditionalLawAgreement_iff_quantileAlgebra_le μ hμ H hH _ hTC hTH Z).mp
    apply (booleanConditionalLawAgreement_iff_measurable μ hμ H hH _ hTC Z hTH).mpr
    intro L hL M hM r
    exact subset_booleanSigmaClosure ⟨L, hL, M, hM, r, rfl⟩
  · apply booleanSigmaClosure_le hQ
    rintro _ ⟨L, hL, M, hM, r, rfl⟩
    have h := (booleanConditionalLawAgreement_iff_quantileAlgebra_le μ hμ H hH Q hQ hQH Z).mpr le_rfl
    exact (booleanConditionalLawAgreement_iff_measurable μ hμ H hH Q hQ Z hQH).mp h L hL M hM r

private theorem rationalLinearForm_single_identity :
    rationalLinearForm (1 : Fin 1 → ℚ) = Function.eval (0 : Fin 1) := by
  funext z
  simp [rationalLinearForm]

private theorem booleanScalarRationalLinearForm_single_identity (Z : Scalar) :
    booleanScalarRationalLinearForm (fun _ : Fin 1 => Z) 1 = Z := by
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [booleanScalarRationalLinearForm, intrinsicJointBorelApply_cut,
    rationalLinearForm_single_identity, intrinsicJointBorel_coordinateCut]

/-- Rational closed lower rays determine a finite Borel measure on the real line. -/
theorem realMeasure_eq_of_rational_Iic {ν η : Measure ℝ} [IsFiniteMeasure ν]
    (h : ∀ r : ℚ, ν (Iic (r : ℝ)) = η (Iic (r : ℝ))) : ν = η := by
  let A := ⋃ r : ℚ, {Iic (r : ℝ)}
  let B (n : ℕ) := Iic (n : ℝ)
  apply Measure.ext_of_generateFrom_of_iUnion A B Real.borel_eq_generateFrom_Iic_rat
    Real.isPiSystem_Iic_rat
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  · intro n
    exact mem_iUnion.mpr ⟨(n : ℚ), by simp [B]⟩
  · intro n
    exact measure_ne_top _ _
  · intro E hE
    obtain ⟨r, hr⟩ := mem_iUnion.mp hE
    rw [mem_singleton_iff.mp hr]
    exact h r

/-- For one scalar, the recovered CDF of the identity form already determines the conditional law. -/
theorem booleanConditionalLawAgreement_of_singleCDF_eq
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H)
    (Z : Scalar)
    (h : ∀ r : ℚ, booleanConditionalCDF μ hμ H hH Z r = booleanConditionalCDF μ hμ K hK Z r) :
    BooleanConditionalLawAgreement (fun _ : Fin 1 => Z) μ hμ K H hK hH := by
  let v : Fin 1 → Scalar := fun _ => Z
  let β := intrinsicJointBorel joinSeq joinLUB v
  apply booleanConditionalLawAgreement_of_eventLaws μ hμ H hH K hK hKH v
  intro c hc
  let ν := coordinateEventDistribution β μ c
  let η := testedBooleanConditionalLaw μ hμ K hK v c
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : (e : (Fin 1 → ℝ) → ℝ) = rationalLinearForm (1 : Fin 1 → ℚ) :=
    rationalLinearForm_single_identity.symm
  letI : IsFiniteMeasure ν := isFiniteMeasure_coordinateEventDistribution β μ hμ c
  letI : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map (μ := ν) e
  apply e.measurableEmbedding.map_injective
  change ν.map e = η.map e
  apply realMeasure_eq_of_rational_Iic
  intro r
  have hr := testedBooleanConditionalLaw_rationalProjection_Iic μ hμ H hH K hK v c hc 1 r
  rw [he]
  apply hr
  rw [booleanScalarRationalLinearForm_single_identity]
  exact h r

private def singleQuantileCuts (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (Z : Scalar) : Set C :=
  {a | ∃ (t : ℚ) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (r : ℚ),
    a = (booleanConditionalLowerQuantile μ hμ H hH Z t ht₀ ht₁).cut r}

/-- The identity quantiles suffice in the measurability criterion in Theorem 6.23. -/
theorem booleanConditionalLawAgreement_iff_singleQuantileCuts
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (K : BooleanSubalgebra C) (hK : IsCountableSupClosed joinSeq K) (hKH : K ≤ H) (Z : Scalar) :
    BooleanConditionalLawAgreement (fun _ : Fin 1 => Z) μ hμ K H hK hH ↔
      ∀ (t : ℚ) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) (r : ℚ),
        (booleanConditionalLowerQuantile μ hμ H hH Z t ht₀ ht₁).cut r ∈ K := by
  constructor
  · intro h
    simpa only [booleanScalarRationalLinearForm_single_identity] using
      (booleanConditionalQuantileAlgebra_le_iff μ hμ H hH K hK (fun _ : Fin 1 => Z)).mp
        (booleanConditionalQuantileAlgebra_le_of_lawAgreement μ hμ H hH K hK _ h) 1
  · intro h
    exact booleanConditionalLawAgreement_of_singleCDF_eq μ hμ H hH K hK hKH Z
      (booleanConditionalCDF_eq_of_quantileCuts μ hμ H hH K hK hKH Z h)

/-- For a single scalar, the rational cuts of its identity quantiles generate the entire law algebra. -/
theorem booleanConditionalQuantileAlgebra_eq_singleQuantileCutClosure
    (μ : BooleanSigmaMeasureData C joinSeq) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H) (Z : Scalar) :
    booleanConditionalQuantileAlgebra μ hμ H hH (fun _ : Fin 1 => Z) =
      booleanSigmaClosure (singleQuantileCuts μ hμ H hH Z) := by
  let S := singleQuantileCuts μ hμ H hH Z
  let K := booleanSigmaClosure S
  have hK := booleanSigmaClosure_countableSupClosed S
  have hKH : K ≤ H := booleanSigmaClosure_le hH (by
    rintro _ ⟨t, ht₀, ht₁, r, rfl⟩
    exact booleanConditionalLowerQuantile_measurable μ hμ H hH Z t ht₀ ht₁ r)
  apply le_antisymm
  · apply (booleanConditionalLawAgreement_iff_quantileAlgebra_le μ hμ H hH K hK hKH _).mp
    apply (booleanConditionalLawAgreement_iff_singleQuantileCuts μ hμ H hH K hK hKH Z).mpr
    intro t ht₀ ht₁ r
    exact subset_booleanSigmaClosure ⟨t, ht₀, ht₁, r, rfl⟩
  · apply booleanSigmaClosure_le (booleanConditionalQuantileAlgebra_countableSupClosed μ hμ H hH _)
    rintro _ ⟨t, ht₀, ht₁, r, rfl⟩
    apply subset_booleanSigmaClosure
    refine ⟨1, t, ht₀, ht₁, r, ?_⟩
    rw [booleanScalarRationalLinearForm_single_identity]

end
end NakanoLattices
