import NakanoFoundations.EssentialRange
import NakanoLattices.Reconstruction.CompactRange
import NakanoLattices.Signatures.BooleanNakanoPartition

/-! The compact range sentences on the original Boolean many-ball structure. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory Set
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [BooleanAlgebra C] {cSup : (ℕ → C) → C}
  {hcSup : ∀ a, IsLUB (range a) (cSup a)}
  {m : BooleanSigmaMeasureData C cSup} {p : BooleanNakanoExponent cSup hcSup}

local notation "X" => BooleanNakanoSpace m p
local notation "Θ" => cutModular (m := m) (p := p)
local notation "β" => booleanScalarEvaluation cSup hcSup p.scalar

/-- A nonzero finite event supplies a positive normalized indicator with
exactly that original support. -/
theorem exists_norm_one_supported_on_event {e : C} (he : e ≠ ⊥) (hfin : m.mass e < ∞) :
    ∃ x : X, 0 ≤ x ∧ ‖x‖ = 1 ∧ booleanScalarSupport cSup hcSup x.scalar = e := by
  let y : X := ⟨booleanScalarIndicator cSup hcSup e,
    (booleanNakanoModular_indicator cSup hcSup m e p.scalar).trans_lt hfin⟩
  have hypos : 0 ≤ y := by
    apply scalar_le_iff.mp
    intro q
    change (booleanScalarConst cSup hcSup 0).cut q ≤ (booleanScalarIndicator cSup hcSup e).cut q
    rw [booleanScalarConst_cut, booleanScalarIndicator_cut]
    by_cases hq : q < 0 <;> simp [hq]
  have hynz : y ≠ 0 := by
    intro hy
    have hyMod : Θ y = m.mass e := booleanNakanoModular_indicator cSup hcSup m e p.scalar
    rw [hy] at hyMod
    have hz : Θ (0 : X) = 0 := by
      change booleanNakanoModular cSup hcSup m (booleanScalarConst cSup hcSup 0) p.scalar = 0
      exact booleanNakanoModular_zero cSup hcSup m p.scalar
    exact he ((m.mass_eq_zero_iff e).mp (hyMod.symm.trans hz))
  have hyNorm : 0 < ‖y‖ := norm_pos_iff.mpr hynz
  refine ⟨‖y‖⁻¹ • y, smul_nonneg (inv_nonneg.mpr hyNorm.le) hypos, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyNorm.le), inv_mul_cancel₀ hyNorm.ne']
  · rw [scalar_smul, booleanScalarSupport_smul_of_ne_zero cSup hcSup (inv_ne_zero hyNorm.ne')]
    exact booleanScalarSupport_indicator cSup hcSup e

/-- If the exponent lies in the compact set with Boolean value one, the
polynomial test on each unit vector is bounded by its approximation error. -/
theorem abs_cutModular_dyadicPolynomial_le {K : CompactNakanoRange}
    (hc : (β).value K.values K.compact.isClosed.measurableSet = ⊤)
    (P : CompactContainmentPolynomials K) (x : X) (n : ℕ) :
    |∑ j ∈ Finset.range ((P.polynomial n).natDegree + 1),
      (P.polynomial n).coeff j * (Θ (((2 : ℝ) ^ j) • x)).toReal| ≤
        containmentTolerance n * (Θ x).toReal := by
  let J := Icc K.lower K.upper
  have hJ : (β).value J measurableSet_Icc = ⊤ := by
    apply top_unique
    rw [← hc]
    exact coordinateValue_mono cSup hcSup β K.compact.isClosed.measurableSet
      measurableSet_Icc K.subset_enclosingInterval
  have h₁ : J ⊆ Ici 1 := fun _ h => K.enclosingInterval.one_le_lower.trans h.1
  let σ := booleanExponentDistribution cSup hcSup m x.scalar p.scalar J
  have hmass : σ univ = Θ x :=
    booleanExponentDistribution_univ cSup hcSup m x.scalar p.scalar measurableSet_Icc h₁ hJ
  letI : IsFiniteMeasure σ := ⟨hmass ▸ x.finite_modular⟩
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let H : C(J, ℝ) :=
    ⟨fun q => Metric.infDist (q : ℝ) K.values, (Metric.continuous_infDist_pt _).comp continuous_subtype_val⟩
  have hzero : ∫ q, H q ∂σ = 0 := by
    have hmem : ∀ᵐ q : J ∂σ, (q : ℝ) ∈ K.values :=
      ae_mem_of_support_le_exponentEvent cSup hcSup m x.scalar p.scalar measurableSet_Icc hJ
        K.compact.isClosed.measurableSet (by rw [hc]; exact le_top)
    have h : (fun q => H q) =ᵐ[σ] fun _ => 0 :=
      hmem.mono fun _ hq => Metric.infDist_zero_of_mem hq
    rw [integral_congr_ae h, integral_zero]
  have hmom (j : ℕ) :
      (∫ q : J, (2 : ℝ) ^ ((j : ℝ) * (q : ℝ)) ∂σ) = (Θ (((2 : ℝ) ^ j) • x)).toReal := by
    change _ = (booleanNakanoModular cSup hcSup m (((2 : ℝ) ^ j) • x).scalar p.scalar).toReal
    rw [scalar_smul, booleanNakanoModular_smul_toReal_eq_integral cSup hcSup m
      x.scalar p.scalar measurableSet_Icc h₁ hJ (by positivity : 0 < (2 : ℝ) ^ j)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) j q)
  simpa only [hzero, hmom, hmass, zero_sub, abs_neg] using
    integral_dyadicPolynomial_error_le σ H (P.polynomial n) (P.error_le n)

variable (L : LanguageParameters) (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "P₀" => (originalBallStructure (m := m) L hL).toPrestructure

/-- A Boolean-full compact range implies every polynomial containment sentence
on the original balls. -/
theorem originalBallStructure_models_compactContainmentTheory {K : CompactNakanoRange}
    (hc : (β).value K.values K.compact.isClosed.measurableSet = ⊤)
    (P : CompactContainmentPolynomials K) :
    Theory.Models (compactContainmentTheory L P) P₀ := by
  rintro _ ⟨n, rfl⟩
  rw [compactContainmentCondition_satisfiedBy_iff]
  intro a
  let x : X := (a 0).1
  have hval (j : ℕ) : ((dyadicScaledTerm L j).realize P₀ a).1 = (((2 : ℚ) ^ j : ℚ) : ℝ) • x := by
    unfold dyadicScaledTerm
    rfl
  simp only [originalBallStructure_rawModularValue, hval]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (P.polynomial n).coeff j *
    (Θ (((2 : ℝ) ^ j) • x)).toReal) ((P.polynomial n).natDegree + 1)]
  have hball : ‖x‖ ≤ (((1 : BallRadius) : ℕ) : ℝ) := (a 0).2
  have hx : ‖x‖ ≤ 1 := by simpa using hball
  have hθ : (Θ x).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((norm_le_one_iff_modular_le_one x).mp hx)
  exact (abs_cutModular_dyadicPolynomial_le hc P x n).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hθ (by unfold containmentTolerance; positivity))

/-- A window meeting the intrinsic essential range has an exact positive
unit witness on the original Boolean algebra if that window contains a
nonzero finite subevent. Semifiniteness suffices for all windows. -/
theorem exists_norm_one_supported_in_exponentWindow {K : Set ℝ}
    (hsemi : ∀ e : C, e ≠ ⊥ → ∃ b : C, b ≤ e ∧ b ≠ ⊥ ∧ m.mass b < ∞)
    (hessential : K ⊆ sigmaBooleanEssentialRange β K)
    {a b q : ℝ} (hq : q ∈ K) (hlo : a < q) (hhi : q < b) :
    ∃ x : X, 0 ≤ x ∧ ‖x‖ = 1 ∧
      booleanScalarSupport cSup hcSup x.scalar ≤ (β).value (Ioo a b) measurableSet_Ioo := by
  let r := min (q - a) (b - q)
  have hr : 0 < r := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hsmall : Metric.ball q r ⊆ Ioo a b := by
    intro z hz
    have hz' : |z - q| < r := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
    have hleft := (abs_lt.mp hz').1
    have hright := (abs_lt.mp hz').2
    have hr₁ : r ≤ q - a := min_le_left _ _
    have hr₂ : r ≤ b - q := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hne : (β).value (Metric.ball q r) measurableSet_ball ≠ ⊥ := (hessential hq).2 r hr
  obtain ⟨e, he, hne, hfin⟩ := hsemi _ hne
  obtain ⟨x, hx, hxnorm, hxs⟩ :=
    exists_norm_one_supported_on_event (p := p) hne hfin
  exact ⟨x, hx, hxnorm, hxs.le.trans (he.trans (coordinateValue_mono cSup hcSup β
    measurableSet_ball measurableSet_Ioo hsmall))⟩

private theorem rawPinningScaleDefectValue_eq_zero {interval : WeightedDefect.ExponentInterval}
    (w : PinningInterval interval) {N : BallRadius} {k : ℕ}
    (tests : WindowTestFamily N k) (i : Fin (k + 1))
    (a : Prestructure.Assignment P₀ (pinningContext L))
    (hs : booleanScalarSupport cSup hcSup (a 0).1.scalar ≤
      (β).value (Icc (w.lower : ℝ) (w.upper : ℝ)) measurableSet_Icc) :
    rawPinningScaleDefectValue L w tests i P₀ a = 0 := by
  let x : X := (a 0).1
  let t : ℝ := (tests.scale i).value
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast (tests.scale i).value_pos
  have hscale :
      pinningLower w (tests.scale i) * (Θ x).toReal ≤ (Θ (t • x)).toReal ∧
      (Θ (t • x)).toReal ≤ pinningUpper w (tests.scale i) * (Θ x).toReal := by
    exact booleanNakanoModular_toReal_scale_bounds_on_support cSup hcSup m
      p.scalar p.one_le_lower p.full x.scalar x.finite_modular ht hs
  unfold rawPinningScaleDefectValue
  simp only [originalBallStructure_rawModularValue]
  change max (pinningLower w (tests.scale i) * (Θ x).toReal - (Θ (t • x)).toReal) 0 +
    max ((Θ (t • x)).toReal - pinningUpper w (tests.scale i) * (Θ x).toReal) 0 = 0
  rw [max_eq_right (sub_nonpos.mpr hscale.1), max_eq_right (sub_nonpos.mpr hscale.2), add_zero]

/-- The compact window sentences hold on the original Boolean balls when
the compact set is essential and the original measure is semifinite. -/
theorem originalBallStructure_models_compactWindowTheory (K : CompactNakanoRange)
    (hsemi : ∀ e : C, e ≠ ⊥ → ∃ b : C, b ≤ e ∧ b ≠ ⊥ ∧ m.mass b < ∞)
    (hessential : K.values ⊆ sigmaBooleanEssentialRange β K.values) :
    Theory.Models (compactWindowTheory L K) P₀ := by
  rw [models_compactWindowTheory_iff]
  rintro w ⟨q, hq, hlow, hupp⟩ N k tests
  rw [pinningCondition_satisfiedBy_iff]
  intro η hη
  obtain ⟨x, hx, hxnorm, hxs⟩ := exists_norm_one_supported_in_exponentWindow hsemi hessential hq hlow hupp
  have hxsClosed := hxs.trans (coordinateValue_mono cSup hcSup β measurableSet_Ioo
    measurableSet_Icc Ioo_subset_Icc_self)
  let xBall : ClosedBall X 1 := ⟨x, by simp [hxnorm]⟩
  let a : Prestructure.Assignment P₀ (pinningContext L) := fun _ => xBall
  have hwindow : rawPinningWindowValue L w tests P₀ a = 0 := by
    unfold rawPinningWindowValue
    simp_rw [rawPinningScaleDefectValue_eq_zero L hL w tests _ a hxsClosed]
    simp
  have htarget : rawPinningTargetValue L w tests P₀ a = 0 := by
    unfold rawPinningTargetValue
    rw [originalBallStructure_rawNormValue, originalBallStructure_fragmentationPositivityGuardTerm_val,
      originalBallStructure_rawNormValue, hwindow]
    change ‖|x| - x‖ + |‖x‖ - 1| + 0 = 0
    rw [abs_of_nonneg hx, sub_self, norm_zero, hxnorm]
    norm_num
  exact ⟨a, htarget ▸ hη⟩

end
end NakanoLattices.BooleanNakanoSpace
