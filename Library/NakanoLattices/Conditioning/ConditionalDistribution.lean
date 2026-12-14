import NakanoLattices.Conditioning.ConditionalExpectationOrderLimits

/-! Conditional Borel tests on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB
local notation "addS" => booleanScalarAdd joinSeq joinLUB
local notation "smulS" => booleanScalarSmul joinSeq joinLUB

theorem coordinate_boundedBy_of_pointwise {X : Type*} [MeasurableSpace X]
    (β : SigmaBooleanEvaluation X C joinSeq) (L : X → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    BooleanScalarBoundedBy M (coordinateScalar β joinLUB L hL).toRational :=
  ⟨(booleanScalarConst_coordinate joinSeq joinLUB β (-(M : ℝ))).le.trans
    (coordinateScalar_le_of_le joinSeq joinLUB β _ _ measurable_const hL
      (fun x => (abs_le.mp (hM x)).1)),
    (coordinateScalar_le_of_le joinSeq joinLUB β _ _ hL measurable_const
      (fun x => (abs_le.mp (hM x)).2)).trans
        (booleanScalarConst_coordinate joinSeq joinLUB β (M : ℝ)).ge⟩

variable {ι : Type*} [Countable ι] (z : ι → IntrinsicRationalScalar C ⊥ ⊤)

local notation "β" => intrinsicJointBorel joinSeq joinLUB z

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

/-- Definition 6.4. Evaluate a bounded Borel test on the original tuple
and condition the resulting scalar on the original subalgebra. -/
def booleanConditionalLaw (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) : Scalar :=
  booleanConditionalExpectation μ hμ H hH (coordinateScalar β joinLUB L hL).toRational M
    (coordinate_boundedBy_of_pointwise β L hL M hM)

local notation "Law" => booleanConditionalLaw z μ hμ H hH

theorem booleanConditionalLaw_bounded (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    BooleanScalarBoundedBy M (Law L hL M hM) ∧ ∀ q, (Law L hL M hM).cut q ∈ H :=
  ⟨(booleanConditionalExpectation_spec μ hμ H hH _ _ _).1,
    (booleanConditionalExpectation_spec μ hμ H hH _ _ _).2.1⟩

theorem booleanConditionalLaw_eq_of_bounds (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M N : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (hN : ∀ x, |L x| ≤ (N : ℝ)) :
    Law L hL M hM = Law L hL N hN := by
  unfold booleanConditionalLaw
  have h₁ := booleanConditionalExpectation_spec μ hμ H hH _ M (coordinate_boundedBy_of_pointwise β L hL M hM)
  have h₂ := booleanConditionalExpectation_spec μ hμ H hH _ N (coordinate_boundedBy_of_pointwise β L hL N hN)
  exact booleanConditionalExpectation_unique μ hμ h₁.1 h₂.1 h₁.2 h₂.2

/-- Every original conditioning-event integral is a test of the corresponding
Borel value law. -/
theorem booleanConditionalLaw_eventIntegral (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (a : C) (ha : a ∈ H) :
    booleanSignedEventIntegral μ (Law L hL M hM) a =
      ∫ x, L x ∂coordinateEventDistribution β μ a := by
  have hb := coordinate_boundedBy_of_pointwise β L hL M hM
  exact ((booleanConditionalExpectation_spec μ hμ H hH _ _ hb).2.2 a ha).trans
    (booleanSignedEventIntegral_coordinate β μ a L hL (eventCoordinate_integrable μ hμ β a hL hb))

omit [Countable ι] in
private theorem indicatorOne_abs_le_one (D : Set (ι → ℝ)) (x : ι → ℝ) :
    |D.indicator (fun _ => (1 : ℝ)) x| ≤ (1 : ℝ≥0) := by
  by_cases hx : x ∈ D <;> simp [hx]

/-- The conditional probability of a Borel event of the tuple. -/
def booleanConditionalLawIndicator (D : Set (ι → ℝ)) (hD : MeasurableSet D) : Scalar :=
  Law (D.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hD) 1
    (indicatorOne_abs_le_one D)

theorem booleanConditionalLawIndicator_eventIntegral (a : C) (ha : a ∈ H)
    (D : Set (ι → ℝ)) (hD : MeasurableSet D) :
    booleanSignedEventIntegral μ (booleanConditionalLawIndicator z μ hμ H hH D hD) a =
      (μ.mass (a ⊓ (β).value D hD)).toReal := by
  rw [booleanConditionalLawIndicator, booleanConditionalLaw_eventIntegral z μ hμ H hH _ _ _ _ a ha]
  change (∫ x, D.indicator (1 : (ι → ℝ) → ℝ) x ∂coordinateEventDistribution β μ a) = _
  rw [integral_indicator_one hD, Measure.real_def, coordinateEventDistribution_apply β μ a hD]

/-- Two tuples have the same conditional distribution when they agree on
every bounded Borel test. -/
def SameBooleanConditionalLaw (z' : ι → Scalar) : Prop :=
  ∀ (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)),
    Law L hL M hM = booleanConditionalLaw z' μ hμ H hH L hL M hM

theorem SameBooleanConditionalLaw.indicator {z' : ι → Scalar}
    (h : SameBooleanConditionalLaw z μ hμ H hH z') {D : Set (ι → ℝ)} (hD : MeasurableSet D) :
    booleanConditionalLawIndicator z μ hμ H hH D hD =
      booleanConditionalLawIndicator z' μ hμ H hH D hD :=
  h _ (measurable_const.indicator hD) 1 (indicatorOne_abs_le_one D)

/-- The finite Borel distributions on the conditioning events determine the
conditional values through the original integral tests. -/
theorem sameBooleanConditionalLaw_of_eventDistributions (z' : ι → Scalar)
    (h : ∀ a ∈ H, coordinateEventDistribution β μ a =
      coordinateEventDistribution (intrinsicJointBorel joinSeq joinLUB z') μ a) :
    SameBooleanConditionalLaw z μ hμ H hH z' := by
  intro L hL M hM
  obtain ⟨hb, hcuts⟩ := booleanConditionalLaw_bounded z μ hμ H hH L hL M hM
  obtain ⟨hb', hcuts'⟩ := booleanConditionalLaw_bounded z' μ hμ H hH L hL M hM
  have htest (a : C) (ha : a ∈ H) :
      booleanSignedEventIntegral μ (Law L hL M hM) a =
        booleanSignedEventIntegral μ (booleanConditionalLaw z' μ hμ H hH L hL M hM) a := by
    rw [booleanConditionalLaw_eventIntegral z μ hμ H hH L hL M hM a ha,
      booleanConditionalLaw_eventIntegral z' μ hμ H hH L hL M hM a ha, h a ha]
  exact le_antisymm
    (boundedScalar_le_of_eventTests μ hμ H hb hb' hcuts hcuts' (fun a ha => (htest a ha).le))
    (boundedScalar_le_of_eventTests μ hμ H hb' hb hcuts' hcuts (fun a ha => (htest a ha).ge))

theorem conditionalExpectation_eq_of_input_eq {f g : Scalar} {M : ℝ≥0} (h : f = g)
    (hf : BooleanScalarBoundedBy M f) (hg : BooleanScalarBoundedBy M g) :
    booleanConditionalExpectation μ hμ H hH f M hf = booleanConditionalExpectation μ hμ H hH g M hg := by
  subst g
  rfl

theorem booleanConditionalLaw_const (r : ℝ) (M : ℝ≥0) (hr : |r| ≤ (M : ℝ)) :
    Law (fun _ => r) measurable_const M (fun _ => hr) = constS r := by
  have he := (booleanScalarConst_coordinate joinSeq joinLUB β r).symm
  have hb : BooleanScalarBoundedBy M (constS r) :=
    he ▸ coordinate_boundedBy_of_pointwise β (fun _ => r) measurable_const M (fun _ => hr)
  unfold booleanConditionalLaw
  refine (conditionalExpectation_eq_of_input_eq μ hμ H hH he _ hb).trans ?_
  apply booleanConditionalExpectation_fix μ hμ H hH _ M hb
  intro q
  rw [booleanScalarConst_cut]
  split <;> simp

theorem booleanConditionalLaw_mono {L R : (ι → ℝ) → ℝ} (hL : Measurable L) (hR : Measurable R)
    (M N : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (hN : ∀ x, |R x| ≤ (N : ℝ))
    (h : L ≤ R) : Law L hL M hM ≤ Law R hR N hN :=
  booleanConditionalExpectation_mono μ hμ H hH M N _ _
    (coordinateScalar_le_of_le joinSeq joinLUB β L R hL hR h)

theorem booleanConditionalLaw_nonneg (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (h : ∀ x, 0 ≤ L x) :
    constS 0 ≤ Law L hL M hM := by
  unfold booleanConditionalLaw
  apply booleanConditionalExpectation_nonneg
  rw [booleanScalarConst_coordinate joinSeq joinLUB β]
  exact coordinateScalar_le_of_le joinSeq joinLUB β _ _ measurable_const hL h

theorem booleanConditionalLaw_add (L R : (ι → ℝ) → ℝ) (hL : Measurable L) (hR : Measurable R)
    (M N : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (hN : ∀ x, |R x| ≤ (N : ℝ)) :
    Law (fun x => L x + R x) (hL.add hR) (M + N)
      (fun x => (abs_add_le (L x) (R x)).trans (add_le_add (hM x) (hN x))) =
      addS (Law L hL M hM) (Law R hR N hN) := by
  unfold booleanConditionalLaw
  exact (conditionalExpectation_eq_of_input_eq μ hμ H hH
    (booleanScalarAdd_coordinate joinSeq joinLUB β L R hL hR).symm _ _).trans
      (booleanConditionalExpectation_add μ hμ H hH _ _ M N _ _)

theorem booleanConditionalLaw_smul (L : (ι → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) (t : ℝ) :
    Law (fun x => t * L x) (hL.const_mul t) (‖t‖₊ * M)
      (fun x => by
        simpa only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_left (hM x) (abs_nonneg t)) =
      smulS t (Law L hL M hM) := by
  unfold booleanConditionalLaw
  exact (conditionalExpectation_eq_of_input_eq μ hμ H hH
    (booleanScalarSmul_coordinate joinSeq joinLUB β t L hL).symm _ _).trans
      (booleanConditionalExpectation_smul μ hμ H hH t _ M _)

/-- Increasing bounded tests and their pointwise supremum give the
corresponding increasing supremum of conditional values. -/
theorem booleanConditionalLaw_monotone_isLUB (L : ℕ → (ι → ℝ) → ℝ) (R : (ι → ℝ) → ℝ)
    (hL : ∀ n, Measurable (L n)) (M : ℝ≥0) (hM : ∀ n x, |L n x| ≤ (M : ℝ))
    (hmono : Monotone L) (hsup : ∀ x, IsLUB (range fun n => L n x) (R x)) :
    ∃ (hR : Measurable R) (hMR : ∀ x, |R x| ≤ (M : ℝ)),
      Monotone (fun n => Law (L n) (hL n) M (hM n)) ∧
        IsLUB (range fun n => Law (L n) (hL n) M (hM n)) (Law R hR M hMR) := by
  have hR : Measurable R := by
    rw [show R = (fun x => ⨆ n, L n x) from funext fun x => (hsup x).ciSup_eq.symm]
    exact Measurable.iSup hL
  have hMR (x : ι → ℝ) : |R x| ≤ (M : ℝ) := by
    refine abs_le.mpr ⟨(abs_le.mp (hM 0 x)).1.trans ((hsup x).1 (mem_range_self 0)), ?_⟩
    apply (hsup x).2
    rintro _ ⟨n, rfl⟩
    exact (abs_le.mp (hM n x)).2
  refine ⟨hR, hMR, ?_⟩
  apply booleanConditionalExpectation_monotone_isLUB μ hμ H hH
  · intro i j hij
    exact coordinateScalar_le_of_le joinSeq joinLUB β _ _ (hL i) (hL j) (hmono hij)
  · exact coordinateScalar_isLUB joinSeq joinLUB β L R hL hR hsup

end
end NakanoLattices
