import NakanoLattices.ConditionalLaws.ChangeAnchorDensity
import NakanoLattices.Conditioning.ConditionalDistributionArguments
import NakanoLattices.ParameterBands.RatioAlgebraRestriction
import NakanoLattices.ParameterBands.RatioConvergence

/-! A nonnegative homogeneous Borel test splits at the original anchor support. -/

namespace NakanoLattices

open GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]
variable {ι κ : Type*} [Countable ι] [Countable κ]

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Val" => ((Unit ⊕ ι) → ℝ) × (κ → ℝ)
local notation "Test" => (κ → ℝ) → ℝ → (ι → ℝ) → ℝ
local notation "packTest(" L ")" => fun x : Val => L x.2 (x.1 (.inl ())) (x.1 ∘ Sum.inr)

/-- The positive event integral of a joint Borel test of a tuple, an exponent,
and a tuple of parameters, evaluated on the original algebra. -/
def tupleBorelEventIntegral (m : BooleanSigmaMeasureData C joins)
    (q : Scalar) (b : ι → Scalar) (w : κ → Scalar) (L : Test) (hL : Measurable (packTest(L))) (c : C) : ℝ≥0∞ :=
  booleanWeightedEventMass joins joinLUB m
    (coordinateScalar (intrinsicPairedBorel (Sum.elim (fun _ : Unit => q) b) w)
      joinLUB (packTest(L)) hL).toRational c

private theorem tupleBorelEventIntegral_coordinate {Y : Type*} [MeasurableSpace Y]
    (m : BooleanSigmaMeasureData C joins) (β : SigmaBooleanEvaluation Y C joins)
    (q : Y → ℝ) (b : ι → Y → ℝ) (w : κ → Y → ℝ)
    (hq : Measurable q) (hb : ∀ i, Measurable (b i)) (hw : ∀ i, Measurable (w i))
    (L : Test) (hL : Measurable (packTest(L))) (c : C) :
    tupleBorelEventIntegral m (coordinateScalar β joinLUB q hq).toRational
      (fun i => (coordinateScalar β joinLUB (b i) (hb i)).toRational)
      (fun i => (coordinateScalar β joinLUB (w i) (hw i)).toRational) L hL c =
    ∫⁻ y, ENNReal.ofReal (L (fun i => w i y) (q y) (fun i => b i y)) ∂coordinateEventDistribution β m c := by
  let u : (Unit ⊕ ι) ⊕ κ → Y → ℝ := Sum.elim (Sum.elim (fun _ => q) b) w
  have hu (i : (Unit ⊕ ι) ⊕ κ) : Measurable (u i) := by
    rcases i with (i | i) | i
    · exact hq
    · exact hb i
    · exact hw i
  have he : (fun i => (coordinateScalar β joinLUB (u i) (hu i)).toRational) =
      Sum.elim (Sum.elim (fun _ => (coordinateScalar β joinLUB q hq).toRational)
        (fun i => (coordinateScalar β joinLUB (b i) (hb i)).toRational))
        (fun i => (coordinateScalar β joinLUB (w i) (hw i)).toRational) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  let split (x : ((Unit ⊕ ι) ⊕ κ) → ℝ) : Val := (x ∘ Sum.inl, x ∘ Sum.inr)
  have hsplit : Measurable split :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr i))
  have h := intrinsicJointBorelApply_of_coordinate joins joinLUB β u hu
    (packTest(L) ∘ split) (hL.comp hsplit)
  rw [he] at h
  unfold tupleBorelEventIntegral
  change booleanWeightedEventMass joins joinLUB m
    (intrinsicJointBorelApply joins joinLUB _ (packTest(L) ∘ split) (hL.comp hsplit)) c = _
  rw [h, booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate]
  rfl

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "e" => σ a.scalar
local instance homogeneousSupportIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d
local notation "ν" => conditionalScaleSupportMeasure a
local notation "P" => conditionalScaleSupportExponent a
local notation "onSupport(" c ")" => (⟨c ⊓ e, inf_le_right⟩ : Iic e)

private theorem supportEventLaw_withDensity {Y : Type*} [MeasurableSpace Y]
    (β : SigmaBooleanEvaluation Y C joins) (c : Iic e) (W : Y → ℝ) (hW : Measurable W)
    (hpow : (coordinateScalar β joinLUB W hW).toRational =
      booleanNakanoPower joins joinLUB a.scalar p.scalar) :
    coordinateEventDistribution (supportEvaluation a β) ν c =
      (coordinateEventDistribution β μ c.1).withDensity (fun y => ENNReal.ofReal (W y)) :=
  anchorWeightOn_coordinateLaw a β le_rfl c W hW hpow

set_option maxHeartbeats 1500000 in
/-- On the support, homogeneity absorbs the anchor into the weight. Off the
support, the covered tuple is zero and the named arguments stay in place. -/
theorem tupleBorelEventIntegral_split_support (ha : 0 ≤ a)
    (b : ι → X) (w : κ → X) (hw : ∀ i, w i ∈ principalBand a)
    (L : Test) (hL : Measurable (packTest(L))) (c : C)
    {D : Set ℝ} (hD : MeasurableSet D)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value D hD = ⊤)
    (hhom : ∀ z q y t, q ∈ D → 0 < t → L (t • z) q (t • y) = t ^ q * L z q y) :
    tupleBorelEventIntegral μ p.scalar (fun i => (b i).scalar) (fun i => (w i).scalar) L hL c =
      tupleBorelEventIntegral ν P (fun i => supportRatio a (b i)) (fun i => supportRatio a (w i)) L hL
        onSupport(c) +
      tupleBorelEventIntegral μ p.scalar (fun i => (b i).scalar) (fun _ => (0 : X).scalar) L hL (c ⊓ eᶜ) := by
  let I := Unit ⊕ ((Unit ⊕ ι) ⊕ κ)
  let u : I → Scalar := Sum.elim (fun _ => a.scalar)
    (Sum.elim (Sum.elim (fun _ => p.scalar) (fun i => (b i).scalar)) (fun i => (w i).scalar))
  let β := intrinsicJointBorel joins joinLUB u
  let γ := supportEvaluation a β
  let A : (I → ℝ) → ℝ := Function.eval (.inl ())
  let Q : (I → ℝ) → ℝ := Function.eval (.inr (.inl (.inl ())))
  let B (i : ι) : (I → ℝ) → ℝ := Function.eval (.inr (.inl (.inr i)))
  let W (i : κ) : (I → ℝ) → ℝ := Function.eval (.inr (.inr i))
  have hA : Measurable A := measurable_pi_apply _
  have hQ : Measurable Q := measurable_pi_apply _
  have hB (i : ι) : Measurable (B i) := measurable_pi_apply _
  have hW (i : κ) : Measurable (W i) := measurable_pi_apply _
  have eA : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u (.inl ())
  have eQ : (coordinateScalar β joinLUB Q hQ).toRational = p.scalar := jointCoordinate_eq u (.inr (.inl (.inl ())))
  have eB (i : ι) : (coordinateScalar β joinLUB (B i) (hB i)).toRational = (b i).scalar :=
    jointCoordinate_eq u (.inr (.inl (.inr i)))
  have eW (i : κ) : (coordinateScalar β joinLUB (W i) (hW i)).toRational = (w i).scalar :=
    jointCoordinate_eq u (.inr (.inr i))
  have erQ : (coordinateScalar γ joinLUB Q hQ).toRational = P := by
    rw [← supportEvaluation_scalar, eQ]
    rfl
  let BR (i : ι) (x : I → ℝ) := B i x / A x
  let WR (i : κ) (x : I → ℝ) := W i x / A x
  have hBR (i : ι) : Measurable (BR i) := (hB i).div hA
  have hWR (i : κ) : Measurable (WR i) := (hW i).div hA
  have erB (i : ι) : (coordinateScalar γ joinLUB (BR i) (hBR i)).toRational = supportRatio a (b i) :=
    (supportRatio_coordinate a β A (B i) hA (hB i) (b i) eA (eB i)).symm
  have erW (i : κ) : (coordinateScalar γ joinLUB (WR i) (hWR i)).toRational = supportRatio a (w i) :=
    (supportRatio_coordinate a β A (W i) hA (hW i) (w i) eA (eW i)).symm
  have e₀ : (coordinateScalar β joinLUB (fun _ => (0 : ℝ)) measurable_const).toRational = (0 : X).scalar :=
    (booleanScalarConst_coordinate joins joinLUB β 0).symm.trans scalar_zero.symm
  let ρ (d : C) := coordinateEventDistribution β μ d
  let F (x : I → ℝ) := L (fun i => W i x) (Q x) (fun i => B i x)
  let FR (x : I → ℝ) := L (fun i => WR i x) (Q x) (fun i => BR i x)
  let F₀ (x : I → ℝ) := L (fun _ => 0) (Q x) (fun i => B i x)
  have hFR : Measurable FR := by
    change Measurable ((packTest(L)) ∘ (fun x => (fun i => Sum.elim (fun _ => Q x) (fun j => BR j x) i,
      fun i => WR i x)))
    apply hL.comp
    refine (measurable_pi_iff.mpr fun i => ?_).prodMk (measurable_pi_iff.mpr hWR)
    cases i with
    | inl _ => exact hQ
    | inr j => exact hBR j
  have hF : tupleBorelEventIntegral μ p.scalar (fun i => (b i).scalar) (fun i => (w i).scalar) L hL c =
      ∫⁻ x, ENNReal.ofReal (F x) ∂ρ c := by
    simpa only [eQ, eB, eW] using tupleBorelEventIntegral_coordinate μ β Q B W hQ hB hW L hL c
  have hR : tupleBorelEventIntegral ν P (fun i => supportRatio a (b i)) (fun i => supportRatio a (w i)) L hL
      onSupport(c) = ∫⁻ x, ENNReal.ofReal (FR x) ∂coordinateEventDistribution γ ν onSupport(c) := by
    simpa only [erQ, erB, erW] using
      tupleBorelEventIntegral_coordinate ν γ Q BR WR hQ hBR hWR L hL onSupport(c)
  have h₀ : tupleBorelEventIntegral μ p.scalar (fun i => (b i).scalar) (fun _ => (0 : X).scalar) L hL
      (c ⊓ eᶜ) = ∫⁻ x, ENNReal.ofReal (F₀ x) ∂ρ (c ⊓ eᶜ) := by
    simpa only [eQ, eB, e₀] using
      tupleBorelEventIntegral_coordinate μ β Q B (fun _ : κ => fun _ => (0 : ℝ)) hQ hB
        (fun _ => measurable_const) L hL (c ⊓ eᶜ)
  let E : Set (I → ℝ) := {x | A x ≠ 0}
  have hE : MeasurableSet E := hA (measurableSet_singleton 0).compl
  have eE : β.value E hE = e := by
    rw [← eA, booleanScalarSupport_coordinate]
  have hsplit : (∫⁻ x, ENNReal.ofReal (F x) ∂ρ c) =
      (∫⁻ x, ENNReal.ofReal (F x) ∂ρ (c ⊓ e)) + ∫⁻ x, ENNReal.ofReal (F x) ∂ρ (c ⊓ eᶜ) := by
    have h := (lintegral_add_compl (μ := ρ c) (fun x => ENNReal.ofReal (F x)) hE).symm
    change _ = (∫⁻ x, ENNReal.ofReal (F x) ∂(ρ c).restrict E) +
      ∫⁻ x, ENNReal.ofReal (F x) ∂(ρ c).restrict Eᶜ at h
    rwa [show ρ c = coordinateEventDistribution β μ c from rfl,
      coordinateEventDistribution_restrict μ β c hE, coordinateEventDistribution_restrict μ β c hE.compl,
      β.map_compl E hE, eE] at h
  have hzero (i : κ) : ∀ᵐ x ∂ρ (c ⊓ eᶜ), W i x = 0 := by
    have he := booleanScalarSupport_coordinate joins joinLUB β (W i) (hW i)
    change σ (coordinateScalar β joinLUB (W i) (hW i)).toRational =
      β.value ((W i) ⁻¹' {0})ᶜ ((hW i (measurableSet_singleton 0)).compl) at he
    rw [eW, β.map_compl] at he
    have hs : (β.value ((W i) ⁻¹' {0}) (hW i (measurableSet_singleton 0))) = (σ (w i).scalar)ᶜ := by
      rw [he, compl_compl]
    apply ae_mem_coordinateEventDistribution β μ (hW i (measurableSet_singleton 0))
    rw [hs]
    exact inf_le_right.trans (compl_le_compl ((mem_principalBand_iff_support_le a (w i)).mp (hw i)))
  have hoff : (∫⁻ x, ENNReal.ofReal (F x) ∂ρ (c ⊓ eᶜ)) =
      ∫⁻ x, ENNReal.ofReal (F₀ x) ∂ρ (c ⊓ eᶜ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr hzero] with x hx
    change ENNReal.ofReal (L (fun i => W i x) (Q x) (fun i => B i x)) = _
    rw [show (fun i => W i x) = (fun _ => 0) from funext hx]
  let G (x : I → ℝ) := |A x| ^ max 1 (Q x)
  have hG : Measurable G := hA.abs.pow (measurable_const.max hQ)
  have eG : (coordinateScalar β joinLUB G hG).toRational = booleanNakanoPower joins joinLUB a.scalar p.scalar := by
    rw [← booleanNakanoPower_coordinate joins joinLUB β A Q hA hQ, eA, eQ]
  have hqRange {S : Set ℝ} (hS : MeasurableSet S)
      (hs : (booleanScalarEvaluation joins joinLUB p.scalar).value S hS = ⊤) :
      ∀ᵐ x ∂ρ (c ⊓ e), Q x ∈ S := by
    have he : (β.comap Q hQ).value S hS = ⊤ := by
      rwa [← booleanScalarEvaluation_coordinate, eQ]
    exact ae_mem_coordinateEventDistribution β μ (hQ hS) (show c ⊓ e ≤ β.value (Q ⁻¹' S) _ from he.ge.trans' le_top)
  have ha₀ : ∀ᵐ x ∂ρ (c ⊓ e), (0 : ℝ) ≤ A x := by
    apply coordinateEventDistribution_ae_le β μ (c ⊓ e) measurable_const hA
    rw [e₀, eA]
    exact scalar_le_iff.mpr ha
  have hon : (∫⁻ x, ENNReal.ofReal (F x) ∂ρ (c ⊓ e)) =
      ∫⁻ x, ENNReal.ofReal (FR x) ∂coordinateEventDistribution γ ν onSupport(c) := by
    rw [supportEventLaw_withDensity a β onSupport(c) G hG eG,
      lintegral_withDensity_eq_lintegral_mul _ hG.ennreal_ofReal hFR.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [ae_mem_coordinateEventDistribution β μ hE (inf_le_right.trans eE.ge),
      ha₀, hqRange hD hp, hqRange measurableSet_Icc p.full] with x hxA hx₀ hxD hxP
    have hxpos : 0 < A x := lt_of_le_of_ne hx₀ (Ne.symm hxA)
    have ez : A x • (fun i => WR i x) = (fun i => W i x) := by
      funext i
      exact mul_div_cancel₀ _ hxA
    have ey : A x • (fun i => BR i x) = (fun i => B i x) := by
      funext i
      exact mul_div_cancel₀ _ hxA
    have h := hhom (fun i => WR i x) (Q x) (fun i => BR i x) (A x) hxD hxpos
    rw [ez, ey] at h
    change ENNReal.ofReal (L (fun i => W i x) (Q x) (fun i => B i x)) =
      ENNReal.ofReal (G x) * ENNReal.ofReal (FR x)
    rw [h, ENNReal.ofReal_mul (Real.rpow_nonneg hx₀ _)]
    simp only [G, FR, abs_of_nonneg hx₀, max_eq_right (p.one_le_lower.trans hxP.1)]
  rw [hF, hR, h₀, hsplit, hon, hoff]

/-- The conditional law determines the weighted integral on the trace of
each global conditioning event, with the exponent and parameter ratios fixed. -/
theorem tupleBorelEventIntegral_on_trace_eq_of_sameConditionalLaw
    (S : Set X) {D : Set ℝ} (hD : MeasurableSet D) (he : e ≤ parameterSupport S)
    (htrace : supportRatioAlgebra S a = restrictBooleanSubalgebra he (parameterRatioAlgebra S hD))
    (b : ι → X) (hb : ∀ i, b i ∈ S) (w w' : κ → X)
    (h : SameBooleanConditionalLaw (fun i => supportRatio a (w i)) ν (conditionalScaleSupportMeasure_finite a)
      (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a) (fun i => supportRatio a (w' i)))
    (L : Test) (hL : Measurable (packTest(L))) (c : Iic (parameterSupport S))
    (hc : c ∈ parameterRatioAlgebra S hD) :
    tupleBorelEventIntegral ν P (fun i => supportRatio a (b i)) (fun i => supportRatio a (w i)) L hL
        onSupport(c.1) =
      tupleBorelEventIntegral ν P (fun i => supportRatio a (b i)) (fun i => supportRatio a (w' i)) L hL
        onSupport(c.1) := by
  have hc' : onSupport(c.1) ∈ supportRatioAlgebra S a := by
    rw [htrace]
    exact ⟨c, hc, Subtype.ext (inf_comm _ _)⟩
  let fixed : Unit ⊕ ι → IntrinsicRationalScalar (Iic e) ⊥ ⊤ :=
    Sum.elim (fun _ => P) (fun i => supportRatio a (b i))
  have hfixed (i : Unit ⊕ ι) (r : ℚ) : (fixed i).cut r ∈ supportRatioAlgebra S a := by
    cases i with
    | inl _ => exact subset_booleanSigmaClosure (Or.inl (mem_range_self r))
    | inr i => exact subset_booleanSigmaClosure (Or.inr ⟨b i, hb i, r, rfl⟩)
  exact booleanPositiveEventIntegral_eq_of_sameConditionalLaw ν (conditionalScaleSupportMeasure_finite a)
    (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a)
    fixed (fun i => supportRatio a (w i)) (fun i => supportRatio a (w' i)) hfixed h (packTest(L)) hL _ hc'

end BooleanNakanoSpace
end
end NakanoLattices
