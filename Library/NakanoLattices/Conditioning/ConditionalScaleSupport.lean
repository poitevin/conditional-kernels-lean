import NakanoFoundations.CompleteSubalgebra
import NakanoLattices.Conditioning.ConditionalScale
import NakanoLattices.MeasureAlgebras.BooleanScalarRestriction
import NakanoLattices.MeasureAlgebras.BooleanNakanoEventPieces
import NakanoLattices.Stability.TupleNormalization

/-! Conditional scales on the original weighted support of a Nakano vector. -/

namespace NakanoLattices.BooleanNakanoSpace

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "unary" => booleanScalarEvaluation joinSeq joinLUB

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}
  (x : BooleanNakanoSpace μ p)

local notation "e" => booleanScalarSupport joinSeq joinLUB x.scalar

local instance : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

/-- The original support weight with the inherited complete Boolean operations. -/
def conditionalScaleSupportMeasure : BooleanSigmaMeasureData (Iic e) joinSeq where
  mass := (weightOn x le_rfl).mass
  mass_eq_zero_iff := (weightOn x le_rfl).mass_eq_zero_iff
  mass_disjointSup := by
    intro f hf
    have hjoin : (⨆ n, f n) = principalIdealCountableSup joinSeq joinLUB e f :=
      isLUB_iSup.unique (principalIdealCountableSup_isLUB joinSeq joinLUB e f)
    rw [hjoin]
    exact (weightOn x le_rfl).mass_disjointSup f hf

theorem conditionalScaleSupportMeasure_finite : (conditionalScaleSupportMeasure x).mass ⊤ ≠ ∞ :=
  (weightOn_mass_support x).trans_lt x.finite_modular |>.ne

/-- Restrict the exponent to the support by intersecting its original cuts. -/
def conditionalScaleSupportExponent : IntrinsicRationalScalar (Iic e) ⊥ ⊤ :=
  booleanScalarRestrict e p.scalar

theorem conditionalScaleSupportExponent_full_of_full {K : Set ℝ} (hK : MeasurableSet K)
    (hfull : (unary p.scalar).value K hK = ⊤) :
    (unary (conditionalScaleSupportExponent x)).value K hK = ⊤ := by
  apply Subtype.ext
  change ((unary (booleanScalarRestrict e p.scalar)).value K hK : C) = e
  rw [booleanScalarEvaluation_restrict_value joinSeq joinLUB e p.scalar joinSeq joinLUB hK,
    hfull, inf_top_eq]

theorem conditionalScaleSupportExponent_full :
    (unary (conditionalScaleSupportExponent x)).value (Icc p.lower p.upper) measurableSet_Icc = ⊤ :=
  conditionalScaleSupportExponent_full_of_full x measurableSet_Icc p.full

set_option maxHeartbeats 800000 in
/-- The scaled modular of a component is the integral of the scale
function against its weighted exponent law on the original support. -/
theorem cutModular_smul_eventProjection_eq_lintegral (c : Iic e) (t : ℝ) (ht : 0 < t) :
    cutModular (t • eventProjection c.1 x) =
      ∫⁻ q, ENNReal.ofReal (t ^ q) ∂coordinateEventDistribution
        (unary (conditionalScaleSupportExponent x)) (conditionalScaleSupportMeasure x) c := by
  let u : Fin 2 → Scalar := ![x.scalar, p.scalar]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let P : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hP : Measurable P := measurable_pi_apply 1
  have hx : (coordinateScalar β joinLUB A hA).toRational = x.scalar := jointCoordinate_eq u 0
  have hp : (coordinateScalar β joinLUB P hP).toRational = p.scalar := jointCoordinate_eq u 1
  have heval : unary p.scalar = β.comap P hP := by
    rw [← hp]
    exact booleanScalarEvaluation_coordinate β P hP
  let W (z : Fin 2 → ℝ) := |A z| ^ max 1 (P z)
  have hW : Measurable W := hA.abs.pow (measurable_const.max hP)
  have hw : booleanNakanoPower joinSeq joinLUB x.scalar p.scalar =
      (coordinateScalar β joinLUB W hW).toRational := by
    rw [← hx, ← hp, booleanNakanoPower_coordinate]
  let Wt (z : Fin 2 → ℝ) := |t * A z| ^ max 1 (P z)
  have hWt : Measurable Wt := (hA.const_mul t).abs.pow (measurable_const.max hP)
  have hwt : booleanNakanoPower joinSeq joinLUB (t • x).scalar p.scalar =
      (coordinateScalar β joinLUB Wt hWt).toRational := by
    rw [scalar_smul, ← hx, ← hp, booleanScalarSmul_coordinate, booleanNakanoPower_coordinate]
  let ρ := coordinateEventDistribution β μ c.1
  let ρW := ρ.withDensity (fun z => ENNReal.ofReal (W z))
  have hpfull : β.value (P ⁻¹' Icc p.lower p.upper) (hP measurableSet_Icc) = ⊤ := by
    change (β.comap P hP).value (Icc p.lower p.upper) measurableSet_Icc = ⊤
    rw [← heval]
    exact p.full
  have hp₁ : ∀ᵐ z ∂ρ, 1 ≤ P z :=
    (ae_mem_coordinateEventDistribution β μ (hP measurableSet_Icc)
      (show c.1 ≤ _ by rw [hpfull]; exact le_top)).mono
      (fun _ hz => p.one_le_lower.trans hz.1)
  have hlaw : coordinateEventDistribution (unary (conditionalScaleSupportExponent x))
      (conditionalScaleSupportMeasure x) c = Measure.map P ρW := by
    ext D hD
    rw [coordinateEventDistribution_apply _ _ c hD, Measure.map_apply hP hD, withDensity_apply _ (hP hD)]
    have hr := booleanScalarEvaluation_restrict_value joinSeq joinLUB e p.scalar joinSeq joinLUB hD
    change ((unary (conditionalScaleSupportExponent x)).value D hD : C) =
      e ⊓ (unary p.scalar).value D hD at hr
    change booleanWeightedEventMass joinSeq joinLUB μ
      (booleanNakanoPower joinSeq joinLUB x.scalar p.scalar)
      (c.1 ⊓ ((unary (conditionalScaleSupportExponent x)).value D hD : C)) = _
    have hce : c.1 ⊓ e = c.1 := inf_eq_left.mpr c.2
    rw [hr, ← inf_assoc, hce, heval, hw]
    change booleanWeightedEventMass joinSeq joinLUB μ (coordinateScalar β joinLUB W hW).toRational
      (c.1 ⊓ β.value (P ⁻¹' D) (hP hD)) = _
    rw [booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate, ← coordinateEventDistribution_restrict μ β c.1 (hP hD)]
  have htMeas : Measurable (fun q : ℝ => ENNReal.ofReal (t ^ q)) :=
    (Real.continuous_const_rpow ht.ne').measurable.ennreal_ofReal
  rw [← eventProjection_smul, modular_eventProjection, hwt, booleanWeightedEventMass,
    booleanPositiveIntegral_on_coordinate, hlaw, lintegral_map htMeas hP]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul ρ hW.ennreal_ofReal (htMeas.comp hP)).symm
  apply lintegral_congr_ae
  filter_upwards [hp₁] with z hz
  change ENNReal.ofReal (Wt z) = ENNReal.ofReal (W z) * ENNReal.ofReal (t ^ P z)
  rw [← ENNReal.ofReal_mul (show 0 ≤ W z from Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1
  change |t * A z| ^ max 1 (P z) = |A z| ^ max 1 (P z) * t ^ P z
  rw [abs_mul, abs_of_pos ht, max_eq_right hz, Real.mul_rpow ht.le (abs_nonneg _), mul_comm]

variable (H : BooleanSubalgebra (Iic (booleanScalarSupport (fun a : ℕ → C => ⨆ n, a n)
  (fun _ => isLUB_iSup) x.scalar)))

/-- The support-event formula of §6.3. Both integrals use the actual
weighted relative algebra and the original restricted exponent. -/
theorem modular_smul_eventProjection_eq_conditionalScaleIntegral
    (hH : IsCountableSupClosed joinSeq H) {K : Set ℝ} (hK : IsCompact K)
    (hfull : (unary (conditionalScaleSupportExponent x)).value K hK.measurableSet = ⊤)
    (c : Iic e) (hc : c ∈ H) (t : ℝ) (ht : 0 < t) :
    let ν := conditionalScaleSupportMeasure x
    let P := conditionalScaleSupportExponent x
    let U := booleanConditionalScale P ν (conditionalScaleSupportMeasure_finite x) H hH hK
      hfull t ht
    (cutModular (t • eventProjection c.1 x)).toReal =
      booleanSignedEventIntegral ν (booleanScalarConstRpow P t ht) c ∧
      booleanSignedEventIntegral ν (booleanScalarConstRpow P t ht) c =
        booleanSignedEventIntegral ν U c := by
  intro ν P U
  have hν := conditionalScaleSupportMeasure_finite x
  have hnonneg : 0 ≤ booleanSignedEventIntegral ν (booleanScalarConstRpow P t ht) c := by
    rw [booleanScalarConstRpow_eventIntegral P ν hν hK hfull t ht c]
    exact integral_nonneg fun _ => Real.rpow_nonneg ht.le _
  constructor
  · rw [cutModular_smul_eventProjection_eq_lintegral x c t ht,
      ← ofReal_booleanScalarConstRpow_eventIntegral P ν hν hK hfull t ht c,
      ENNReal.toReal_ofReal hnonneg]
  · exact (booleanConditionalScale_eventIntegral P ν hν H hH hK hfull t ht c hc).symm

set_option maxHeartbeats 800000 in
/-- The exponent law of the whole support with its weight is the original
exponent distribution of the anchor from Chapter 2. -/
theorem compactExponentEventDistribution_support_top {K : Set ℝ} (hK : MeasurableSet K)
    (hfull : (unary (conditionalScaleSupportExponent x)).value K hK = ⊤) :
    compactExponentEventDistribution (conditionalScaleSupportExponent x)
      (conditionalScaleSupportMeasure x) hK hfull ⊤ =
        booleanExponentDistribution joinSeq joinLUB μ x.scalar p.scalar K := by
  let u : Fin 2 → Scalar := ![x.scalar, p.scalar]
  let β := intrinsicJointBorel joinSeq joinLUB u
  let w := booleanNakanoPower joinSeq joinLUB x.scalar p.scalar
  let P : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hP : Measurable P := measurable_pi_apply 1
  have hp : (coordinateScalar β joinLUB P hP).toRational = p.scalar := jointCoordinate_eq u 1
  have heval : unary p.scalar = β.comap P hP := by
    rw [← hp]
    exact booleanScalarEvaluation_coordinate β P hP
  have hdrop (b : C) : booleanWeightedEventMass joinSeq joinLUB μ w (e ⊓ b) =
      booleanWeightedEventMass joinSeq joinLUB μ w b := by
    rw [booleanWeightedEventMass_eq_lintegral, booleanWeightedEventMass_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    let f := booleanScalarReal joinSeq joinLUB w
    have hzero : f.cut 0 = e := by
      rw [show f.cut 0 = w.cut 0 by simpa using booleanScalarReal_rat joinSeq joinLUB w 0]
      exact booleanNakanoPower_cut_zero joinSeq joinLUB x.scalar p.scalar
    have hrange : f.cut r ≤ e := hzero ▸ f.antitone_cut (mem_Ioi.mp hr).le
    exact congrArg μ.mass (by
      change (e ⊓ b) ⊓ f.cut r = b ⊓ f.cut r
      rw [inf_comm e b, inf_assoc, inf_eq_right.mpr hrange])
  ext D hD
  let T := (Subtype.val : K → ℝ) '' D
  have hT : MeasurableSet T := (MeasurableEmbedding.subtype_coe hK).measurableSet_image' hD
  rw [compactExponentEventDistribution, coordinateEventDistribution_apply _ _ ⊤ hD, top_inf_eq,
    booleanExponentDistribution_apply_eq_lintegral joinSeq joinLUB μ _ _ hK hD]
  change booleanWeightedEventMass joinSeq joinLUB μ w
    ((unary (conditionalScaleSupportExponent x)).value T hT : C) = _
  have hr := booleanScalarEvaluation_restrict_value joinSeq joinLUB e p.scalar joinSeq joinLUB hT
  change ((unary (conditionalScaleSupportExponent x)).value T hT : C) =
    e ⊓ (unary p.scalar).value T hT at hr
  rw [hr, hdrop, heval]
  change booleanWeightedEventMass joinSeq joinLUB μ
    (coordinateScalar β joinLUB intrinsicVariablePowerGate continuous_intrinsicVariablePowerGate.measurable).toRational
      (β.value (P ⁻¹' T) (hP hT)) = _
  rw [booleanWeightedEventMass, booleanPositiveIntegral_on_coordinate]
  have hre := coordinateEventDistribution_restrict μ β ⊤ (hP hT)
  have htop : coordinateEventDistribution β μ ⊤ = coordinateDistribution β joinLUB μ :=
    sigmaCoordinateEventDistribution_top joinLUB β μ
  rw [top_inf_eq, htop] at hre
  exact congrArg (fun ρ : Measure (Fin 2 → ℝ) => ∫⁻ z, ENNReal.ofReal (intrinsicVariablePowerGate z) ∂ρ)
    hre.symm

/-- On the trivially conditioned support, the scale is the power integral
of the anchor's exponent law divided by the anchor modular. -/
theorem conditionalScaleSupport_trivial (hx : x ≠ 0) {K : Set ℝ} (hK : IsCompact K)
    (hfull : (unary (conditionalScaleSupportExponent x)).value K hK.measurableSet = ⊤)
    (t : ℝ) (ht : 0 < t) :
    booleanConditionalScale (conditionalScaleSupportExponent x) (conditionalScaleSupportMeasure x)
        (conditionalScaleSupportMeasure_finite x) ⊥ isCountableSupClosed_trivial hK hfull t ht =
      booleanScalarConst joinSeq joinLUB
        ((∫ q : K, t ^ (q : ℝ) ∂booleanExponentDistribution joinSeq joinLUB μ x.scalar p.scalar K) /
          (cutModular x).toReal) := by
  have hm : (conditionalScaleSupportMeasure x).mass ⊤ = cutModular x := weightOn_mass_support x
  have hp : (conditionalScaleSupportMeasure x).mass ⊤ ≠ 0 := by
    intro h
    apply hx
    apply ext
    exact (booleanNakanoModular_eq_zero_iff joinSeq joinLUB μ p.scalar p.one_le_lower p.full x.scalar).mp
      (hm.symm.trans h)
  rw [booleanConditionalScale_trivial _ _ _ hp,
    compactExponentEventDistribution_support_top x hK.measurableSet hfull, hm]

end
end NakanoLattices.BooleanNakanoSpace
