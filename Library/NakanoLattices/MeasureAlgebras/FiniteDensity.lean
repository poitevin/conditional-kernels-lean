import NakanoLattices.MeasureAlgebras.AbstractPrincipalBands
import NakanoLattices.MeasureAlgebras.Intrinsic
import NakanoLattices.MeasureAlgebras.PowerLimits
import ConditionalKernelsNondividing.AnchorAmbientEvents
import ConditionalKernelsNondividing.IntrinsicEssentialRange
import ConditionalKernelsNondividing.IntrinsicSignedIntegral
import ConditionalKernelsNondividing.SigmaBooleanSubalgebras

/-! Finite-density normalization on the original relative Boolean algebra. -/

namespace NakanoLattices.BooleanNakanoData

open ConditionalKernelsNondividing Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {K : CompactNakanoRange} (B : BooleanNakanoData K) (a : B.Space)

local notation "μ" => B.stoneMeasure
local notation "e" => B.eventIso
local notation "R" => B.scalarIso
local notation "E" => B.linearIsometryEquiv
local notation "P" => B.representedExponent
local notation "supp[" f "]" =>
  intrinsicSupportEvent B.countableSup B.isLUB_countableSup B.measure f.1

/-- The weight of the anchor on the ambient Stone space. -/
abbrev anchorWeight : Measure (BooleanStonePoint B.Events) :=
  anchorMeasure μ P (E a).1

local notation "ν" => anchorWeight B a

theorem anchorWeight_finite : IsFiniteMeasure ν :=
  isFiniteMeasure_anchorMeasure
    (show Nakano.Analysis.modular μ P (E a).1 < ∞ from (E a).property)

/-- The original relative Boolean algebra below the support of the anchor. -/
abbrev AnchorEvents := Iic supp[a]

local instance anchorEventsBoolean : BooleanAlgebra (B.AnchorEvents a) :=
  principalIdealBooleanAlgebra supp[a]

/-- The relative join uses the original ambient countable join. -/
abbrev anchorCountableSup : (ℕ → B.AnchorEvents a) → B.AnchorEvents a :=
  principalIdealCountableSup B.countableSup B.isLUB_countableSup supp[a]

private theorem anchorCountableSup_isLUB (f : ℕ → B.AnchorEvents a) :
    IsLUB (range f) (B.anchorCountableSup a f) :=
  principalIdealCountableSup_isLUB B.countableSup B.isLUB_countableSup supp[a] f

variable (ha : 0 ≤ a)

include ha in
theorem anchor_rep_nonneg : 0 ≤ E a := by
  have h : E 0 ≤ E a := (B.orderIso).monotone ha
  rwa [map_zero (E)] at h

include ha in
private theorem anchorAmbientSupport_eq : e supp[a] = anchorAmbientSupport (E a) := by
  rw [intrinsicSupportEvent_rep, anchorAmbientSupport]
  apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
  have h := AEEqFun.coeFn_le.mpr (show (0 : BooleanStonePoint B.Events →ₘ[μ] ℝ) ≤
    (E a).1 from B.anchor_rep_nonneg a ha)
  filter_upwards [h, AEEqFun.coeFn_zero (β := ℝ)] with x hx hzero
  change (R a.1 x ≠ 0) = (0 < (E a).1 x)
  have hn : 0 ≤ (E a).1 x := by simpa only [hzero, Pi.zero_apply] using hx
  exact propext ⟨fun hne => lt_of_le_of_ne hn hne.symm, fun hpos => hpos.ne'⟩

private def relativeAmbientIso : B.AnchorEvents a ≃o Iic (anchorAmbientSupport (E a)) where
  toFun b := ⟨e b.1, (B.anchorAmbientSupport_eq a ha) ▸ (e).monotone b.2⟩
  invFun b := ⟨(e).symm b.1, by
    apply (e).le_iff_le.mp
    rw [(e).apply_symm_apply, B.anchorAmbientSupport_eq a ha]
    exact b.2⟩
  left_inv b := Subtype.ext ((e).symm_apply_apply b.1)
  right_inv b := Subtype.ext ((e).apply_symm_apply b.1)
  map_rel_iff' := (e).le_iff_le

/-- The weighted measurable events represent exactly the original relative events. -/
def weightedEventIso : B.AnchorEvents a ≃o MeasureAlgebra ν :=
  (B.relativeAmbientIso a ha).trans (anchorAmbientBandOrderIso (E a) (B.anchor_rep_nonneg a ha)).symm

local notation "d" => B.weightedEventIso a ha

theorem weightedEventIso_bot :
    d ⊥ = MeasureAlgebra.ofSet ν ∅ MeasurableSet.empty := by
  letI := B.anchorWeight_finite a
  exact (d).map_bot.trans (MeasureAlgebra.ofSet_empty ν).symm

theorem weightedEventIso_top :
    d ⊤ = MeasureAlgebra.ofSet ν univ MeasurableSet.univ := by
  letI := B.anchorWeight_finite a
  exact (d).map_top.trans (MeasureAlgebra.ofSet_univ ν).symm

/-- A represented original event restricts to the same set in the anchor weight. -/
theorem weightedEvent_ofSet (s : Set (BooleanStonePoint B.Events)) (hs : MeasurableSet s) :
    d ⟨(e).symm (MeasureAlgebra.ofSet μ s hs) ⊓ supp[a], inf_le_right⟩ =
      MeasureAlgebra.ofSet ν s hs := by
  let J := anchorAmbientBandOrderIso (E a) (B.anchor_rep_nonneg a ha)
  apply J.injective
  apply Subtype.ext
  change (J (J.symm _)).1 = anchorAmbientEventClass (E a) (MeasureAlgebra.ofSet ν s hs)
  rw [J.apply_symm_apply, anchorAmbientEventClass_ofSet]
  let t := {x | 0 < (E a).1 x}
  have ht : MeasurableSet t := measurableSet_lt measurable_const (E a).1.measurable
  let b := (e).symm (MeasureAlgebra.ofSet μ s hs) ⊓ supp[a]
  have hAnchor : e supp[a] = MeasureAlgebra.ofSet μ t ht := B.anchorAmbientSupport_eq a ha
  change e b = MeasureAlgebra.ofSet μ (s ∩ t) (hs.inter ht)
  apply le_antisymm
  · let u := MeasureAlgebra.representative μ (e b)
    have h₁ : e b ≤ MeasureAlgebra.ofSet μ s hs := by
      simpa only [(e).apply_symm_apply] using (e).monotone (inf_le_left :
        b ≤ (e).symm (MeasureAlgebra.ofSet μ s hs))
    have h₂ : e b ≤ MeasureAlgebra.ofSet μ t ht :=
      hAnchor ▸ (e).monotone (inf_le_right : b ≤ supp[a])
    have h₁' := (MeasureAlgebra.ofSet_le_iff μ u.2 hs).mp
      ((MeasureAlgebra.ofSet_representative μ (e b)).trans_le h₁)
    have h₂' := (MeasureAlgebra.ofSet_le_iff μ u.2 ht).mp
      ((MeasureAlgebra.ofSet_representative μ (e b)).trans_le h₂)
    rw [← MeasureAlgebra.ofSet_representative μ (e b), MeasureAlgebra.ofSet_le_iff]
    exact h₁'.mp (h₂'.mono fun _ h₂ h₁ hx => ⟨h₁ hx, h₂ hx⟩)
  · apply (e).symm.le_iff_le.mp
    rw [(e).symm_apply_apply]
    apply le_inf
    · exact (e).symm.monotone ((MeasureAlgebra.ofSet_le_iff μ (hs.inter ht) hs).mpr
        (Eventually.of_forall fun _ h => h.1))
    · rw [← (e).symm_apply_apply supp[a], hAnchor]
      exact (e).symm.monotone ((MeasureAlgebra.ofSet_le_iff μ (hs.inter ht) ht).mpr
        (Eventually.of_forall fun _ h => h.2))

/-- A representative in the ambient measure also represents the relative event for the weight. -/
theorem weightedEventIso_representative (b : B.AnchorEvents a) :
    d b = MeasureAlgebra.ofSet ν (MeasureAlgebra.representative μ (e b.1)).1
      (MeasureAlgebra.representative μ (e b.1)).2 := by
  let s := MeasureAlgebra.representative μ (e b.1)
  have ht := B.weightedEvent_ofSet a ha s.1 s.2
  have hrel : (⟨(e).symm (MeasureAlgebra.ofSet μ s.1 s.2) ⊓ supp[a], inf_le_right⟩ :
      B.AnchorEvents a) = b := by
    apply Subtype.ext
    change (e).symm (MeasureAlgebra.ofSet μ s.1 s.2) ⊓ supp[a] = b.1
    rw [MeasureAlgebra.ofSet_representative, (e).symm_apply_apply, inf_eq_left.mpr b.2]
  exact (congrArg (fun c : B.AnchorEvents a => d c) hrel.symm).trans ht

/-- The finite weighted mass on the original relative Boolean algebra. -/
def weightedMeasureData : BooleanSigmaMeasureData (B.AnchorEvents a) (B.anchorCountableSup a) := by
  letI := B.anchorWeight_finite a
  refine
    { mass := fun b => MeasureAlgebra.mass ν (d b)
      mass_eq_zero_iff := fun b => ?_
      mass_disjointSup := fun f hf => ?_ }
  · rw [MeasureAlgebra.mass_eq_zero_iff, ← (d).map_bot, (d).injective.eq_iff]
  · have h := (d).isLUB_image'.mpr (B.anchorCountableSup_isLUB a f)
    rw [← range_comp] at h
    rw [h.unique isLUB_iSup]
    apply MeasureAlgebra.mass_iSup
    intro i j hij
    rw [disjoint_iff]
    change d (f i) ⊓ d (f j) = ⊥
    rw [← (d).map_inf, disjoint_iff.mp (hf hij), (d).map_bot]

local notation "m" => B.weightedMeasureData a ha

/-- The total relative mass is the original modular of the anchor. -/
theorem weightedMeasure_total : (m).mass ⊤ = B.modular a.1 B.exponent := by
  change MeasureAlgebra.mass ν (d ⊤) = _
  rw [B.weightedEventIso_top, MeasureAlgebra.mass_ofSet, anchorMeasure_univ_eq_modular, B.modular_rep]
  rfl

theorem weightedMeasure_finite : (m).mass ⊤ < ∞ :=
  (B.weightedMeasure_total a ha).trans_lt a.2

/-- The original scalar obtained by keeping the anchor on a Boolean event. -/
def anchorPartScalar (b : B.Events) : B.Scalar :=
  intrinsicScalarMul μ e B.eventIso_bot B.eventIso_top
    (intrinsicScalarIndicator μ e B.eventIso_bot B.eventIso_top b) a.1

/-- The original indicator part is represented by the ambient indicator part. -/
theorem anchorPartScalar_rep (b : B.Events) :
    R (B.anchorPartScalar a b) =
      aeIndicator (MeasureAlgebra.representative μ (e b)).1
        (MeasureAlgebra.representative μ (e b)).2 (E a).1 :=
  intrinsicScalarIndicator_mul_rep μ e B.eventIso_bot B.eventIso_top b a.1

/-- The weighted measure assigns to an event the modular of the corresponding anchor part. -/
theorem weightedMeasure_mass_eq_modular (b : B.AnchorEvents a) :
    (m).mass b = B.modular (B.anchorPartScalar a b.1) B.exponent := by
  let s := MeasureAlgebra.representative μ (e b.1)
  change MeasureAlgebra.mass ν (d b) = _
  rw [B.modular_rep, B.weightedEventIso_representative, B.anchorPartScalar_rep]
  have h := mass_anchorComponent_eq_modular (E a) (MeasureAlgebra.ofSet ν s.1 s.2)
  rw [anchorComponentValue_ofSet, Exponent.Space.coe_indicatorPart] at h
  exact h

local notation "d₀" => B.weightedEventIso_bot a ha
local notation "d₁" => B.weightedEventIso_top a ha
local notation "Rν" => intrinsicScalarRepresentation ν d d₀ d₁

/-- Restriction represents the same scalar under the anchor weight. -/
theorem weightedScalarRestrict_rep (f : B.Scalar) :
    (Rν (intrinsicScalarRestrict supp[a] f) : BooleanStonePoint B.Events → ℝ) =ᵐ[ν] R f := by
  let F : BooleanStonePoint B.Events →ₘ[ν] ℝ :=
    AEEqFun.mk (R f : BooleanStonePoint B.Events → ℝ) (R f).measurable.aestronglyMeasurable
  have hF : (F : BooleanStonePoint B.Events → ℝ) =ᵐ[ν] R f := AEEqFun.coeFn_mk _ _
  have h : intrinsicScalarRestrict supp[a] f = (Rν).symm F := by
    apply IntrinsicRationalScalar.ext
    intro r
    apply (d).injective
    rw [intrinsicScalarRepresentation_cut ν d d₀ d₁ ((Rν).symm F) r, (Rν).apply_symm_apply]
    have hr := intrinsicScalarRepresentation_cut μ e B.eventIso_bot B.eventIso_top f r
    have hl : d ((intrinsicScalarRestrict supp[a] f).cut r) =
        MeasureAlgebra.ofSet ν ((R f : BooleanStonePoint B.Events → ℝ) ⁻¹' Ioi (r : ℝ))
          ((R f).measurable measurableSet_Ioi) := by
      change d ⟨f.cut r ⊓ supp[a], inf_le_right⟩ = _
      rw [← (e).symm_apply_apply (f.cut r), hr]
      exact B.weightedEvent_ofSet a ha _ _
    rw [hl]
    apply (MeasureAlgebra.ofSet_eq_iff ν _ _).mpr
    exact hF.symm.mono fun x hx => congrArg (fun y : ℝ => y ∈ Ioi (r : ℝ)) hx
  rw [h, (Rν).apply_symm_apply]
  exact hF

/-- The restricted exponent is represented by the original exponent almost
everywhere for the anchor-weighted measure. -/
theorem weightedExponent_rep :
    (Rν (intrinsicScalarRestrict supp[a] B.exponent) : BooleanStonePoint B.Events → ℝ) =ᵐ[ν] P :=
  (B.weightedScalarRestrict_rep a ha B.exponent).trans
    ((withDensity_absolutelyContinuous μ _).ae_eq B.exponent_rep)

set_option maxHeartbeats 500000 in
/-- The Nakano data on the original relative algebra, with the weighted mass
and the exponent obtained by intersecting each rational cut with the support. -/
def weightedNakanoData : BooleanNakanoData K := by
  let c := B.anchorCountableSup a
  let hc := B.anchorCountableSup_isLUB a
  let p := intrinsicScalarRestrict supp[a] B.exponent
  refine
    { Events := B.AnchorEvents a
      boolean := anchorEventsBoolean B a
      countableSup := c
      isLUB_countableSup := hc
      measure := m
      exponent := p
      exponent_mem := ?_ }
  have h := intrinsicUnaryBorelEvaluation_independent
    (booleanStoneMeasure c hc m) (booleanStoneEventOrderIso c hc m)
    (booleanStoneEventOrderIso_bot c hc m) (booleanStoneEventOrderIso_top c hc m)
    hc ν d d₀ d₁ p K.compact.isClosed.measurableSet
  refine h.trans ?_
  apply (d).injective
  change d ((d).symm (MeasureAlgebra.ofSet ν _ _)) = d ⊤
  rw [(d).apply_symm_apply, B.weightedEventIso_top, MeasureAlgebra.ofSet_eq_iff]
  filter_upwards [B.weightedExponent_rep a ha] with x hx
  change ((Rν p x) ∈ K.values) = (x ∈ univ)
  rw [hx]
  exact propext ⟨fun _ => mem_univ x, fun _ => B.representedExponent_mem x⟩

local notation "D" => B.weightedNakanoData a ha
local notation "I" => booleanStoneScalarPositiveIntegral

/-- Integrating on the original weighted relative algebra is integration of the
zero extension times the original power of the anchor. Both integrals are extended
nonnegative integrals of positive parts, giving the identity for every nonnegative
scalar, including scalars of infinite integral. -/
theorem weightedPositiveIntegral_eq (w : (D).Scalar) :
    I (D).countableSup (D).isLUB_countableSup (D).measure w =
      I B.countableSup B.isLUB_countableSup B.measure
        (intrinsicScalarMul μ e B.eventIso_bot B.eventIso_top
          (intrinsicScalarZeroExtend supp[a] w)
          (booleanStoneVariablePower B.countableSup B.isLUB_countableSup B.measure a.1 B.exponent)) := by
  let z : B.Scalar := intrinsicScalarZeroExtend supp[a] w
  let q : B.Scalar := booleanStoneVariablePower B.countableSup B.isLUB_countableSup
    B.measure a.1 B.exponent
  have hz : (Rν w : BooleanStonePoint B.Events → ℝ) =ᵐ[ν] R z := by
    simpa only [z, intrinsicScalarRestrict_zeroExtend] using B.weightedScalarRestrict_rep a ha z
  have hweighted : I (D).countableSup (D).isLUB_countableSup (D).measure w =
      ∫⁻ x, ENNReal.ofReal (Rν w x) ∂ν :=
    (congrArg (intrinsicPositiveIntegral (D).measure.mass)
      (intrinsicRealScalar_independent (D).stoneMeasure (D).eventIso (D).eventIso_bot
        (D).eventIso_top ν d d₀ d₁ w)).trans
      (intrinsicPositiveIntegral_eq_lintegral ν d d₀ d₁ _ (fun _ => rfl) w)
  have hambient : I B.countableSup B.isLUB_countableSup B.measure
      (intrinsicScalarMul μ e B.eventIso_bot B.eventIso_top z q) =
      ∫⁻ x, ENNReal.ofReal ((R z * R q) x) ∂μ := by
    have h := intrinsicPositiveIntegral_eq_lintegral μ e B.eventIso_bot B.eventIso_top
      B.measure.mass B.mass_eq (intrinsicScalarMul μ e B.eventIso_bot B.eventIso_top z q)
    rw [intrinsicScalarMul_rep] at h
    exact h
  change _ = I B.countableSup B.isLUB_countableSup B.measure
    (intrinsicScalarMul μ e B.eventIso_bot B.eventIso_top z q)
  rw [hweighted, hambient, lintegral_congr_ae (hz.mono fun _ hx => congrArg ENNReal.ofReal hx)]
  change (∫⁻ x, ENNReal.ofReal (R z x) ∂((μ).withDensity (variablePower P (E a).1))) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ
    (variablePower_measurable (P).measurable_toFun (E a).1.measurable (P).one_le)
    (R z).measurable.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [AEEqFun.coeFn_mul (R z) (R q), B.exponent_rep,
    booleanStoneVariablePower_rep B.countableSup B.isLUB_countableSup B.measure B.exponent a.1]
    with x hmul hp hq
  have hq' : R q x = |(E a).1 x| ^ P x := by
    change R q x = |R a.1 x| ^ max 1 (R B.exponent x) at hq
    simpa only [hp, max_eq_right ((P).one_le x)] using hq
  change variablePower P (E a).1 x * ENNReal.ofReal (R z x) = ENNReal.ofReal ((R z * R q) x)
  rw [hmul, Pi.mul_apply, hq', ENNReal.ofReal_mul' (Real.rpow_nonneg (abs_nonneg _) _),
    variablePower, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ((P).nonneg x), mul_comm]

/-- Restricting to the original support intersects each cut with that support. -/
theorem weightedExponent_cut (r : ℚ) :
    ((D).exponent.cut r).1 = B.exponent.cut r ⊓ supp[a] :=
  rfl

/-- The ratio of the original scalars after restricting both to the anchor support. -/
def anchorRatioScalar (g : B.Space) : (D).Scalar :=
  intrinsicScalarDiv (D).stoneMeasure (D).eventIso (D).eventIso_bot (D).eventIso_top
    (intrinsicScalarRestrict supp[a] g.1) (intrinsicScalarRestrict supp[a] a.1)

/-- In the weighted representation, the restricted ratio is ordinary division. -/
theorem anchorRatioScalar_rep (g : B.Space) :
    (Rν (B.anchorRatioScalar a ha g) : BooleanStonePoint B.Events → ℝ) =ᵐ[ν]
      fun x => R g.1 x / R a.1 x := by
  have h : B.anchorRatioScalar a ha g =
      intrinsicScalarDiv ν d d₀ d₁ (intrinsicScalarRestrict supp[a] g.1)
        (intrinsicScalarRestrict supp[a] a.1) := by
    unfold anchorRatioScalar intrinsicScalarDiv
    exact intrinsicBorelApply_independent (D).stoneMeasure ν (D).eventIso d
      (D).eventIso_bot (D).eventIso_top d₀ d₁ (D).countableSup (D).isLUB_countableSup _ _ _
  rw [h]
  filter_upwards [intrinsicScalarDiv_rep ν d d₀ d₁
    (intrinsicScalarRestrict supp[a] g.1) (intrinsicScalarRestrict supp[a] a.1),
    B.weightedScalarRestrict_rep a ha g.1, B.weightedScalarRestrict_rep a ha a.1]
    with x hdiv hg hx
  exact hdiv.trans (congrArg₂ (· / ·) hg hx)

/-- The ratio can also be computed by dividing the ambient scalars and then
restricting to the original support. -/
theorem anchorRatioScalar_eq_restrict_div (g : B.Space) :
    B.anchorRatioScalar a ha g = intrinsicScalarRestrict supp[a]
      (intrinsicScalarDiv μ e B.eventIso_bot B.eventIso_top g.1 a.1) := by
  apply (Rν).injective
  apply AEEqFun.ext
  have hdiv := intrinsicScalarDiv_rep μ e B.eventIso_bot B.eventIso_top g.1 a.1
  have hdom : ν ≪ μ := withDensity_absolutelyContinuous _ _
  exact (B.anchorRatioScalar_rep a ha g).trans
    ((B.weightedScalarRestrict_rep a ha _).trans (hdom.ae_le hdiv)).symm

private def weightedLinearIso : (D).Space ≃ₗᵢ[ℝ] (P).Space ν := by
  let hmass (b : (D).Events) : (D).measure.mass b = MeasureAlgebra.mass ν (d b) := rfl
  let T := IntrinsicNakanoSpace ν d d₀ d₁ (D).measure.mass (D).exponent
  let Q := intrinsicNakanoSpaceEquiv ν d d₀ d₁ (D).measure.mass hmass (D).exponent P
    (B.weightedExponent_rep a ha)
  letI : NormedAddCommGroup T := Q.normedAddCommGroup
  letI : NormedSpace ℝ T := Q.normedSpace ℝ
  let L : (D).Space ≃ₗᵢ[ℝ] T :=
    intrinsicNakanoChangeLinearIsometryEquiv (D).stoneMeasure ν (D).eventIso d
      (D).eventIso_bot (D).eventIso_top d₀ d₁ (D).measure.mass (D).countableSup
      (D).isLUB_countableSup (D).mass_eq hmass (D).exponent (D).representedExponent P
      (D).exponent_rep (B.weightedExponent_rep a ha)
  let M : T ≃ₗᵢ[ℝ] (P).Space ν :=
    intrinsicNakanoLinearIsometryEquiv ν d d₀ d₁ (D).measure.mass hmass (D).exponent P
      (B.weightedExponent_rep a ha)
  exact L.trans M

local notation "F" => B.weightedLinearIso a ha

private theorem weightedLinearIso_val (f : (D).Space) : (F f).1 = Rν f.1 := rfl

attribute [local irreducible] weightedLinearIso

private def weightedOrderIso : (D).Space ≃o (P).Space ν where
  toEquiv := (F).toEquiv
  map_rel_iff' := by
    intro f g
    change (F f).1 ≤ (F g).1 ↔ f.1 ≤ g.1
    rw [B.weightedLinearIso_val, B.weightedLinearIso_val]
    exact (Rν).le_iff_le

private theorem weightedLinearIso_abs (f : (D).Space) : F |f| = |F f| := by
  change F (f ⊔ -f) = F f ⊔ -(F f)
  have h : F (f ⊔ -f) = F f ⊔ F (-f) := (B.weightedOrderIso a ha).map_sup _ _
  rw [h, map_neg (F)]

private theorem weightedModular_rep (f : (D).Space) :
    (D).modular f.1 (D).exponent = (P).modular ν (F f).1 := by
  rw [B.weightedLinearIso_val]
  let hmass (b : (D).Events) : (D).measure.mass b = MeasureAlgebra.mass ν (d b) := rfl
  exact (intrinsicNakanoModular_independent (D).stoneMeasure ν (D).eventIso d
      (D).eventIso_bot (D).eventIso_top d₀ d₁ (D).measure.mass (D).countableSup
      (D).isLUB_countableSup f.1 (D).exponent).trans
    (intrinsicNakanoModular_eq ν d d₀ d₁ (D).measure.mass hmass (D).exponent P
      (B.weightedExponent_rep a ha) f.1)

private theorem ambientLinearIso_abs (f : B.Space) : E |f| = |E f| := by
  change E (f ⊔ -f) = E f ⊔ -(E f)
  have h : E (f ⊔ -f) = E f ⊔ E (-f) := (B.orderIso).map_sup _ _
  rw [h, map_neg (E)]

private theorem ambientDisjoint_iff (f g : B.Space) :
    LatticeDisjoint (E f) (E g) ↔ LatticeDisjoint f g := by
  change |E f| ⊓ |E g| = 0 ↔ |f| ⊓ |g| = 0
  have h : E (|f| ⊓ |g|) = E |f| ⊓ E |g| := (B.orderIso).map_inf _ _
  rw [← B.ambientLinearIso_abs f, ← B.ambientLinearIso_abs g, ← h, ← map_zero (E),
    (E).injective.eq_iff]

private theorem ambientBand_iff (f : B.Space) :
    E f ∈ principalBand (E a) ↔ f ∈ principalBand a := by
  rw [mem_principalBand_iff, mem_principalBand_iff]
  constructor
  · intro h g hg
    exact (B.ambientDisjoint_iff f g).mp (h (E g) ((B.ambientDisjoint_iff g a).mpr hg))
  · intro h g hg
    obtain ⟨g, rfl⟩ := (E).surjective g
    exact (B.ambientDisjoint_iff f g).mpr (h g ((B.ambientDisjoint_iff g a).mp hg))

/-- The source principal band consists of precisely the vectors supported on the original event. -/
theorem mem_anchorBand_iff (f : B.Space) :
    f ∈ principalClosedBand a ↔ supp[f] ≤ supp[a] := by
  change f ∈ principalBand a ↔ supp[f] ≤ supp[a]
  rw [← B.ambientBand_iff a f, mem_principalBand_iff_ae_vanishes, ← (e).le_iff_le,
    intrinsicSupportEvent_rep, intrinsicSupportEvent_rep, MeasureAlgebra.ofSet_le_iff]
  constructor
  · intro h
    exact h.mono fun _ hzero hne ha₀ => hne (hzero ha₀)
  · intro h
    exact h.mono fun _ hne ha₀ => by
      by_contra hf
      exact hne hf ha₀

local notation "Xₐ" => ClosedBanachSublattice.Space (principalClosedBand a)

private def nativeRatioIsometry : Xₐ ≃ₗᵢ[ℝ] (P).Space ν := by
  let L := (anchorRatioLinear (E a)).comp ((E).toLinearEquiv.toLinearMap.comp
    (principalClosedBand a).inclusion.toLinearIsometry.toLinearMap)
  refine { LinearEquiv.ofBijective L ⟨?_, ?_⟩ with norm_map' := ?_ }
  · intro x y h
    have h' : anchorRatioLinear (E a) (E x.1) = anchorRatioLinear (E a) (E y.1) := h
    apply Subtype.ext
    apply (E).injective
    exact (existsUnique_mem_principalBand_anchorRatio_eq (E a)
      (anchorRatioLinear (E a) (E x.1))).unique
      ⟨(B.ambientBand_iff a x.1).mpr x.2, rfl⟩
      ⟨(B.ambientBand_iff a y.1).mpr y.2, h'.symm⟩
  · intro y
    obtain ⟨z, hz, hr⟩ := exists_mem_principalBand_anchorRatio_eq (E a) y
    have hz' : E ((E).symm z) ∈ principalBand (E a) := by rwa [(E).apply_symm_apply]
    refine ⟨⟨(E).symm z, (B.ambientBand_iff a _).mp hz'⟩, ?_⟩
    change anchorRatioLinear (E a) (E ((E).symm z)) = y
    rwa [(E).apply_symm_apply]
  · intro x
    change ‖anchorRatioLinear (E a) (E x.1)‖ = ‖x.1‖
    exact (norm_anchorRatioLinear_of_mem_principalBand _ _
      ((B.ambientBand_iff a x.1).mpr x.2)).trans ((E).norm_map x.1)

private theorem nativeRatioIsometry_apply (f : Xₐ) :
    B.nativeRatioIsometry a f = anchorRatioLinear (E a) (E f.1) := rfl

attribute [local irreducible] nativeRatioIsometry

/-- Division by the anchor is an onto linear isometry from its original principal
band to the Nakano space of the weighted relative algebra. -/
def ratioIsometry : Xₐ ≃ₗᵢ[ℝ] (D).Space :=
  (B.nativeRatioIsometry a).trans (F).symm

local notation "J" => B.ratioIsometry a ha

private theorem ratioIsometry_rep (f : Xₐ) :
    F (J f) = anchorRatioLinear (E a) (E f.1) := by
  change F ((F).symm (B.nativeRatioIsometry a f)) = _
  rw [(F).apply_symm_apply, B.nativeRatioIsometry_apply]

/-- The ratio isometry is a lattice map. -/
theorem ratioIsometry_map_abs (f : Xₐ) : J |f| = |J f| := by
  apply (F).injective
  rw [B.weightedLinearIso_abs, B.ratioIsometry_rep, B.ratioIsometry_rep,
    ← anchorRatioLinear_abs (E a) (E f.1) (B.anchor_rep_nonneg a ha)]
  change anchorRatioLinear (E a) (E |f.1|) = _
  rw [B.ambientLinearIso_abs]

/-- The ratio isometry preserves the original distribution modulars. -/
theorem ratioIsometry_modular (f : Xₐ) :
    (D).modular (J f).1 (D).exponent = B.modular f.1.1 B.exponent := by
  rw [B.weightedModular_rep, B.ratioIsometry_rep, B.modular_rep]
  exact modular_anchorRatioLinear_of_mem_principalBand _ _
    ((B.ambientBand_iff a f.1).mpr f.2)

private theorem ae_ratioIsometry (f : Xₐ) :
    (Rν (J f).1 : BooleanStonePoint B.Events → ℝ) =ᵐ[ν]
      fun x => R f.1.1 x / R a.1 x := by
  have h := congrArg (fun z : (P).Space ν => z.1) (B.ratioIsometry_rep a ha f)
  change (F (J f)).1 = _ at h
  rw [B.weightedLinearIso_val] at h
  rw [h]
  exact ae_anchorRatioLinear (E a) (E f.1)

/-- The map is division of the original restricted scalars on the relative algebra. -/
theorem ratioIsometry_val (f : Xₐ) :
    (J f).1 = intrinsicScalarDiv (D).stoneMeasure (D).eventIso (D).eventIso_bot (D).eventIso_top
      (intrinsicScalarRestrict supp[a] f.1.1) (intrinsicScalarRestrict supp[a] a.1) := by
  change (J f).1 = B.anchorRatioScalar a ha f.1
  apply (Rν).injective
  apply AEEqFun.ext
  exact (B.ae_ratioIsometry a ha f).trans (B.anchorRatioScalar_rep a ha f.1).symm

/-- The anchor itself goes to the constant one on the original relative algebra. -/
theorem ratioIsometry_anchor :
    (J ⟨a, generator_mem_principalBand a⟩).1 =
      intrinsicScalarConst (D).stoneMeasure (D).eventIso (D).eventIso_bot (D).eventIso_top 1 := by
  have h : intrinsicScalarConst (D).stoneMeasure (D).eventIso (D).eventIso_bot (D).eventIso_top 1 =
      intrinsicScalarConst ν d d₀ d₁ 1 := by
    unfold intrinsicScalarConst
    exact intrinsicBorelApply_independent (D).stoneMeasure ν (D).eventIso d
      (D).eventIso_bot (D).eventIso_top d₀ d₁ (D).countableSup (D).isLUB_countableSup _ _ _
  rw [h]
  apply (Rν).injective
  rw [intrinsicScalarConst_rep]
  apply AEEqFun.ext
  filter_upwards [B.ae_ratioIsometry a ha ⟨a, generator_mem_principalBand a⟩,
    ae_anchorWeight_pos (E a) (B.anchor_rep_nonneg a ha), AEEqFun.coeFn_const _ (1 : ℝ)]
    with x hx hpos hconst
  exact (hx.trans (div_self hpos.ne')).trans hconst.symm

end
end NakanoLattices.BooleanNakanoData
