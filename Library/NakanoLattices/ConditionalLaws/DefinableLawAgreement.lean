import NakanoLattices.ConditionalLaws.AdjoinedRatioAlgebra
import NakanoLattices.ConditionalLaws.DefinableAnchorLaw
import NakanoLattices.Conditioning.ConditionalExpectationTransport

/-! Equality of conditional distributions under a change of positive element. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => (fun x : BooleanNakanoSpace μ p => booleanScalarSupport joins joinLUB x.scalar)
local notation "divS" => booleanScalarDiv joins joinLUB
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso
local instance lawAgreementIdeal {D : Type*} [CompleteBooleanAlgebra D] (d : D) :
    CompleteBooleanAlgebra (Iic d) := principalIdealCompleteBooleanAlgebra d

variable (a : BooleanNakanoSpace μ p) {d : C}

local notation "e" => σ a
local notation "ν" => conditionalScaleSupportMeasure a
local notation "hν" => conditionalScaleSupportMeasure_finite a

private theorem conditionalExpectation_congr_algebra {D : Type*} [CompleteBooleanAlgebra D]
    (m : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)) (hm : m.mass ⊤ ≠ ∞)
    {H J : BooleanSubalgebra D} (h : H = J) (hH : IsCountableSupClosed (fun f : ℕ → D => ⨆ n, f n) H)
    (hJ : IsCountableSupClosed (fun f : ℕ → D => ⨆ n, f n) J)
    (f : IntrinsicRationalScalar D ⊥ ⊤) (R : ℝ≥0) (hf : BooleanScalarBoundedBy R f) :
    booleanConditionalExpectation m hm H hH f R hf = booleanConditionalExpectation m hm J hJ f R hf := by
  subst J
  rfl

private theorem restrict_zeroExtendedExpectation (hd : d ≤ e)
    (H : BooleanSubalgebra (Iic e)) (hH : IsCountableSupClosed (fun f : ℕ → Iic e => ⨆ n, f n) H)
    (hc : (⟨d, hd⟩ : Iic e) ∈ H) (F : IntrinsicRationalScalar (Iic d) ⊥ ⊤)
    (R : ℝ≥0) (hF : BooleanScalarBoundedBy R F) :
    liftScalar (nestedRelativeOrderIso hd)
      (booleanScalarRestrict (⟨d, hd⟩ : Iic e)
        (booleanConditionalExpectation ν hν H hH
          (intrinsicScalarZeroExtend (⟨d, hd⟩ : Iic e)
            (liftScalar (nestedRelativeOrderIso hd).symm F)) R
          (bounded_zeroExtend (booleanScalarBoundedBy_transport (nestedRelativeOrderIso hd).symm hF)))) =
      booleanConditionalExpectation (anchorWeightOn a hd) (anchorWeightOn_finite a hd)
        (restrictBooleanSubalgebra hd H) (restrictBooleanSubalgebra_countablyClosed hd H hH)
        F R hF := by
  let c : Iic e := ⟨d, hd⟩
  let j := nestedRelativeOrderIso hd
  let G := liftScalar j.symm F
  have hG : BooleanScalarBoundedBy R G := booleanScalarBoundedBy_transport _ hF
  have hrestrict := booleanScalarRestrict_zeroExtend c G
  have hlift : liftScalar j G = F := by
    apply IntrinsicRationalScalar.ext
    intro q
    rw [intrinsicScalarOrderIsoOfBooleanIso_cut, intrinsicScalarOrderIsoOfBooleanIso_cut, OrderIso.apply_symm_apply]
  have hmass (b : Iic c) : (anchorWeightOn a hd).mass (j b) = (booleanRestrictMeasure c ν).mass b := rfl
  let ν₀ := booleanRestrictMeasure c ν
  let hν₀ := booleanRestrictMeasure_finite c ν hν
  let H₀ := conditioningOnEvent c H hc
  let hH₀ := conditioningOnEvent_countablyClosed c H hH hc
  have h := booleanConditionalExpectation_transport ν₀ (anchorWeightOn a hd) hν₀ j hmass H₀ hH₀ G R hG
  rw [booleanConditionalExpectation_restrict c ν hν H hH hc]
  refine (congrArg (liftScalar j)
    (conditionalExpectation_eq_of_input_eq ν₀ hν₀ H₀ hH₀ hrestrict _ hG)).trans (h.symm.trans ?_)
  refine (conditionalExpectation_eq_of_input_eq (anchorWeightOn a hd) (anchorWeightOn_finite a hd)
    _ _ hlift _ hF).trans ?_
  exact conditionalExpectation_congr_algebra _ _ (nestedRelativeOrderIso_conditioningOnEvent hd H hc)
    _ _ F R hF

private theorem cut_mem_of_zeroExtended_trace (hd : d ≤ e) (H : BooleanSubalgebra (Iic e))
    (hc : (⟨d, hd⟩ : Iic e) ∈ H) (F : IntrinsicRationalScalar (Iic d) ⊥ ⊤)
    (hF : ∀ q, F.cut q ∈ restrictBooleanSubalgebra hd H) (q : ℚ) :
    (intrinsicScalarZeroExtend (⟨d, hd⟩ : Iic e)
      (liftScalar (nestedRelativeOrderIso hd).symm F)).cut q ∈ H := by
  obtain ⟨b, hb, hcut⟩ : ∃ b : Iic e, b ∈ H ∧ relativeEventRestriction hd b = F.cut q := hF q
  have he : ((liftScalar (nestedRelativeOrderIso hd).symm F).cut q).1 = (⟨d, hd⟩ : Iic e) ⊓ b := by
    rw [intrinsicScalarOrderIsoOfBooleanIso_cut, ← hcut]
    rfl
  rw [intrinsicScalarZeroExtend_cut, he]
  exact H.sup_mem (H.inf_mem hc hb) (by split <;> [exact H.compl_mem hc; exact H.bot_mem])

private theorem eq_of_restrict_inf_and_inf_compl (s c : C)
    {F G : IntrinsicRationalScalar (Iic s) ⊥ ⊤}
    (h₁ : booleanScalarRestrict (⟨c ⊓ s, inf_le_right⟩ : Iic s) F =
      booleanScalarRestrict (⟨c ⊓ s, inf_le_right⟩ : Iic s) G)
    (h₂ : booleanScalarRestrict (⟨s ⊓ cᶜ, inf_le_left⟩ : Iic s) F =
      booleanScalarRestrict (⟨s ⊓ cᶜ, inf_le_left⟩ : Iic s) G) : F = G := by
  apply IntrinsicRationalScalar.ext
  intro q
  apply Subtype.ext
  have hcut₁ := congrArg (fun f => ((f.cut q).1 : Iic s).1) h₁
  have hcut₂ := congrArg (fun f => ((f.cut q).1 : Iic s).1) h₂
  change (c ⊓ s) ⊓ (F.cut q).1 = (c ⊓ s) ⊓ (G.cut q).1 at hcut₁
  change (s ⊓ cᶜ) ⊓ (F.cut q).1 = (s ⊓ cᶜ) ⊓ (G.cut q).1 at hcut₂
  rw [inf_comm c s] at hcut₁
  have h := congrArg₂ (· ⊔ ·) hcut₁ hcut₂
  simpa only [← inf_sup_right, ← inf_sup_left, sup_compl_eq_top, inf_top_eq,
    inf_eq_right.mpr (F.cut q).2, inf_eq_right.mpr (G.cut q).2] using h

variable {Lang : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀)
  (A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "Model" => originalBallStructure (m := μ) Lang hp
local notation "P" => (Model).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local notation "dcl(" D ")" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) D
local notation "Agreement(" S ", " T ", " b ", " v ")" =>
  BooleanConditionalLawAgreement (fun i => supportRatio b (v i))
    (conditionalScaleSupportMeasure b) (conditionalScaleSupportMeasure_finite b)
    (supportRatioAlgebra S b) (supportRatioAlgebra T b)
    (supportRatioAlgebra_countablyClosed S b) (supportRatioAlgebra_countablyClosed T b)

private theorem realDefinableClosure_mono_of_small
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 ≤ κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hAB : realBallParameters A ⊆ realBallParameters B) : dcl(A) ⊆ dcl(B) := by
  rw [realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ A hA,
    realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ B hB]
  intro x hx
  apply (mem_fixedRealSublattice_iff B x).mpr
  intro f hf
  exact (mem_fixedRealSublattice_iff A x).mp hx f
    ((fixes_iff_fixes_realBallParameters f A).mpr fun y hy =>
      (fixes_iff_fixes_realBallParameters f B).mp hf y (hAB hy))

set_option maxHeartbeats 1500000 in
/-- Corollary 8.8(1). Law agreement passes from an old definable anchor
covering the tuple to a new definable anchor. -/
theorem supportConditionalLaw_agreement_changeDefinableAnchors
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hAB : realBallParameters A ⊆ realBallParameters B)
    (b : X) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl(A)) (hb : b ∈ dcl(A))
    {ι : Type*} [Countable ι] (v : ι → X) (hv : ∀ i, v i ∈ principalBand a)
    (h : Agreement(realBallParameters A, realBallParameters B, a, v)) :
    Agreement(realBallParameters A, realBallParameters B, b, v) := by
  let S := realBallParameters A
  let T := realBallParameters B
  let d := σ a ⊓ σ b
  let da : d ≤ σ a := inf_le_left
  let db : d ≤ σ b := inf_le_right
  let c : Iic (σ a) := ⟨d, da⟩
  let H := supportRatioAlgebra S a
  let J := supportRatioAlgebra T a
  let H' := supportRatioAlgebra (S ∪ range v) a
  have hincl : H ≤ H' := supportRatioAlgebra_mono a subset_union_left
  have hmono := realDefinableClosure_mono_of_small hp A B hsat hhom hκ.le hA hB hAB
  obtain ⟨hd, hdH, ht, _⟩ := definableAnchorOverlap_conditioning hp A hK hM hfull
    hsat hhom hκ hA a b ha₀ hb₀ ha hb
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  have hc : c ∈ H := by
    change c ∈ supportRatioAlgebra S a
    rw [htrace]
    exact ⟨⟨d, hd⟩, hdH, Subtype.ext (inf_eq_right.mpr da)⟩
  have htraceA : restrictBooleanSubalgebra da H = restrictBooleanSubalgebra hd
      (parameterRatioAlgebra S K.compact.measurableSet) := by
    change restrictBooleanSubalgebra da (supportRatioAlgebra S a) = _
    rw [htrace, restrictBooleanSubalgebra_restrict]
  intro L hL R hR
  let relJoins := fun f : ℕ → Iic d => ⨆ n, f n
  let W (i : ι) := booleanScalarRestrict d (divS (v i).scalar a.scalar)
  let t := booleanScalarRestrict d (divS b.scalar a.scalar)
  let Z (i : ι) := booleanScalarDiv relJoins joinLUB (W i) t
  let β := intrinsicJointBorel relJoins joinLUB Z
  let F := (coordinateScalar β joinLUB L hL).toRational
  have hF : BooleanScalarBoundedBy R F := coordinate_boundedBy_of_pointwise β L hL R hR
  have ht' (q : ℚ) : t.cut q ∈ restrictBooleanSubalgebra da H' := by
    have hq : t.cut q ∈ restrictBooleanSubalgebra da H := htraceA ▸ ht q
    obtain ⟨w, hw, he⟩ := hq
    exact ⟨w, hincl hw, he⟩
  have hW (i : ι) (q : ℚ) : (W i).cut q ∈ restrictBooleanSubalgebra da H' := by
    exact ⟨(supportRatio a (v i)).cut q,
      subset_booleanSigmaClosure (Or.inr ⟨v i, Or.inr (mem_range_self i), q, rfl⟩),
      Subtype.ext (by change d ⊓ (σ a ⊓ (divS (v i).scalar a.scalar).cut q) = _
                      rw [← inf_assoc, inf_eq_left.mpr da]
                      rfl)⟩
  let hH' := restrictBooleanSubalgebra_countablyClosed da H' (supportRatioAlgebra_countablyClosed _ a)
  have hZ (i : ι) (q : ℚ) : (Z i).cut q ∈ restrictBooleanSubalgebra da H' := by
    change (booleanScalarDiv relJoins joinLUB (W i) t).cut q ∈ _
    rw [booleanScalarDiv, intrinsicJointBorelApply_cut]
    refine conditioning_jointBorelValue_mem (anchorWeightOn a da) (anchorWeightOn_finite a da)
      _ hH' ![W i, t] ?_ _
    intro j
    fin_cases j
    · exact hW i
    · exact ht'
  have hcuts (q : ℚ) : F.cut q ∈ restrictBooleanSubalgebra da H' :=
    conditioning_jointBorelValue_mem (anchorWeightOn a da) (anchorWeightOn_finite a da)
      _ hH' Z hZ (hL measurableSet_Ioi)
  let G := intrinsicScalarZeroExtend c (liftScalar (nestedRelativeOrderIso da).symm F)
  have hG : BooleanScalarBoundedBy R G :=
    bounded_zeroExtend (booleanScalarBoundedBy_transport _ hF)
  have hce := (supportConditionalLaw_agreement_iff_adjoined a v hAB).mp h G R hG
    (cut_mem_of_zeroExtended_trace a da H' (hincl hc) F hcuts)
  have hres := congrArg (fun f => liftScalar (nestedRelativeOrderIso da) (booleanScalarRestrict c f)) hce
  change liftScalar (nestedRelativeOrderIso da)
      (booleanScalarRestrict c (booleanConditionalExpectation ν hν J
        (supportRatioAlgebra_countablyClosed T a) G R hG)) =
    liftScalar (nestedRelativeOrderIso da)
      (booleanScalarRestrict c (booleanConditionalExpectation ν hν H
        (supportRatioAlgebra_countablyClosed S a) G R hG)) at hres
  rw [restrict_zeroExtendedExpectation a da J _ (supportRatioAlgebra_mono a hAB hc) F R hF,
    restrict_zeroExtendedExpectation a da H _ hc F R hF] at hres
  obtain ⟨hdT, hBOverlap⟩ := supportConditionalLaw_changeDefinableAnchors hp B
    hK hM hfull hsat hhom hκ hB a b ha₀ hb₀ (hmono ha) (hmono hb) v L hL R hR
  obtain ⟨_, hAOverlap⟩ := supportConditionalLaw_changeDefinableAnchors hp A
    hK hM hfull hsat hhom hκ hA a b ha₀ hb₀ ha hb v L hL R hR
  obtain ⟨_, htraceB⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp B
    hK hM hfull hsat hhom hκ hB a ha₀ (hmono ha)
  have htraceT : restrictBooleanSubalgebra da J = restrictBooleanSubalgebra hdT
      (parameterRatioAlgebra T K.compact.measurableSet) := by
    change restrictBooleanSubalgebra da (supportRatioAlgebra T a) = _
    rw [htraceB, restrictBooleanSubalgebra_restrict]
  have hleft := conditionalExpectation_congr_algebra (anchorWeightOn a da) (anchorWeightOn_finite a da)
    htraceT.symm
    (restrictBooleanSubalgebra_countablyClosed hdT _ (parameterRatioAlgebra_countablyClosed T _))
    (restrictBooleanSubalgebra_countablyClosed da J (supportRatioAlgebra_countablyClosed T a))
    F R hF
  have hright := conditionalExpectation_congr_algebra (anchorWeightOn a da) (anchorWeightOn_finite a da)
    htraceA (restrictBooleanSubalgebra_countablyClosed da H (supportRatioAlgebra_countablyClosed S a))
    (restrictBooleanSubalgebra_countablyClosed hd _ (parameterRatioAlgebra_countablyClosed S _))
    F R hF
  have heq := hBOverlap.trans (hleft.trans (hres.trans (hright.trans hAOverlap.symm)))
  have hnewB := supportConditionalLaw_changeDefinableAnchors_newPart hp B
    hK hM hfull hsat hhom hκ hB a b ha₀ hb₀ (hmono ha) (hmono hb) v hv L hL R hR
  have hnewA := supportConditionalLaw_changeDefinableAnchors_newPart hp A
    hK hM hfull hsat hhom hκ hA a b ha₀ hb₀ ha hb v hv L hL R hR
  apply eq_of_restrict_inf_and_inf_compl (σ b) (σ a)
  · exact (liftScalar (nestedRelativeOrderIso db)).injective heq
  · exact (liftScalar (nestedRelativeOrderIso (show σ b ⊓ (σ a)ᶜ ≤ σ b from inf_le_left))).injective
      (hnewB.trans hnewA.symm)

private def tupleBallName {ι : Type*} (v : ι → X) (i : ι) : Σ r, ClosedBall X r :=
  let h := exists_ballRadius_ge ‖v i‖
  ⟨Classical.choose h, ⟨v i, Classical.choose_spec h⟩⟩

/-- Adjoin one ball name for each coordinate of a real tuple. -/
def adjoinBallParameters (A : ∀ r, Set (ClosedBall X r)) {ι : Type*} (v : ι → X) :
    ∀ r, Set (ClosedBall X r) :=
  fun r => A r ∪ {x | (⟨r, x⟩ : Σ s, ClosedBall X s) ∈ range (tupleBallName v)}

theorem realBallParameters_adjoinBallParameters {ι : Type*} (v : ι → X) :
    realBallParameters (adjoinBallParameters A v) = realBallParameters A ∪ range v := by
  ext x
  constructor
  · rintro ⟨⟨r, y, hy⟩, rfl⟩
    rcases hy with hy | ⟨i, hi⟩
    · exact Or.inl ⟨⟨r, y, hy⟩, rfl⟩
    · exact Or.inr ⟨i, congrArg (fun n : Σ s, ClosedBall X s => n.2.1) hi⟩
  · rintro (⟨⟨r, y, hy⟩, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨r, y, Or.inl hy⟩, rfl⟩
    · let n := tupleBallName v i
      exact ⟨⟨n.1, n.2, Or.inr (mem_range_self i)⟩, rfl⟩

private theorem adjoinBallParameters_small {ι : Type*} [Countable ι] (v : ι → X)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ)
    (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ) :
    Cardinal.mk (Σ r, LiftedSubsetNames Model (adjoinBallParameters A v) r) < κ := by
  let E (r) : Set (ClosedBall X r) := {x | (⟨r, x⟩ : Σ s, ClosedBall X s) ∈ range (tupleBallName v)}
  let atName (i : ι) : Σ r, LiftedSubsetNames Model E r :=
    ⟨(tupleBallName v i).1, ULift.up ⟨(tupleBallName v i).2, mem_range_self i⟩⟩
  have hs : Function.Surjective atName := by
    rintro ⟨r, ⟨x, hx⟩⟩
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_⟩
    let f (y : range (tupleBallName v)) : Σ r, LiftedSubsetNames Model E r :=
      ⟨y.1.1, ULift.up ⟨y.1.2, y.2⟩⟩
    have he : (⟨tupleBallName v i, mem_range_self i⟩ : range (tupleBallName v)) =
        ⟨⟨r, x⟩, ⟨i, hi⟩⟩ := Subtype.ext hi
    exact congrArg f he
  letI : Countable (Σ r, LiftedSubsetNames Model E r) := hs.countable
  let merge : (Σ r, LiftedSubsetNames Model A r) ⊕ (Σ r, LiftedSubsetNames Model E r) →
      Σ r, LiftedSubsetNames Model (adjoinBallParameters A v) r
    | .inl ⟨r, ⟨x, hx⟩⟩ => ⟨r, ULift.up ⟨x, Or.inl hx⟩⟩
    | .inr ⟨r, ⟨x, hx⟩⟩ => ⟨r, ULift.up ⟨x, Or.inr hx⟩⟩
  have hmerge : Function.Surjective merge := by
    rintro ⟨r, ⟨x, hx⟩⟩
    rcases hx with hx | hx
    · exact ⟨.inl ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
    · exact ⟨.inr ⟨r, ULift.up ⟨x, hx⟩⟩, rfl⟩
  apply (Cardinal.mk_le_of_surjective hmerge).trans_lt
  rw [Cardinal.mk_sum]
  simpa only [Cardinal.lift_id] using
    Cardinal.add_lt_of_lt hκ.le hA (Cardinal.mk_le_aleph0.trans_lt hκ :
      Cardinal.mk (Σ r, LiftedSubsetNames Model E r) < κ)

set_option maxHeartbeats 1000000 in
/-- Corollary 8.8(2). After changing the anchor, law agreement also holds
for every tuple definable over the base and the original tuple. -/
theorem supportConditionalLaw_agreement_changeDefinableAnchors_of_definable
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames Model B r) < κ)
    (hAB : realBallParameters A ⊆ realBallParameters B)
    (b : X) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl(A)) (hb : b ∈ dcl(A))
    {ι : Type*} [Countable ι] (v : ι → X) (hv : ∀ i, v i ∈ principalBand a)
    (h : Agreement(realBallParameters A, realBallParameters B, a, v))
    {J : Type*} [Countable J] (w : J → X) (hw : ∀ i, w i ∈ dcl(adjoinBallParameters A v)) :
    Agreement(realBallParameters A, realBallParameters B, b, w) := by
  let D := adjoinBallParameters A v
  have hD := adjoinBallParameters_small hp A v hκ hA
  have hparams := realBallParameters_adjoinBallParameters A v
  have hbD : b ∈ dcl(D) := realDefinableClosure_mono_of_small hp A D hsat hhom hκ.le hA hD
    (by rw [hparams]; exact subset_union_left) hb
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp D
    hK hM hfull hsat hhom hκ hD b hb₀ hbD
  have hnew := supportConditionalLaw_agreement_changeDefinableAnchors a hp A B
    hK hM hfull hsat hhom hκ hA hB hAB b ha₀ hb₀ ha hb v hv h
  apply supportConditionalLaw_agreement_of_adjoinedRatioCuts b v hAB hnew w
  intro i q
  rw [← hparams, htrace]
  exact supportRatio_cut_mem_of_definableDenominator hp D
    hK hM hfull hsat hhom hκ hD b (w i) hbD (hw i) q

end
end NakanoLattices.BooleanNakanoSpace
