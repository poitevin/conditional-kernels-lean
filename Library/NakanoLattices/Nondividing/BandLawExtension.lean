import NakanoLattices.Nondividing.PrescribedLaw
import NakanoLattices.ConditionalLaws.ConditionalLawTypes
import NakanoLattices.ConditionalLaws.DefinableLawAgreement
import NakanoLattices.ParameterBands.BandDisjointType
import NakanoLattices.ParameterBands.DisjointTuple
import ConditionalKernelsNondividing.DyadicModularNorm

/-! Extensions preserving the band projection and conditional distribution (Theorem 9.2). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open BanachLatticeTheory.ClosedBallModel (scalarRadius scalarRadius_bound)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar

variable {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "proj[" e "](" x ")" => fun i => projectBall e (x i)
local notation "TypeEq[" A "](" x "," y ")" => ParameterizedTuplesHaveSameType P P (param[A]) (param[A]) x y
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A

/-- A realization meeting the two requirements of Theorem 9.2 for this anchor. -/
def IsBandLawExtension (A B : ∀ r, Set (ClosedBall X r)) (a : X)
    (v w : (P).Assignment Γ) : Prop :=
  TypeEq[A](v, w) ∧ (∀ i, projectBall (s[B]) (w i) = projectBall (s[A]) (w i)) ∧
    SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
      (fun i => ((proj[s[A]](v)) i).1) (fun i => ((proj[s[A]](w)) i).1)

private theorem parameterSupport_mono_balls {A B : ∀ r, Set (ClosedBall X r)}
    (hAB : ∀ r, A r ⊆ B r) : s[A] ≤ s[B] := by
  apply iSup_le
  rintro ⟨x, ⟨⟨r, b⟩, rfl⟩⟩
  exact support_le_parameterSupport ⟨⟨r, ⟨b.1, hAB r b.2⟩⟩, rfl⟩

/-- The complete tuple type determines all real scalings of the modular
of each coordinate. -/
theorem scaledModular_eq_of_formulaAgreement (x y : (P).Assignment Γ)
    (h : ∀ φ : Formula (nakanoSignature L) Γ, φ.realize P y = φ.realize P x)
    (i : Fin n) (d : ℝ) : Θ (d • (x i).1) = Θ (d • (y i).1) := by
  have hRat (q : ℚ) : Θ ((q : ℝ) • (x i).1) = Θ ((q : ℝ) • (y i).1) := by
    let t : Term (nakanoSignature L) Γ (scalarRadius q (Γ i)) :=
      .func (.smul q (Γ i) (scalarRadius q (Γ i)) (scalarRadius_bound q (Γ i)))
        (fun _ => .variable (.ofIndex i))
    exact (originalBallStructure_quantifierFree_eq_iff_termModular_eq hp x y).mp
      (fun φ _ => h φ) t
  let f := fun t : ℝ => (Θ (t • (x i).1)).toReal
  let g := fun t : ℝ => (Θ (t • (y i).1)).toReal
  have hc := continuous_toReal_modular_of_ball_bounds Θ diffBound
  have hf : Continuous f := hc.comp (continuous_id.smul continuous_const)
  have hg : Continuous g := hc.comp (continuous_id.smul continuous_const)
  have he : f = g := Continuous.ext_on Rat.denseRange_cast hf hg (by
    rintro _ ⟨q, rfl⟩
    exact congrArg ENNReal.toReal (hRat q))
  exact (ENNReal.toReal_eq_toReal_iff' (d • (x i).1).finite_modular.ne
    (d • (y i).1).finite_modular.ne).mp (congrFun he d)

private theorem formulaAgreement_of_parameterizedSameType (A : ∀ r, Set (ClosedBall X r))
    {x y : (P).Assignment Γ} (h : TypeEq[A](x, y)) (φ : Formula (nakanoSignature L) Γ) :
    φ.realize P y = φ.realize P x :=
  (h.formulaValue_eq ⟨n, Γ, fun i => .variable (.ofIndex i), φ⟩).symm

set_option maxHeartbeats 700000 in
private theorem exists_disjointTuple_off_parameterBand
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (B : ∀ r, Set (ClosedBall X r))
    (hB : Cardinal.mk (Σ r, Names[B] r) < κ) (u h : (P).Assignment Γ) :
    ∃ h' : (P).Assignment Γ,
      (∀ φ : Formula (nakanoSignature L) Γ, φ.realize P h' = φ.realize P h) ∧
      ∀ i, σ (h' i).1 ≤ (s[B])ᶜ := by
  letI (r : BallRadius) : CompleteSpace ((M).Carrier r) := by
    change CompleteSpace (ClosedBall X r)
    exact (isClosed_le continuous_norm continuous_const).completeSpace_coe
  let N := ExtendedParameters (Names[B]) Γ
  let parameter : ∀ r, N r → (M).Carrier r := extendParameterInterpretation (param[B]) u
  let Hull := WitnessIndexing.parameterHull parameter
  let inclusion := WitnessIndexing.parameterHullElementaryEmbedding parameter
  let I := WitnessIndexing.ofParameters parameter
  letI (r : BallRadius) : CompleteSpace (Hull.Carrier r) :=
    WitnessIndexing.parameterHullCompleteSpace parameter r
  have hsmall : Cardinal.mk (Σ r, I.LimitIndex r) < κ :=
    (parameterHull_denseNames_card_le parameter).trans_lt
      (parameterHullCardinal_lt_of_countable_signature hκ parameter
        (extendedParameters_small Γ hκ.le hB))
  obtain ⟨h', htype, hdis⟩ := exists_disjointTuple_over_small_elementaryModel hp hK hM inclusion
    hsat hκ I.closedLimitPoint I.denseRange_closedLimitPoint hsmall h
  refine ⟨h', htype, fun i => ?_⟩
  have hh : (h' i).1 ∈ latticeDisjointComplement (realBallParameters B) := by
    rintro _ ⟨⟨r, b⟩, rfl⟩
    let name : N r := .inl (ULift.up b)
    have hpoint := hdis i r (WitnessIndexing.parameterHullPoint parameter r name)
    change LatticeDisjoint (h' i).1
      ((WitnessIndexing.parameterHullElementaryEmbedding parameter) r
        (WitnessIndexing.parameterHullPoint parameter r name)).1 at hpoint
    rw [WitnessIndexing.parameterHullElementaryEmbedding_point] at hpoint
    exact hpoint
  rwa [disjointComplement_eq_eventBand, mem_eventBand_iff] at hh

private theorem projections_add_of_support (e : C) (x y : X)
    (hx : σ x ≤ e) (hy : σ y ≤ eᶜ) :
    eventProjection e (x + y) = x ∧ eventProjection eᶜ (x + y) = y := by
  have hy₀ : eventProjection e y = 0 :=
    eventProjection_eq_zero_iff.mpr (le_bot_iff.mp ((inf_le_inf_left _ hy).trans_eq inf_compl_eq_bot))
  have hx₀ : eventProjection eᶜ x = 0 :=
    eventProjection_eq_zero_iff.mpr (le_bot_iff.mp ((inf_le_inf_left _ hx).trans_eq compl_inf_eq_bot))
  constructor
  · rw [eventProjection_add, (eventProjection_eq_self_iff _ _).mpr hx, hy₀, add_zero]
  · rw [eventProjection_add, (eventProjection_eq_self_iff _ _).mpr hy, hx₀, zero_add]

set_option maxHeartbeats 1400000 in
/-- Assemble the supported copy from Proposition 9.1 and the joint disjoint
copy from Lemma 7.11. A zero covering anchor handles a zero band tuple. -/
theorem exists_bandLawExtension
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (A B : ∀ r, Set (ClosedBall X r)) (hAB : ∀ r, A r ⊆ B r)
    (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (a : X) (ha : 0 ≤ a) (haA : σ a ≤ s[A])
    (v : (P).Assignment Γ) (hcover : ∀ i, σ ((proj[s[A]](v)) i).1 ≤ σ a) :
    ∃ w : (P).Assignment Γ, IsBandLawExtension hp A B a v w := by
  let u : (P).Assignment Γ := proj[s[A]](v)
  let h : (P).Assignment Γ := proj[(s[A])ᶜ](v)
  obtain ⟨u', hu', htypeu, hlaw⟩ := exists_prescribedConditionalLaw hp hK hM hsat hκ A B hAB hB a ha u hcover
  obtain ⟨h', htypeh, hh'⟩ := exists_disjointTuple_off_parameterBand hp hK hM hsat hκ B hB u' h
  let w₀ : Fin n → X := fun i => (u' i).1 + (h' i).1
  have hsAB : s[A] ≤ s[B] := parameterSupport_mono_balls hAB
  have happly (e : C) (hAe : s[A] ≤ e) (heB : e ≤ s[B]) (i : Fin n) :
      eventProjection e (w₀ i) = (u' i).1 ∧ eventProjection eᶜ (w₀ i) = (h' i).1 :=
    projections_add_of_support e _ _ ((hu' i).trans (haA.trans hAe))
      ((hh' i).trans (compl_le_compl heB))
  have hnorm (i : Fin n) : ‖w₀ i‖ = ‖(v i).1‖ := by
    have hscale (d : ℝ) : Θ (d • w₀ i) = Θ (d • (v i).1) := by
      obtain ⟨he, hec⟩ := happly (s[A]) le_rfl hsAB i
      rw [cutModular_split_eventCompl (s[A]) (d • w₀ i),
        cutModular_split_eventCompl (s[A]) (d • (v i).1),
        eventProjection_smul, eventProjection_smul, eventProjection_smul, eventProjection_smul, he, hec]
      change Θ (d • (u' i).1) + Θ (d • (h' i).1) = Θ (d • (u i).1) + Θ (d • (h i).1)
      rw [scaledModular_eq_of_formulaAgreement hp u u'
          (formulaAgreement_of_parameterizedSameType hp A htypeu) i d,
        scaledModular_eq_of_formulaAgreement hp h h' htypeh i d]
    have heq : {d : ℝ | IsPositiveDyadic d ∧ Θ (d • w₀ i) ≤ 1} =
        {d : ℝ | IsPositiveDyadic d ∧ Θ (d • (v i).1) ≤ 1} := by
      ext d
      apply and_congr_right
      intro _
      rw [hscale d]
    have hh := congrArg (fun S : Set ℝ => ((sSup (ENNReal.ofReal '' S))⁻¹).toReal) heq
    dsimp only at hh
    simpa only [sSup_positiveDyadic_sublevels Θ norm_le_one_iff_modular_le_one, inv_inv,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hh
  let w : (P).Assignment Γ := fun i => ⟨w₀ i, (hnorm i).trans_le (v i).2⟩
  have hwA : (proj[s[A]](w)) = u' := funext fun i => Subtype.ext (happly (s[A]) le_rfl hsAB i).1
  have hwB : (proj[s[B]](w)) = u' := funext fun i => Subtype.ext (happly (s[B]) hsAB le_rfl i).1
  have hwAc : (proj[(s[A])ᶜ](w)) = h' := funext fun i => Subtype.ext (happly (s[A]) le_rfl hsAB i).2
  refine ⟨w, ?_, fun i => (congrFun hwB i).trans (congrFun hwA i).symm, ?_⟩
  · apply parameterizedSameType_of_parameterBandProjections hp A hM v w
    · rw [hwA]
      exact htypeu
    · intro φ
      rw [hwAc]
      exact (htypeh φ).symm
  · change SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
      (fun i => (u i).1) (fun i => ((proj[s[A]](w)) i).1)
    rw [hwA]
    exact hlaw

private theorem sameType_support_le_definableAnchor
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[A])
    {x y : (P).Assignment Γ} (ht : TypeEq[A](x, y))
    (hx : ∀ i, σ (x i).1 ≤ σ a) : ∀ i, σ (y i).1 ≤ σ a := by
  obtain ⟨f, hf, hxy⟩ := (parameterizedSameType_iff_exists_automorphism hhom hκ.le A hA x y).mp ht
  let J := latticeIsometryOfModularBallEmbedding Θ Θ bound bound diffBound diffBound f.toEmbedding
  have hfixed : a ∈ (fixedRealSublattice («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A : Set X) :=
    realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA ▸ haD
  have hJa : J a = a := (mem_fixedRealSublattice_iff A a).mp hfixed f hf
  intro i
  have hJy : J (x i).1 = (y i).1 :=
    (latticeIsometryOfModularBallEmbedding_apply_ball Θ Θ bound bound diffBound diffBound
      f.toEmbedding (Γ i) (x i)).trans (congrArg Subtype.val (hxy i))
  have h := map_principalProjection J a (x i).1 ha
  rw [(eventProjection_eq_self_iff _ _).mpr (hx i), hJa, hJy] at h
  exact (eventProjection_eq_self_iff _ _).mp h.symm

private theorem projectBall_compl_eq_of_eq {r : BallRadius} (x : ClosedBall X r) {e f : C}
    (h : projectBall e x = projectBall f x) : projectBall eᶜ x = projectBall fᶜ x := by
  apply Subtype.ext
  have h₀ : eventProjection e x.1 = eventProjection f x.1 := congrArg Subtype.val h
  have h₁ := eventProjection_add_compl e x.1
  rw [h₀] at h₁
  exact add_left_cancel (h₁.trans (eventProjection_add_compl f x.1).symm)

/-- The two projection types distinguish the extension over the larger base.
An automorphism over the smaller base preserves the band of its definable anchor. -/
theorem bandLawExtension_sameType
    {K : CompactNakanoRange} (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A B : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ)
    (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[A]) {v w z : (P).Assignment Γ}
    (hcover : ∀ i, σ ((proj[s[A]](v)) i).1 ≤ σ a)
    (hw : IsBandLawExtension hp A B a v w) (hz : IsBandLawExtension hp A B a v z) :
    TypeEq[B](w, z) := by
  have htypes := parameterizedSameType_iff_parameterBandProjections (Γ := Γ) hp A hM hhom hκ.le hA
  obtain ⟨hwA, hwc⟩ := (htypes v w).mp hw.1
  obtain ⟨hzA, hzc⟩ := (htypes v z).mp hz.1
  have hwcover := sameType_support_le_definableAnchor hp hsat hκ hhom A hA a ha haD hwA hcover
  have hzcover := sameType_support_le_definableAnchor hp hsat hκ hhom A hA a ha haD hzA hcover
  apply parameterizedSameType_of_parameterBandProjections hp B hM w z
  · rw [funext hw.2.1, funext hz.2.1]
    apply parameterizedSameType_of_sameSupportLaw hp B hM a ha _ _
      (fun i => ⟨hwcover i, hzcover i⟩)
    intro F hF R hR
    exact (hw.2.2 F hF R hR).trans (hz.2.2 F hF R hR).symm
  · rw [show (proj[(s[B])ᶜ](w)) = (proj[(s[A])ᶜ](w)) from
      funext fun i => projectBall_compl_eq_of_eq (w i) (hw.2.1 i),
      show (proj[(s[B])ᶜ](z)) = (proj[(s[A])ᶜ](z)) from
      funext fun i => projectBall_compl_eq_of_eq (z i) (hz.2.1 i)]
    exact fun φ => (hwc φ).symm.trans (hzc φ)

/-- Existence and uniqueness of the type of the extension for a covering
anchor in the closed generated lattice. -/
theorem exists_unique_bandLawExtension
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A B : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (hAB : ∀ r, A r ⊆ B r)
    (a : X) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (v : (P).Assignment Γ) (hcover : ∀ i, σ ((proj[s[A]](v)) i).1 ≤ σ a) :
    ∃ w : (P).Assignment Γ, IsBandLawExtension hp A B a v w ∧
      ∀ z : (P).Assignment Γ, IsBandLawExtension hp A B a v z → TypeEq[B](w, z) := by
  obtain ⟨w, hw⟩ := exists_bandLawExtension hp hK hM hsat hκ A B hAB hB a ha
    (anchorSupport_le_parameterSupport haA) v hcover
  have haD : a ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haA
  exact ⟨w, hw, fun z hz => bandLawExtension_sameType hp hM hsat hκ hhom A B hA a ha haD hcover hw hz⟩

/-- Changing the covering anchor preserves the extension requirement. -/
theorem bandLawExtension_changeAnchor
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A B : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hAB : ∀ r, A r ⊆ B r)
    (a b : X) (ha : 0 ≤ a) (hb : 0 ≤ b) (haD : a ∈ dcl[A]) (hbD : b ∈ dcl[A])
    {v w : (P).Assignment Γ} (hcover : ∀ i, σ ((proj[s[A]](v)) i).1 ≤ σ a)
    (hw : IsBandLawExtension hp A B a v w) : IsBandLawExtension hp A B b v w := by
  let u := proj[s[A]](v)
  let u' := proj[s[A]](w)
  have ht : TypeEq[A](u, u') :=
    ((parameterizedSameType_iff_parameterBandProjections hp A hM hhom hκ.le hA v w).mp hw.1).1
  have hu' := sameType_support_le_definableAnchor hp hsat hκ hhom A hA a ha haD ht hcover
  have htLaw (c : X) (hc : 0 ≤ c) (hcD : c ∈ dcl[A]) :=
    sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA c hc hcD u u' ht
  have hAgree : SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
      (fun i => (u' i).1) (fun i => (u' i).1) :=
    fun F hF R hR => (hw.2.2 F hF R hR).trans (htLaw a ha haD F hF R hR)
  have hABreal : realBallParameters A ⊆ realBallParameters B := by
    rintro _ ⟨⟨r, x⟩, rfl⟩
    exact ⟨⟨r, ⟨x.1, hAB r x.2⟩⟩, rfl⟩
  have hnew := supportConditionalLaw_agreement_changeDefinableAnchors a hp A B
    hK hM hfull hsat hhom hκ hA hB hABreal b ha hb haD hbD (fun i => (u' i).1)
    (fun i => (mem_principalBand_iff_support_le a _).mpr (hu' i)) hAgree
  refine ⟨hw.1, hw.2.1, fun F hF R hR => ?_⟩
  exact (hnew F hF R hR).trans (htLaw b hb hbD F hF R hR).symm

/-- Both choices of a generated covering anchor select the same extensions. -/
theorem bandLawExtension_iff_changeCoveringAnchor
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A B : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (hAB : ∀ r, A r ⊆ B r)
    (a b : X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (hbA : b ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (v w : (P).Assignment Γ)
    (hac : ∀ i, σ ((proj[s[A]](v)) i).1 ≤ σ a)
    (hbc : ∀ i, σ ((proj[s[A]](v)) i).1 ≤ σ b) :
    IsBandLawExtension hp A B a v w ↔ IsBandLawExtension hp A B b v w := by
  have haD : a ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haA
  have hbD : b ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA hbA
  exact ⟨bandLawExtension_changeAnchor hp hK hM hsat hκ hhom A B hA hB hfull hAB a b ha hb haD hbD hac,
    bandLawExtension_changeAnchor hp hK hM hsat hκ hhom A B hA hB hfull hAB b a hb ha hbD haD hbc⟩

private theorem support_zero_bandExtension : σ (0 : X) = ⊥ := by
  have h := (eventProjection_eq_zero_iff (e := (⊤ : C)) (x := (0 : X))).mp (eventProjection_zero ⊤)
  simpa only [top_inf_eq] using h

theorem lawAgreement_zeroAnchor (A B : Set X) (x y : Fin n → X) :
    SupportConditionalLawAgreement A B 0 x y := by
  intro F hF R hR
  apply IntrinsicRationalScalar.ext
  intro t
  apply Subtype.ext
  have hx := (supportConditionalLaw A (0 : X) x F hF R hR).cut t |>.2
  have hy := (supportConditionalLaw B (0 : X) y F hF R hR).cut t |>.2
  exact (le_bot_iff.mp (hy.trans_eq support_zero_bandExtension)).trans
    (le_bot_iff.mp (hx.trans_eq support_zero_bandExtension)).symm

/-- When the smaller-band projection vanishes, the band condition alone
selects a unique extension type. -/
theorem exists_unique_bandExtension_of_zero_projection
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hκ : Cardinal.aleph0 < κ)
    (hhom : IsStronglyHomogeneous M κ) (A B : ∀ r, Set (ClosedBall X r))
    (hA : Cardinal.mk (Σ r, Names[A] r) < κ) (hB : Cardinal.mk (Σ r, Names[B] r) < κ)
    (hAB : ∀ r, A r ⊆ B r) (v : (P).Assignment Γ)
    (hz : ∀ i, ((proj[s[A]](v)) i).1 = 0) :
    ∃ w : (P).Assignment Γ, TypeEq[A](v, w) ∧
      (∀ i, projectBall (s[B]) (w i) = projectBall (s[A]) (w i)) ∧
      ∀ z : (P).Assignment Γ, TypeEq[A](v, z) →
        (∀ i, projectBall (s[B]) (z i) = projectBall (s[A]) (z i)) → TypeEq[B](w, z) := by
  have hcover (i : Fin n) : σ ((proj[s[A]](v)) i).1 ≤ σ (0 : X) := by
    rw [hz i]
  obtain ⟨w, hw, huniq⟩ := exists_unique_bandLawExtension hp hK hM hsat hκ hhom A B hA hB hAB
    0 le_rfl (ClosedBanachSublattice.generated (realBallParameters A)).toClosedSubmodule.zero_mem v hcover
  exact ⟨w, hw.1, hw.2.1, fun z ht hb => huniq z
    ⟨ht, hb, lawAgreement_zeroAnchor (realBallParameters A) (realBallParameters B) _ _⟩⟩

end
end NakanoLattices.BooleanNakanoSpace
