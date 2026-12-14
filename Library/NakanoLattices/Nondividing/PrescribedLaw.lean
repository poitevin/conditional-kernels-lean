import NakanoLattices.ConditionalLaws.ElementaryLawTransport
import NakanoLattices.Nondividing.RelativeProductLaw
import NakanoLattices.ParameterBands.DefinableClosure
import NakanoLattices.ParameterBands.SmallElementaryReturn
import NakanoLattices.Reconstruction.OriginalBooleanPresentation
import ConditionalKernelsNondividing.NakanoCountableSignature
import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits

/-! Return an independent relative-product copy to the monster (Proposition 9.1). -/

namespace NakanoLattices.BooleanNakanoSpace

open Axioms2 ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe v

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => fun x => booleanScalarSupport joins joinLUB (scalar x)
local notation "eval" => booleanScalarEvaluation joins joinLUB
local instance prescribedLawIdeal {C : Type*} [CompleteBooleanAlgebra C] (e : C) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

section OriginalEmbedding

variable {C D : Type v} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent (C := C) joins joinLUB}
  {ν : BooleanSigmaMeasureData D joins} {q : BooleanNakanoExponent (C := D) joins joinLUB}
  {L : LanguageParameters} {hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀} {hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀}

local notation "S" => (originalBallStructure (m := μ) L hp).toPrestructure
local notation "T" => (originalBallStructure (m := ν) L hq).toPrestructure

/-- The lattice isometry determined by the elementary map on the original balls. -/
abbrev originalIsometry (e : ElementaryEmbedding S T) :=
  latticeIsometryOfModularBallEmbedding (cutModular (m := μ) (p := p)) (cutModular (m := ν) (p := q))
    (cutModular_toReal_le_modularBound L hp) (cutModular_toReal_le_modularBound L hq)
    (abs_cutModular_toReal_sub_le_on_ball L hp) (abs_cutModular_toReal_sub_le_on_ball L hq) e.toEmbedding

theorem originalIsometry_apply (e : ElementaryEmbedding S T) (r : BallRadius) (x : (S).Carrier r) :
    originalIsometry e x.1 = (e r x).1 :=
  latticeIsometryOfModularBallEmbedding_apply_ball _ _ _ _ _ _ _ _ _

private theorem originalIsometry_modular (e : ElementaryEmbedding S T) (x : BooleanNakanoSpace μ p) :
    cutModular (originalIsometry e x) = cutModular x :=
  modular_latticeIsometryOfModularBallEmbedding _ _ _ _ _ _ _
    (fun y => y.finite_modular.ne) (fun y => y.finite_modular.ne) x

theorem originalEmbedding_nonneg_iff (e : ElementaryEmbedding S T) {r : BallRadius}
    (x : (S).Carrier r) : 0 ≤ (e r x).1 ↔ 0 ≤ x.1 := by
  rw [← originalIsometry_apply]
  let J := originalIsometry e
  constructor
  · intro h
    apply inf_eq_left.mp
    apply J.toLinearIsometry.injective
    rw [J.map_inf, J.map_zero, inf_eq_left.mpr h]
  · intro h
    exact J.map_zero.symm.le.trans (J.toLatticeLinearMap.monotone h)

theorem originalEmbedding_support_le_iff (e : ElementaryEmbedding S T)
    {r t : BallRadius} (a : (S).Carrier t) (ha : 0 ≤ a.1) (x : (S).Carrier r) :
    σ (e r x).1 ≤ σ (e t a).1 ↔ σ x.1 ≤ σ a.1 := by
  rw [← originalIsometry_apply e t a, ← originalIsometry_apply e r x,
    ← eventProjection_eq_self_iff, ← eventProjection_eq_self_iff,
    ← map_principalProjection (originalIsometry e) a.1 x.1 ha]
  exact (originalIsometry e).toLinearIsometry.injective.eq_iff

end OriginalEmbedding

/-- The real vectors underlying a family of typed names, with repeated names identified. -/
def namedVectors {X : Type v} [Norm X] {Names : BallRadius → Type v}
    (par : ∀ r, Names r → ClosedBall X r) : Set X :=
  range (fun z : Σ r, Names r => (par z.1 z.2).1)

theorem namedVectors_image {X Y : Type v} [Norm X] [Norm Y] {Names : BallRadius → Type v}
    (J : X → Y) (e : ∀ r, ClosedBall X r → ClosedBall Y r)
    (he : ∀ r x, (e r x).1 = J x.1) (par : ∀ r, Names r → ClosedBall X r) :
    J '' namedVectors par = namedVectors (fun r name => e r (par r name)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨r, name⟩, rfl⟩, rfl⟩
    exact ⟨⟨r, name⟩, he r (par r name)⟩
  · rintro ⟨⟨r, name⟩, rfl⟩
    exact ⟨(par r name).1, ⟨⟨r, name⟩, rfl⟩, (he r (par r name)).symm⟩

section LawAgreement

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent (C := C) joins joinLUB}

/-- Equality of bounded Borel tests of two tuples over two conditioning algebras
on the same original weighted support. -/
def SupportConditionalLawAgreement {n : ℕ} (A B : Set (BooleanNakanoSpace μ p))
    (a : BooleanNakanoSpace μ p) (u w : Fin n → BooleanNakanoSpace μ p) : Prop :=
  ∀ (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (R : ℝ≥0) (hR : ∀ z, |F z| ≤ (R : ℝ)),
    supportConditionalLaw B a w F hF R hR = supportConditionalLaw A a u F hF R hR

theorem SupportConditionalLawAgreement.indicator {n : ℕ} {A B : Set (BooleanNakanoSpace μ p)}
    {a : BooleanNakanoSpace μ p} {u w : Fin n → BooleanNakanoSpace μ p}
    (h : SupportConditionalLawAgreement A B a u w) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    supportConditionalLawIndicator B a w E hE = supportConditionalLawIndicator A a u E hE := by
  unfold supportConditionalLawIndicator booleanConditionalLawIndicator
  exact h _ _ _ _

variable {D : Type v} [CompleteBooleanAlgebra D]
  {ν : BooleanSigmaMeasureData D joins} {q : BooleanNakanoExponent (C := D) joins joinLUB}
  {L : LanguageParameters} {hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀} {hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀}

local notation "S" => (originalBallStructure (m := μ) L hp).toPrestructure
local notation "T" => (originalBallStructure (m := ν) L hq).toPrestructure

/-- Elementary embeddings preserve and reflect equality of all bounded anchored law tests. -/
theorem originalEmbedding_lawAgreement_iff
    (e : ElementaryEmbedding S T)
    {AName BName : BallRadius → Type v} (pa : ∀ r, AName r → (S).Carrier r)
    (pb : ∀ r, BName r → (S).Carrier r) {t : BallRadius} (a : (S).Carrier t) (ha : 0 ≤ a.1)
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (u w : (S).Assignment Γ) :
    SupportConditionalLawAgreement (namedVectors (fun r i => e r (pa r i)))
      (namedVectors (fun r i => e r (pb r i))) (e t a).1
      (fun i => (e (Γ i) (u i)).1) (fun i => (e (Γ i) (w i)).1) ↔
      SupportConditionalLawAgreement (namedVectors pa) (namedVectors pb) a.1
        (fun i => (u i).1) (fun i => (w i).1) := by
  let J := originalIsometry e
  let lift := supportScalarMap J a.1 ha (originalIsometry_modular e)
  have hinj : Function.Injective lift := by
    intro f g h
    apply IntrinsicRationalScalar.ext
    intro r
    have hh := congrArg (fun z => z.cut r) h
    change (lift f).cut r = (lift g).cut r at hh
    rw [supportScalarMap_cut, supportScalarMap_cut] at hh
    exact supportEventHom_injective J a.1 ha hh
  have htest {Names : BallRadius → Type v} (P : ∀ r, Names r → (S).Carrier r)
      (x : (S).Assignment Γ) (F : (Fin n → ℝ) → ℝ) (hF : Measurable F)
      (R : ℝ≥0) (hR : ∀ z, |F z| ≤ (R : ℝ)) :
      lift (supportConditionalLaw (namedVectors P) a.1 (fun i => (x i).1) F hF R hR) =
        supportConditionalLaw (J '' namedVectors P) (J a.1)
          (fun i => J (x i).1) F hF R hR :=
    (elementaryEmbedding_supportConditionalLaw_transport.{0} hp hq e
      (namedVectors P) a.1 ha).2 (fun i => (x i).1) F hF R hR
  have hnames {Names : BallRadius → Type v} (P : ∀ r, Names r → (S).Carrier r) :=
    namedVectors_image J (fun r x => e r x) (fun r x => (originalIsometry_apply e r x).symm) P
  have htuple (x : (S).Assignment Γ) :
      (fun i => J (x i).1) = (fun i => (e (Γ i) (x i)).1) :=
    funext fun i => originalIsometry_apply e (Γ i) (x i)
  rw [← hnames pa, ← hnames pb, ← originalIsometry_apply e t a, ← htuple u, ← htuple w]
  constructor
  · intro h F hF R hR
    apply hinj
    rw [htest pb w, htest pa u]
    exact h F hF R hR
  · intro h F hF R hR
    rw [← htest pb w, ← htest pa u, h F hF R hR]

end LawAgreement

section SmallModel

variable {C D : Type v} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent (C := C) joins joinLUB}
  {ν : BooleanSigmaMeasureData D joins} {q : BooleanNakanoExponent (C := D) joins joinLUB}
  {L : LanguageParameters} {hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀} {hq : (2 : ℝ≥0∞) ^ q.upper ≤ L.k₀}

local notation "Source" => originalBallStructure (m := μ) L hp
local notation "Monster" => originalBallStructure (m := ν) L hq
local notation "S" => (Source).toPrestructure
local notation "T" => (Monster).toPrestructure

set_option maxHeartbeats 2400000 in
/-- Return over the entire right model, with the prescribed law of the left
tuple and its type over the names on which the two copies agree. -/
theorem exists_prescribedLaw_over_small_originalModel
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hSource : (atomlessCompactRangeTheory L K).Models S)
    (hinterval : (⟨p.lower, p.upper, p.one_le_lower, p.lower_le_upper⟩ :
      WeightedDefect.ExponentInterval) = K.enclosingInterval)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    (hrange : K.values ⊆ sigmaBooleanEssentialRange (eval p.scalar) K.values)
    (hsemi : ∀ b : C, b ≠ ⊥ → ∃ c, c ≤ b ∧ c ≠ ⊥ ∧ μ.mass c < ∞)
    (hsplit : ∀ b : C, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b)
    (inclusion : ElementaryEmbedding S T)
    {κ : Cardinal.{v}} (hsat : IsSaturated T κ) (hκ : Cardinal.aleph0 < κ)
    {DenseNames : BallRadius → Type v} (dense : ∀ r, DenseNames r → (S).Carrier r)
    (hdense : ∀ r, DenseRange (dense r)) (hsmall : Cardinal.mk (Σ r, DenseNames r) < κ)
    {AName BName : BallRadius → Type v}
    (pa : ∀ r, AName r → (S).Carrier r) (pb : ∀ r, BName r → (S).Carrier r)
    (hAB : namedVectors pa ⊆ namedVectors pb)
    {t : BallRadius} (a : (S).Carrier t) (ha : 0 ≤ a.1)
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (u : (S).Assignment Γ)
    (hcover : ∀ i, σ (u i).1 ≤ σ a.1) :
    ∃ w : (T).Assignment Γ,
      (∀ i, σ (w i).1 ≤ σ (inclusion t a).1) ∧
      ParameterizedTuplesHaveSameType T T (fun r i => inclusion r (pa r i))
        (fun r i => inclusion r (pa r i)) (fun i => inclusion (Γ i) (u i)) w ∧
      SupportConditionalLawAgreement
        (namedVectors (fun r i => inclusion r (pa r i))) (namedVectors (fun r i => inclusion r (pb r i)))
        (inclusion t a).1 (fun i => (inclusion (Γ i) (u i)).1) (fun i => (w i).1) := by
  classical
  let A := namedVectors pa
  let B := namedVectors pb
  let H := supportRatioAlgebra A a.1
  let hH := supportRatioAlgebra_countablyClosed A a.1
  have hP (r : ℚ) : (conditionalScaleSupportExponent a.1).cut r ∈ H :=
    subset_booleanSigmaClosure (Or.inl (mem_range_self r))
  let mN := relativeProductCompleteMeasure a.1 H hH
  let pN := relativeProductCompleteExponent a.1 H hH
  have hpN : (2 : ℝ≥0∞) ^ pN.upper ≤ L.k₀ := by
    rw [relativeProductCompleteExponent_upper]
    exact hp
  let N := originalBallStructure (m := mN) L hpN
  let J := relativeProductCompleteEmbedding a.1 H hH hP ha
  let j := relativeProductCompleteBallEmbedding a.1 H hH (hP := hP) (ha := ha) hp K
    hSource hinterval hfull hrange hsemi hsplit
  have hball (k : Bool) (r : BallRadius) (x : (S).Carrier r) :
      (j k r x).1 = J k x.1 :=
    relativeProductCompleteBallEmbedding_apply_val a.1 H hH hP ha hp K
      hSource hinterval hfull hrange hsemi hsplit k r x
  have hagree (r : BallRadius) (i : AName r) : j false r (pa r i) = j true r (pa r i) := by
    apply Subtype.ext
    rw [hball, hball]
    apply relativeProductCompleteEmbedding_eq_of_ratioCuts
    intro b
    exact subset_booleanSigmaClosure (Or.inr ⟨_, ⟨⟨r, i⟩, rfl⟩, b, rfl⟩)
  let names := fixedTupleNames.{0, 0, 0, v} Γ
  let points : ∀ r, names r → N.Carrier r :=
    fixedTupleParameter ((j false).toEmbedding.mapAssignment u)
  have hnames : Cardinal.mk (Σ r, names r) < κ := by
    rw [show Cardinal.mk (Σ r, names r) = n from mk_fixedTupleNames Γ]
    exact (Cardinal.natCast_lt_aleph0 (n := n)).trans hκ
  letI (r : BallRadius) : CompleteSpace (N.Carrier r) :=
    (isClosed_le continuous_norm continuous_const).completeSpace_coe
  letI (r : BallRadius) : CompleteSpace ((Monster).Carrier r) :=
    (isClosed_le continuous_norm continuous_const).completeSpace_coe
  obtain ⟨Hull, into, factor, back, hcomplete, _, hinto, hback, hwitness⟩ :=
    exists_small_elementaryHull_return_over_embedding inclusion (j true) hsat hκ
      dense hdense hsmall points hnames
  let y : Hull.toPrestructure.Assignment Γ := fun i => Classical.choose (hwitness (Γ i) ⟨.ofIndex i⟩)
  have hy (i : Fin n) : into (Γ i) (y i) = j false (Γ i) (u i) :=
    Classical.choose_spec (hwitness (Γ i) ⟨.ofIndex i⟩)
  let w := back.toEmbedding.mapAssignment y
  have htype : ParameterizedTuplesHaveSameType T T (fun r i => inclusion r (pa r i))
      (fun r i => inclusion r (pa r i)) (fun i => inclusion (Γ i) (u i)) w := by
    let pH : ∀ r, AName r → Hull.Carrier r := fun r i => factor r (pa r i)
    have hip : (fun r i => into r (pH r i)) = fun r i => j false r (pa r i) := by
      funext r i
      exact (hinto r (pa r i)).trans (hagree r i).symm
    have hbp : (fun r i => back r (pH r i)) = fun r i => inclusion r (pa r i) := by
      funext r i
      exact hback r (pa r i)
    have hiy : (fun i => into (Γ i) (y i)) = fun i => j false (Γ i) (u i) := funext hy
    intro condition
    have hi := condition.satisfiedBy_iff_elementaryEmbedding into pH y
    rw [hip, hiy] at hi
    have hb := condition.satisfiedBy_iff_elementaryEmbedding back pH y
    rw [hbp] at hb
    exact (condition.satisfiedBy_iff_elementaryEmbedding inclusion pa u).symm.trans
      ((condition.satisfiedBy_iff_elementaryEmbedding (j false) pa u).trans (hi.symm.trans hb))
  letI : ∀ r, CompleteSpace (Hull.Carrier r) := hcomplete
  have hN := ((j true).models_iff _).mp hSource
  have hHull := (into.models_iff _).mpr hN
  obtain ⟨E, inst, mE, pE, hpE, _, _, _, _, _, ⟨iso⟩⟩ := exists_originalBooleanPresentation hHull hK
  let E₀ := originalBallStructure (m := mE) L hpE
  let eIso := ElementaryEmbedding.ofIsomorphism iso
  let eInv := ElementaryEmbedding.ofIsomorphism iso.symm
  let enter := into.comp eInv
  let returnTo := back.comp eInv
  let aE := eIso t (factor t a)
  let uE : (E₀).toPrestructure.Assignment Γ := fun i => eIso (Γ i) (factor (Γ i) (u i))
  let wE := eIso.toEmbedding.mapAssignment y
  let paE : ∀ r, AName r → (E₀).Carrier r := fun r i => eIso r (factor r (pa r i))
  let pbE : ∀ r, BName r → (E₀).Carrier r := fun r i => eIso r (factor r (pb r i))
  have he (r : BallRadius) (x : Hull.Carrier r) : eInv r (eIso r x) = x :=
    (iso.toEquiv r).symm_apply_apply x
  have henter (r : BallRadius) (x : (S).Carrier r) : enter r (eIso r (factor r x)) = j true r x :=
    (congrArg (into r) (he r (factor r x))).trans (hinto r x)
  have hreturn (r : BallRadius) (x : (S).Carrier r) : returnTo r (eIso r (factor r x)) = inclusion r x :=
    (congrArg (back r) (he r (factor r x))).trans (hback r x)
  have henterW (i : Fin n) : enter (Γ i) (wE i) = j false (Γ i) (u i) :=
    (congrArg (into (Γ i)) (he (Γ i) (y i))).trans (hy i)
  have hreturnW (i : Fin n) : returnTo (Γ i) (wE i) = w i :=
    congrArg (back (Γ i)) (he (Γ i) (y i))
  have haN : 0 ≤ (j true t a).1 := (originalEmbedding_nonneg_iff (j true) a).mpr ha
  have haE : 0 ≤ aE.1 := (originalEmbedding_nonneg_iff enter aE).mp (by simpa only [aE, henter] using haN)
  have hcoverE (i : Fin n) : σ (wE i).1 ≤ σ aE.1 := by
    apply (originalEmbedding_support_le_iff enter aE haE (wE i)).mp
    rw [henterW, show enter t aE = j true t a from henter t a, hball, hball,
      ← relativeProductCompleteEmbedding_anchor a.1 H hH hP ha]
    have hh := (originalEmbedding_support_le_iff (j false) a ha (u i)).mpr (hcover i)
    simpa only [hball] using hh
  refine ⟨w, fun i => ?_, htype, ?_⟩
  · rw [← hreturnW, ← hreturn t a]
    exact (originalEmbedding_support_le_iff returnTo aE haE (wE i)).mpr (hcoverE i)
  · have hNlaw : SupportConditionalLawAgreement (J true '' A) (J true '' B) (J true a.1)
        (fun i => J true (u i).1) (fun i => J false (u i).1) := by
      intro F hF R hR
      have hcopy := supportConditionalLaw_relativeProduct a.1 H hH hP ha B
        (supportRatioAlgebra_mono a.1 hAB) (fun i => (u i).1) F hF R hR
      exact hcopy.trans (supportConditionalLaw_transport (J true) a.1 ha
        (relativeProductCompleteEmbedding_modular a.1 H hH hP ha true) A isCompact_Icc p.full
        (relativeProductCompleteExponent_full a.1 H hH) (fun i => (u i).1) F hF R hR)
    have hElaw := (originalEmbedding_lawAgreement_iff enter paE pbE aE haE uE wE).mp (by
      simpa only [paE, pbE, aE, uE, henter, henterW,
        ← namedVectors_image (J true) (fun r x => j true r x) (hball true), hball] using hNlaw)
    have h := (originalEmbedding_lawAgreement_iff returnTo paE pbE aE haE uE wE).mpr hElaw
    simpa only [paE, pbE, aE, uE, hreturn, hreturnW] using h

end SmallModel

section Monster

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent (C := C) joins joinLUB}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "T" => (M).toPrestructure

private theorem namedVectors_liftedSubset (A : ∀ r, Set (ClosedBall X r)) :
    namedVectors (liftedSubsetParameter M A) = realBallParameters A := by
  ext x
  constructor
  · rintro ⟨⟨r, i⟩, rfl⟩
    exact ⟨⟨r, i.down⟩, rfl⟩
  · rintro ⟨⟨r, i⟩, rfl⟩
    exact ⟨⟨r, ULift.up i⟩, rfl⟩

set_option maxHeartbeats 2400000 in
/-- Proposition 9.1. The monster realizes a copy in the same principal
band, with the same complete type over the smaller base and the prescribed
law over the larger base. The anchor can be named in the small hull. -/
theorem exists_prescribedConditionalLaw
    {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models T)
    {κ : Cardinal.{v}} (hsat : IsSaturated T κ) (hκ : Cardinal.aleph0 < κ)
    (A B : ∀ r, Set (ClosedBall X r)) (hAB : ∀ r, A r ⊆ B r)
    (hB : Cardinal.mk (Σ r, LiftedSubsetNames M B r) < κ)
    (a : X) (ha : 0 ≤ a) {n : ℕ} {Γ : Context (nakanoSignature L) n}
    (u : (T).Assignment Γ) (hcover : ∀ i, σ (u i).1 ≤ σ a) :
    ∃ w : (T).Assignment Γ,
      (∀ i, σ (w i).1 ≤ σ a) ∧
      ParameterizedTuplesHaveSameType T T (liftedSubsetParameter M A) (liftedSubsetParameter M A) u w ∧
      SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
        (fun i => (u i).1) (fun i => (w i).1) := by
  classical
  letI (r : BallRadius) : CompleteSpace ((M).Carrier r) :=
    (isClosed_le continuous_norm continuous_const).completeSpace_coe
  obtain ⟨t, ht⟩ := exists_ballRadius_ge ‖a‖
  let aBall : ClosedBall X t := ⟨a, ht⟩
  let Δ : Context (nakanoSignature L) (n + 1) := Fin.cons t Γ
  let tuple : (T).Assignment Δ := Fin.cons aBall u
  let Names := ExtendedParameters (LiftedSubsetNames M B) Δ
  let parameter : ∀ r, Names r → (M).Carrier r :=
    extendParameterInterpretation (liftedSubsetParameter M B) tuple
  let Hull := WitnessIndexing.parameterHull parameter
  let into := WitnessIndexing.parameterHullElementaryEmbedding parameter
  let I := WitnessIndexing.ofParameters parameter
  letI (r : BallRadius) : CompleteSpace (Hull.Carrier r) :=
    WitnessIndexing.parameterHullCompleteSpace parameter r
  have hsmall : Cardinal.mk (Σ r, I.LimitIndex r) < κ :=
    (parameterHull_denseNames_card_le parameter).trans_lt
      (parameterHullCardinal_lt_of_countable_signature hκ parameter
        (extendedParameters_small Δ hκ.le hB))
  have hHull := (into.models_iff _).mpr hM
  obtain ⟨D, inst, ν, q, hq, hinterval, hfull, hrange, hsemi, hsplit, ⟨iso⟩⟩ :=
    exists_originalBooleanPresentation hHull hK
  let N := originalBallStructure (m := ν) L hq
  let inclusion := into.comp (ElementaryEmbedding.ofIsomorphism iso.symm)
  have hSource := (inclusion.models_iff _).mpr hM
  let point (r : BallRadius) (i : Names r) : (N).Carrier r :=
    iso r (WitnessIndexing.parameterHullPoint parameter r i)
  have hpoint (r : BallRadius) (i : Names r) : inclusion r (point r i) = parameter r i :=
    congrArg (into r) ((iso.toEquiv r).symm_apply_apply (WitnessIndexing.parameterHullPoint parameter r i))
  let pb (r : BallRadius) (i : LiftedSubsetNames M B r) : (N).Carrier r := point r (.inl i)
  let toB (r : BallRadius) (i : LiftedSubsetNames M A r) : LiftedSubsetNames M B r :=
    ULift.up ⟨i.down.1, hAB r i.down.2⟩
  let pa (r : BallRadius) (i : LiftedSubsetNames M A r) : (N).Carrier r := pb r (toB r i)
  have hAB₀ : namedVectors pa ⊆ namedVectors pb := by
    rintro _ ⟨⟨r, i⟩, rfl⟩
    exact ⟨⟨r, toB r i⟩, rfl⟩
  have hpa : (fun r i => inclusion r (pa r i)) = liftedSubsetParameter M A := by
    funext r i
    exact hpoint r (.inl (toB r i))
  have hpb : (fun r i => inclusion r (pb r i)) = liftedSubsetParameter M B := by
    funext r i
    exact hpoint r (.inl i)
  let a₀ : (N).Carrier t := point t (.inr (.ofIndex (0 : Fin (n + 1))))
  let u₀ : (N).toPrestructure.Assignment Γ := fun i => point (Γ i) (.inr (.ofIndex i.succ))
  have ha₀ : inclusion t a₀ = aBall := hpoint t (.inr (.ofIndex (0 : Fin (n + 1))))
  have hu₀ : (fun i => inclusion (Γ i) (u₀ i)) = u := by
    funext i
    exact hpoint (Γ i) (.inr (.ofIndex i.succ))
  have ha₀pos : 0 ≤ a₀.1 := (originalEmbedding_nonneg_iff inclusion a₀).mp (by rw [ha₀]; exact ha)
  have hcover₀ (i : Fin n) : σ (u₀ i).1 ≤ σ a₀.1 := by
    apply (originalEmbedding_support_le_iff inclusion a₀ ha₀pos (u₀ i)).mp
    rw [ha₀]
    rw [congrFun hu₀ i]
    exact hcover i
  let dense (r : BallRadius) (i : I.LimitIndex r) : (N).Carrier r := iso r (I.closedLimitPoint r i)
  have hdense (r : BallRadius) : DenseRange (dense r) :=
    (iso.toEquiv r).surjective.denseRange.comp (I.denseRange_closedLimitPoint r)
      (iso.toEmbedding.isometry r).continuous
  obtain ⟨w, hw, htype, hlaw⟩ := exists_prescribedLaw_over_small_originalModel hK hSource
    hinterval hfull hrange hsemi hsplit inclusion hsat hκ dense hdense hsmall pa pb hAB₀
    a₀ ha₀pos u₀ hcover₀
  rw [ha₀] at hw
  rw [hpa, hu₀] at htype
  have hAVectors : namedVectors (fun r i => inclusion r (pa r i)) = realBallParameters A :=
    (congrArg namedVectors hpa).trans (namedVectors_liftedSubset hp A)
  have hBVectors : namedVectors (fun r i => inclusion r (pb r i)) = realBallParameters B :=
    (congrArg namedVectors hpb).trans (namedVectors_liftedSubset hp B)
  have huVectors : (fun i => (inclusion (Γ i) (u₀ i)).1) = fun i => (u i).1 :=
    funext fun i => congrArg Subtype.val (congrFun hu₀ i)
  rw [hAVectors, hBVectors, ha₀, huVectors] at hlaw
  exact ⟨w, hw, htype, hlaw⟩

end Monster

end
end NakanoLattices.BooleanNakanoSpace
