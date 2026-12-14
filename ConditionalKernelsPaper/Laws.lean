import NakanoLattices.Nondividing.FiniteTupleCriterion

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {n : ℕ} {Γ : Context (nakanoSignature L) n}

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "proj[" A "](" v ")" => fun i => projectBall (s[A]) (v i)
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "TypeEq[" A "](" x "," y ")" => ParameterizedTuplesHaveSameType P P (param[A]) (param[A]) x y
local notation "tpSpace[" A "]" => CompleteTypeSpace P (param[A]) Γ
local notation "Global" => CompleteTypeSpace P (fun _ x => x) Γ
local notation "restrict[" B "]" => parameterRestriction (domain := Γ) (param[B]) P (fun _ x => x)
local notation "tp[" B "](" v ")" => realizedType P (param[B]) v
local notation "Law[" A "," B "," a "](" v ")" =>
  SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
    (fun i => ((proj[A](v)) i).1) (fun i => ((proj[A](v)) i).1)

local instance paperLawsIdeal (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)


local notation "S[" A "]" => realBallParameters A
local notation "coords(" v ")" => fun i => (v i).1

include hK hM hfull hsat hκ hhom hA

set_option maxHeartbeats 1400000 in
/-- Theorem 5.5. No cover is imposed on the anchors in the universal test. -/
theorem paper_types_in_band (x y : (P).Assignment Γ)
    (hband : ∀ i, σ (x i).1 ≤ s[A] ∧ σ (y i).1 ≤ s[A]) :
    TypeEq[A](x,y) ↔ ∀ a : X, 0 < a → a ∈ dcl[A] →
      SupportConditionalLawAgreement S[A] S[A] a (coords(y)) (coords(x)) := by
  constructor
  · intro h a ha hd
    exact sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA a
      ha.le hd x y h
  intro h
  by_cases hs : s[A] = ⊥
  · have hz (u : (P).Assignment Γ) (hu : ∀ i, σ (u i).1 ≤ s[A]) (i : Fin n) :
        (u i).1 = 0 := by
      have he := (eventProjection_eq_self_iff (⊥ : C) (u i).1).mpr ((hu i).trans_eq hs)
      exact he.symm.trans (eventProjection_eq_zero_iff.mpr (bot_inf_eq _))
    have he : x = y := funext fun i => Subtype.ext
      ((hz x (fun j => (hband j).1) i).trans (hz y (fun j => (hband j).2) i).symm)
    subst y
    exact fun _ => Iff.rfl
  obtain ⟨a, ha, hpos, hc⟩ := exists_commonPositiveParameterAnchor hp A x y hband hs
  exact (parameterizedSameType_iff_exists_generatedCoveringAnchorLaw hp A hK hM hfull
    hsat hhom hκ hA x y hband hs).mpr ⟨a, ha, hpos, hc,
      h a hpos (generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA ha)⟩

include hAB hB

set_option maxHeartbeats 1800000 in
/-- Proposition 5.9. For the reverse implication use the original tuple as
a tuple from the enlarged definable closure, and the original denominator. -/
theorem paper_law_of_hull {k : ℕ} (u : Fin k → X) (a : X)
    (ha : 0 < a) (hd : a ∈ dcl[A]) (hc : ∀ i, u i ∈ principalBand a) :
    SupportConditionalLawAgreement S[A] S[B] a u u ↔
      ∀ b : X, 0 < b → b ∈ dcl[A] → ∀ {m : ℕ} (w : Fin m → X),
        (∀ i, w i ∈ dcl[adjoinBallParameters A u]) →
          SupportConditionalLawAgreement S[A] S[B] b w w := by
  constructor
  · intro h b hb hbd m w hw
    exact supportConditionalLaw_agreement_changeDefinableAnchors_of_definable a hp A B
      hK hM hfull hsat hhom hκ hA hB (realBallParameters_mono hAB) b ha.le hb.le hd hbd u hc h w hw
  · intro h
    apply h a ha hd u
    intro i
    apply realBallParameters_mono (subset_definableClosure M (adjoinBallParameters A u))
    rw [realBallParameters_adjoinBallParameters]
    exact Or.inr (mem_range_self i)

set_option maxHeartbeats 1800000 in
/-- Theorem 6.1. The independent algebra belongs to the new tuple.
The A-type comparison changes the right hand law from u to w. -/
theorem paper_prescribed_law (u : (P).Assignment Γ) (a : X)
    (ha : 0 ≤ a) (hd : a ∈ dcl[A]) (hc : ∀ i, σ (u i).1 ≤ σ a) :
    ∃ w : (P).Assignment Γ, (∀ i, σ (w i).1 ≤ σ a) ∧ TypeEq[A](u,w) ∧
      SupportConditionalLawAgreement S[A] S[B] a (coords(u)) (coords(w)) ∧
      BooleanConditionalIndependence (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
        (supportRatioAlgebra S[A] a) (supportRatioAlgebra_countablyClosed S[A] a)
        (booleanAdjoinTuple (fun i => supportRatio a (w i).1) (supportRatioAlgebra S[A] a))
        (supportRatioAlgebra S[B] a) := by
  obtain ⟨w, hw, ht, hl⟩ := exists_prescribedConditionalLaw hp hK hM hsat hκ A B hAB hB a ha u hc
  have he := sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA a ha hd u w ht
  refine ⟨w, hw, ht, hl, (supportConditionalLawAgreement_self_iff_independence
    (realBallParameters_mono hAB) a (coords(w))).mp ?_⟩
  exact fun F hF R hR => (hl F hF R hR).trans (he F hF R hR)

omit hK hfull hsat hκ hhom hA hB hAB in
/-- Corollary 6.2. The two realizations need only agree on their B-law
on the common covering band. -/
theorem paper_supported_unique (x y : (P).Assignment Γ) (a : X) (ha : 0 ≤ a)
    (hc : ∀ i, σ (x i).1 ≤ σ a ∧ σ (y i).1 ≤ σ a)
    (he : SupportConditionalLawAgreement S[B] S[B] a (coords(y)) (coords(x))) :
    tp[B](x) = tp[B](y) :=
  Subtype.ext (realizedCompleteTypeProfile_eq_iff.mpr
    (parameterizedSameType_of_sameSupportLaw hp B hM a ha x y hc he))

end
end NakanoLattices.BooleanNakanoSpace
