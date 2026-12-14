import NakanoLattices.ConditionalLaws.ChangeAnchorDensity
import NakanoLattices.ParameterBands.DefinableDenominators
import NakanoLattices.ParameterBands.DefinableSupportTrace

/-! The original parameter algebra on the overlap of two definable anchors. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "divS" => booleanScalarDiv joins joinLUB
local instance definableAnchorOverlapIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

variable {L : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "S" => realBallParameters A
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := diffBound) A

set_option maxHeartbeats 800000 in
/-- The overlap of two positive definable anchors is a conditioning event,
and its trace contains the cuts of the anchor quotient and the exponent. -/
theorem definableAnchorOverlap_conditioning
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a b : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl) (hb' : b ∈ dcl) :
    let d := σ a.scalar ⊓ σ b.scalar
    ∃ hd : d ≤ parameterSupport S,
      (⟨d, hd⟩ : Iic (parameterSupport S)) ∈ H ∧
      (∀ q, (booleanScalarRestrict d (divS b.scalar a.scalar)).cut q ∈ restrictBooleanSubalgebra hd H) ∧
      ∀ q, (booleanScalarRestrict d p.scalar).cut q ∈ restrictBooleanSubalgebra hd H := by
  intro d
  obtain ⟨haS, haH⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  obtain ⟨hbS, hbH⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA b hb₀ hb'
  let hd : d ≤ parameterSupport S := inf_le_left.trans haS
  refine ⟨hd, (H).inf_mem haH hbH, ?_, ?_⟩
  · intro q
    obtain ⟨e, he, heq⟩ := supportRatio_cut_mem_of_definableDenominator hp A
      hK hM hfull hsat hhom hκ hA a b ha hb' q
    refine ⟨e, he, Subtype.ext ?_⟩
    have h := congrArg Subtype.val heq
    change σ a.scalar ⊓ e.1 = σ a.scalar ⊓ (divS b.scalar a.scalar).cut q at h
    change d ⊓ e.1 = d ⊓ (divS b.scalar a.scalar).cut q
    simpa only [← inf_assoc, inf_eq_left.mpr (show d ≤ σ a.scalar from inf_le_left)] using
      congrArg (fun c : C => d ⊓ c) h
  · intro q
    refine ⟨_, exponentCut_mem_parameterRatioAlgebra S K.compact.measurableSet hfull q, Subtype.ext ?_⟩
    change d ⊓ (parameterSupport S ⊓ p.scalar.cut q) = d ⊓ p.scalar.cut q
    rw [← inf_assoc, inf_eq_left.mpr hd]

/-- Proposition 8.2(1). The two restricted anchor measures give the same
expectation onto the trace of the original parameter algebra. -/
theorem booleanConditionalExpectation_changeDefinableAnchors
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a b : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl) (hb' : b ∈ dcl) :
    let d := σ a.scalar ⊓ σ b.scalar
    ∃ hd : d ≤ parameterSupport S,
      (⟨d, hd⟩ : Iic (parameterSupport S)) ∈ H ∧
      let H₀ := restrictBooleanSubalgebra hd H
      let hH₀ := restrictBooleanSubalgebra_countablyClosed hd H
        (parameterRatioAlgebra_countablyClosed S K.compact.measurableSet)
      ∀ (f : IntrinsicRationalScalar (Iic d) ⊥ ⊤) (R : ℝ≥0) (hf : BooleanScalarBoundedBy R f),
        booleanConditionalExpectation (anchorWeightOn b inf_le_right)
          (anchorWeightOn_finite b inf_le_right) H₀ hH₀ f R hf =
        booleanConditionalExpectation (anchorWeightOn a inf_le_left)
          (anchorWeightOn_finite a inf_le_left) H₀ hH₀ f R hf := by
  intro d
  obtain ⟨hd, hdH, ht, he⟩ := definableAnchorOverlap_conditioning hp A
    hK hM hfull hsat hhom hκ hA a b ha₀ hb₀ ha hb'
  refine ⟨hd, hdH, ?_⟩
  intro H₀ hH₀ f R hf
  exact booleanConditionalExpectation_changeAnchor a b inf_le_left inf_le_right H₀ hH₀
    (anchorRatioDensity_cut_mem a b inf_le_left H₀ hH₀ ht he) f R hf

end
end NakanoLattices.BooleanNakanoSpace
