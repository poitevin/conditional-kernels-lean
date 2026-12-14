import NakanoLattices.ConditionalLaws.ChangeAnchorLaw
import NakanoLattices.ConditionalLaws.DefinableAnchorDensity
import NakanoLattices.ConditionalLaws.DefinableLawTrace

/-! Change of positive element for the conditional distribution over parameters. -/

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

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "divS" => booleanScalarDiv joins joinLUB
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso
local instance definableAnchorLawIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

variable {Lang : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "Model" => originalBallStructure (m := μ) Lang hp
local notation "P" => (Model).toPrestructure
local notation "S" => realBallParameters A
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A

set_option maxHeartbeats 1000000 in
/-- Proposition 8.2(2). Restrict the new law to the overlap, divide the old
ratios by the anchor quotient, and use the old weighted measure. -/
theorem supportConditionalLaw_changeDefinableAnchors
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a b : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl) (hb : b ∈ dcl)
    {ι : Type*} [Countable ι] (v : ι → BooleanNakanoSpace μ p)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (R : ℝ≥0) (hR : ∀ z, |L z| ≤ (R : ℝ)) :
    let d := σ a.scalar ⊓ σ b.scalar
    ∃ hd : d ≤ parameterSupport S,
      liftScalar (nestedRelativeOrderIso (show d ≤ σ b.scalar from inf_le_right))
          (booleanScalarRestrict (⟨d, inf_le_right⟩ : Iic (σ b.scalar))
            (supportConditionalLaw S b v L hL R hR)) =
        booleanConditionalLaw (fun i => booleanScalarDiv (fun f : ℕ → Iic d => ⨆ n, f n) joinLUB
            (booleanScalarRestrict d (divS (v i).scalar a.scalar))
            (booleanScalarRestrict d (divS b.scalar a.scalar)))
          (anchorWeightOn a inf_le_left) (anchorWeightOn_finite a inf_le_left)
          (restrictBooleanSubalgebra hd H) (restrictBooleanSubalgebra_countablyClosed hd H
            (parameterRatioAlgebra_countablyClosed S K.compact.measurableSet)) L hL R hR := by
  intro d
  obtain ⟨hd, hdH, ht, he⟩ := definableAnchorOverlap_conditioning hp A
    hK hM hfull hsat hhom hκ hA a b ha₀ hb₀ ha hb
  obtain ⟨haS, haH⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  obtain ⟨hbS, hbH⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA b hb₀ hb
  have hda : d ≤ σ a.scalar := inf_le_left
  have hdb : d ≤ σ b.scalar := inf_le_right
  have haTrace : restrictBooleanSubalgebra hda (supportRatioAlgebra S a) = restrictBooleanSubalgebra hd H := by
    rw [haH, restrictBooleanSubalgebra_restrict]
  have hbTrace : restrictBooleanSubalgebra hdb (supportRatioAlgebra S b) = restrictBooleanSubalgebra hd H := by
    rw [hbH, restrictBooleanSubalgebra_restrict]
  have hdbH : (⟨d, hdb⟩ : Iic (σ b.scalar)) ∈ supportRatioAlgebra S b := by
    rw [hbH]
    exact ⟨⟨d, hd⟩, hdH, Subtype.ext (inf_eq_right.mpr hdb)⟩
  refine ⟨hd, ?_⟩
  have h := anchorConditionalLaw_changeAnchor a b hda hdb _ _
    (supportRatioAlgebra_countablyClosed S a) (supportRatioAlgebra_countablyClosed S b)
    hdbH (hbTrace.trans haTrace.symm) (by simpa only [haTrace] using ht)
    (by simpa only [haTrace] using he) v L hL R hR
  simpa only [haTrace, supportConditionalLaw] using h

set_option maxHeartbeats 800000 in
/-- Proposition 8.2(3). On the newly visible part of the support, the
conditional law of a tuple from the old principal band evaluates at zero. -/
theorem supportConditionalLaw_changeDefinableAnchors_newPart
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a b : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl) (hb : b ∈ dcl)
    {ι : Type*} [Countable ι] (v : ι → BooleanNakanoSpace μ p) (hv : ∀ i, v i ∈ principalBand a)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (R : ℝ≥0) (hR : ∀ z, |L z| ≤ (R : ℝ)) :
    let d := σ b.scalar ⊓ (σ a.scalar)ᶜ
    liftScalar (nestedRelativeOrderIso (show d ≤ σ b.scalar from inf_le_left))
        (booleanScalarRestrict (⟨d, inf_le_left⟩ : Iic (σ b.scalar))
          (supportConditionalLaw S b v L hL R hR)) =
      booleanScalarConst (fun f : ℕ → Iic d => ⨆ n, f n) joinLUB (L 0) := by
  intro d
  obtain ⟨haS, haH⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  obtain ⟨hbS, hbH⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA b hb₀ hb
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA b hb₀ hb
  let c : Iic (parameterSupport S) := ⟨σ b.scalar, hbS⟩ ⊓ (⟨σ a.scalar, haS⟩ : Iic (parameterSupport S))ᶜ
  have hc : c ∈ H := (H).inf_mem hbH ((H).compl_mem haH)
  have he : c.1 = d := by
    change σ b.scalar ⊓ (parameterSupport S ⊓ (σ a.scalar)ᶜ) = d
    rw [← inf_assoc, inf_eq_left.mpr hbS]
  have hdb : d ≤ σ b.scalar := inf_le_left
  have hdH : (⟨d, hdb⟩ : Iic (σ b.scalar)) ∈ supportRatioAlgebra S b := by
    rw [htrace]
    refine ⟨c, hc, Subtype.ext ?_⟩
    rw [relativeEventRestriction_val, he, inf_eq_right.mpr hdb]
  apply anchorConditionalLaw_eq_const_of_disjoint b hdb _ (supportRatioAlgebra_countablyClosed S b) hdH
  intro i
  exact (disjoint_compl_left : Disjoint (σ a.scalar)ᶜ (σ a.scalar)).mono inf_le_right
    ((mem_principalBand_iff_support_le a (v i)).mp (hv i))

end
end NakanoLattices.BooleanNakanoSpace
