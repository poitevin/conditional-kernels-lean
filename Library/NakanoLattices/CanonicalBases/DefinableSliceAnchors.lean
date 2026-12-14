import NakanoLattices.CanonicalBases.SliceAnchorChange
import NakanoLattices.ConditionalLaws.DefinableAnchorDensity
import NakanoLattices.ConditionalLaws.DefinableLawTrace

/-! Independence of the choice of a definable covering anchor. -/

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
local instance sliceDefinableAnchorIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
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
private theorem definableAnchors_sliceOverlap
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a b : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl) (hb : b ∈ dcl) :
    let d := σ a.scalar ⊓ σ b.scalar
    let hda : d ≤ σ a.scalar := inf_le_left
    let hdb : d ≤ σ b.scalar := inf_le_right
    (⟨d, hda⟩ : Iic (σ a.scalar)) ∈ supportRatioAlgebra S a ∧
      (⟨d, hdb⟩ : Iic (σ b.scalar)) ∈ supportRatioAlgebra S b ∧
      restrictBooleanSubalgebra hdb (supportRatioAlgebra S b) =
        restrictBooleanSubalgebra hda (supportRatioAlgebra S a) ∧
      (∀ q, (booleanScalarRestrict d (divS b.scalar a.scalar)).cut q ∈
        restrictBooleanSubalgebra hda (supportRatioAlgebra S a)) ∧
      ∀ q, (booleanScalarRestrict d p.scalar).cut q ∈
        restrictBooleanSubalgebra hda (supportRatioAlgebra S a) := by
  intro d hda hdb
  obtain ⟨hd, hdH, ht, he⟩ := definableAnchorOverlap_conditioning hp A
    hK hM hfull hsat hhom hκ hA a b ha₀ hb₀ ha hb
  obtain ⟨haS, haH⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  obtain ⟨hbS, hbH⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA b hb₀ hb
  have haTrace : restrictBooleanSubalgebra hda (supportRatioAlgebra S a) = restrictBooleanSubalgebra hd H := by
    rw [haH, restrictBooleanSubalgebra_restrict]
  have hbTrace : restrictBooleanSubalgebra hdb (supportRatioAlgebra S b) = restrictBooleanSubalgebra hd H := by
    rw [hbH, restrictBooleanSubalgebra_restrict]
  refine ⟨?_, ?_, hbTrace.trans haTrace.symm, ?_, ?_⟩
  · rw [haH]
    exact ⟨⟨d, hd⟩, hdH, Subtype.ext (inf_eq_right.mpr hda)⟩
  · rw [hbH]
    exact ⟨⟨d, hd⟩, hdH, Subtype.ext (inf_eq_right.mpr hdb)⟩
  · simpa only [haTrace] using ht
  · simpa only [haTrace] using he

/-- The change of anchor for Proposition 10.2, using the overlap and trace
guarantees from Chapter 8. -/
theorem conditionalSliceAtAnchor_eq_of_definableAnchors
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a b v : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ∈ dcl) (hb : b ∈ dcl)
    (hva : σ v.scalar ≤ σ a.scalar) (hvb : σ v.scalar ≤ σ b.scalar)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSliceAtAnchor S a v hva t ht₀ ht₁ = conditionalSliceAtAnchor S b v hvb t ht₀ ht₁ := by
  obtain ⟨hda, hdb, htrace, ht, he⟩ := definableAnchors_sliceOverlap hp A
    hK hM hfull hsat hhom hκ hA a b ha₀ hb₀ ha hb
  exact conditionalSliceAtAnchor_eq_of_overlap S a b v ha₀ hb₀ hva hvb inf_le_left inf_le_right
    hda hdb htrace ht he t ht₀ ht₁

/-- Any nonnegative definable covering anchor computes the chosen slice. -/
theorem conditionalSlice_eq_at_definableAnchor
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a f : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ dcl)
    (hu : σ (eventProjection (parameterSupport S) f).scalar ≤ σ a.scalar)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    conditionalSlice S f t ht₀ ht₁ =
      conditionalSliceAtAnchor S a (eventProjection (parameterSupport S) f) hu t ht₀ ht₁ := by
  obtain ⟨b, hb, hb₀, hcover, _, h⟩ := conditionalSlice_exists_generatedAnchor S f t ht₀ ht₁
  have hbD : b ∈ dcl := @generated_realBallParameters_subset_realDefinableClosure
    (BooleanNakanoSpace μ p) inferInstance inferInstance inferInstance inferInstance
    Lang Θ bound diffBound κ hsat hhom hκ.le A hA b hb
  exact h.trans (conditionalSliceAtAnchor_eq_of_definableAnchors hp A hK hM hfull hsat hhom hκ hA
    b a _ hb₀ ha₀ hbD ha hcover hu t ht₀ ht₁)

end
end NakanoLattices.BooleanNakanoSpace
