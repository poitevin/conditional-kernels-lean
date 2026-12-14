import NakanoLattices.ParameterBands.DefinableRatioNecessity
import NakanoLattices.ParameterBands.DefinableSupport

/-! The covering-anchor characterization of real definable closure (Theorem 7.15). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {L : LanguageParameters} {K : CompactNakanoRange} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → _ => ⨆ n, f n) (fun _ => isLUB_iSup)

variable (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "S" => realBallParameters A
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet

/-- A nonzero real vector is definable precisely when it lies in the parameter
band and its ratio at some positive covering anchor is measurable over the trace. -/
theorem mem_realDefinableClosure_iff_exists_coveringAnchor
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (f : X) (hf₀ : f ≠ 0) :
    f ∈ dcl ↔
      f ∈ (eventBand (μ := μ) (p := p) (parameterSupport S) : Set X) ∧
        ∃ (a : X) (ha : a ∈ ClosedBanachSublattice.generated S),
          0 < a ∧ f ∈ principalBand a ∧
            ∀ r, (supportRatio a f).cut r ∈ restrictBooleanSubalgebra
              (anchorSupport_le_parameterSupport ha) H := by
  constructor
  · intro hf
    have hband := realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA hf
    obtain ⟨a, ha, ha₀, hcover, hne⟩ := exists_parameterCoveringAnchor S (fun _ : Unit => f)
      (fun _ => mem_eventBand_iff.mp hband)
    refine ⟨hband, a, ha, lt_of_le_of_ne ha₀ (hne ⟨(), hf₀⟩).symm, ?_, ?_⟩
    · exact hcover ()
    · exact supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
        a ha₀ ha f hf
  · rintro ⟨_, a, ha, ha₀, hf, hcuts⟩
    exact realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le A hA
      K.compact.measurableSet hfull a f ha₀.le ha hf hcuts

/-- For a vector in the parameter band, measurability at every positive
covering anchor is also sufficient. The covering lemma supplies such an anchor. -/
theorem mem_realDefinableClosure_iff_forall_coveringAnchors
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (eval p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (f : X) (hf₀ : f ≠ 0) :
    f ∈ dcl ↔
      f ∈ (eventBand (μ := μ) (p := p) (parameterSupport S) : Set X) ∧
        ∀ (a : X) (ha : a ∈ ClosedBanachSublattice.generated S),
          0 < a → f ∈ principalBand a →
            ∀ r, (supportRatio a f).cut r ∈ restrictBooleanSubalgebra
              (anchorSupport_le_parameterSupport ha) H := by
  constructor
  · intro hf
    refine ⟨realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA hf,
      fun a ha ha₀ _ => ?_⟩
    exact supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA
      a ha₀.le ha f hf
  · rintro ⟨hband, hcuts⟩
    obtain ⟨a, ha, ha₀, hcover, hne⟩ := exists_parameterCoveringAnchor S (fun _ : Unit => f)
      (fun _ => mem_eventBand_iff.mp hband)
    exact realDefinableClosure_of_measurable_supportRatio hp hsat hhom hκ.le A hA
      K.compact.measurableSet hfull a f ha₀ ha (hcover ())
      (hcuts a ha (lt_of_le_of_ne ha₀ (hne ⟨(), hf₀⟩).symm) (hcover ()))

end
end NakanoLattices.BooleanNakanoSpace
