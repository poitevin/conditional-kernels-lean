import NakanoLattices.ConditionalLaws.DefinableLawTrace
import NakanoLattices.ConditionalLaws.Support
import NakanoLattices.ParameterBands.InvariantEvents

/-! The rescaled conditional test values belong to the real definable closure. -/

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
local notation "mulS" => booleanScalarMul joins joinLUB
local instance definableLawValuesIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

/-- A bounded relative scalar is returned to the original lattice by
zero extension and multiplication by the anchor. -/
def boundedSupportProduct (a : BooleanNakanoSpace μ p)
    (f : IntrinsicRationalScalar (Iic (σ a.scalar)) ⊥ ⊤) (R : ℝ≥0)
    (hf : BooleanScalarBoundedBy R f) : BooleanNakanoSpace μ p :=
  boundedScalarProduct a (intrinsicScalarZeroExtend (σ a.scalar) f) R (bounded_zeroExtend hf)

variable {Lang : LanguageParameters} {K : CompactNakanoRange}
  (hp : (2 : ℝ≥0∞) ^ p.upper ≤ Lang.k₀) (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "Model" => originalBallStructure (m := μ) Lang hp
local notation "P" => (Model).toPrestructure
local notation "S" => realBallParameters A
local notation "s" => parameterSupport S
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) Lang hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) Lang hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A

set_option maxHeartbeats 1000000 in
/-- On a definable support, a bounded multiplier for the local algebra
extends to a bounded multiplier for the global parameter algebra. -/
theorem boundedSupportProduct_mem_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ dcl)
    (f : IntrinsicRationalScalar (Iic (σ a.scalar)) ⊥ ⊤) (R : ℝ≥0) (hf : BooleanScalarBoundedBy R f)
    (hcuts : ∀ r, f.cut r ∈ supportRatioAlgebra S a) : boundedSupportProduct a f R hf ∈ dcl := by
  obtain ⟨he, heH⟩ := support_mem_parameterRatioAlgebra_of_realDefinableClosure hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  let e := σ a.scalar
  let E : Iic s := ⟨e, he⟩
  let F := intrinsicScalarZeroExtend e f
  let ψ := booleanScalarRestrict s F
  have hψ := booleanScalarBoundedBy_restrict s (bounded_zeroExtend hf)
  have hψH (r : ℚ) : ψ.cut r ∈ H := by
    have hcu := hcuts r
    rw [htrace] at hcu
    obtain ⟨c, hc, heq⟩ := hcu
    have hfc : e ⊓ c.1 = (f.cut r).1 := congrArg Subtype.val heq
    have hcut : ψ.cut r = (E ⊓ c) ⊔ (if r < 0 then Eᶜ else ⊥) := by
      apply Subtype.ext
      change s ⊓ (intrinsicScalarZeroExtend e f).cut r = _
      rw [intrinsicScalarZeroExtend_cut]
      by_cases hr : r < 0
      · rw [if_pos hr, if_pos hr]
        change s ⊓ ((f.cut r).1 ⊔ eᶜ) = (e ⊓ c.1) ⊔ (s ⊓ eᶜ)
        rw [inf_sup_left, inf_eq_right.mpr ((f.cut r).2.trans he), hfc]
      · rw [if_neg hr, if_neg hr, sup_bot_eq, sup_bot_eq]
        change s ⊓ (f.cut r).1 = e ⊓ c.1
        rw [inf_eq_right.mpr ((f.cut r).2.trans he), hfc]
    rw [hcut]
    exact (H).sup_mem ((H).inf_mem heH hc) (by split; exact (H).compl_mem heH; exact (H).bot_mem)
  have hrestrict : intrinsicScalarRestrict s F = ψ :=
    (booleanScalarRestrict_eq_intrinsicScalarRestrict s F).symm
  have hext : intrinsicScalarZeroExtend s ψ = F := by
    rw [← hrestrict, intrinsicScalarZeroExtend_restrict_eq_iff]
    intro r
    change (intrinsicScalarZeroExtend e f).cut r ⊓ sᶜ = _
    rw [intrinsicScalarZeroExtend_cut, inf_sup_right]
    have hbot : (f.cut r).1 ⊓ sᶜ = ⊥ :=
      (disjoint_compl_right.mono_left ((f.cut r).2.trans he)).eq_bot
    rw [hbot, bot_sup_eq]
    by_cases hr : r < 0
    · rw [if_pos hr, if_pos hr, inf_eq_right.mpr (compl_le_compl he)]
    · rw [if_neg hr, if_neg hr, bot_inf_eq]
  have hv : boundedParameterProduct S a ψ R hψ = boundedSupportProduct a f R hf := by
    apply ext
    change mulS a.scalar (intrinsicScalarZeroExtend s ψ) = mulS a.scalar F
    rw [hext]
  rw [← hv]
  exact realDefinableClosure_mapsTo_boundedMultiplier hp A hK hM hfull hsat hhom hκ hA ψ R hψ hψH ha

/-- The rescaled output of every bounded Borel law test is definable over
the parameters. -/
theorem supportConditionalLaw_rescaled_mem_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ dcl)
    {ι : Type*} [Countable ι] (v : ι → BooleanNakanoSpace μ p)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (R : ℝ≥0) (hR : ∀ z, |L z| ≤ (R : ℝ)) :
    let f := supportConditionalLaw S a v L hL R hR
    let hf := booleanConditionalLaw_bounded (fun i => supportRatio a (v i))
      (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
      (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a) L hL R hR
    boundedSupportProduct a f R hf.1 ∈ dcl := by
  intro f hf
  exact boundedSupportProduct_mem_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA a ha₀ ha f R hf.1 hf.2

/-- Each component indexed by a local conditioning event belongs to the
real definable closure of the parameters. -/
theorem supportConditionalLaw_component_mem_realDefinableClosure
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ Lang.k₀)
    (hM : (atomlessCompactRangeTheory Lang K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value
      K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{u}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous Model κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames Model A r) < κ)
    (a : BooleanNakanoSpace μ p) (ha₀ : 0 ≤ a) (ha : a ∈ dcl)
    (c : Iic (σ a.scalar)) (hc : c ∈ supportRatioAlgebra S a) : eventProjection c.1 a ∈ dcl := by
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp A
    hK hM hfull hsat hhom hκ hA a ha₀ ha
  exact (definableAnchor_event_invariance hp A hK hM hfull hsat hhom hκ hA a ha₀ ha c).1.mp (htrace ▸ hc)

end
end NakanoLattices.BooleanNakanoSpace
