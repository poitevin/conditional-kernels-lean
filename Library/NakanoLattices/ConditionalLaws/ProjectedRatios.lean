import NakanoLattices.ParameterBands.DefinableClosure
import NakanoLattices.ParameterBands.SupportRatioTransport
import NakanoLattices.Signatures.BooleanNakanoBalls

/-! The ratios and covering anchor of a projected tuple (§8.1). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n)
  (fun _ => isLUB_iSup) x.scalar

/-- Restricting a vector to the anchor band leaves its ratio on that band unchanged. -/
theorem supportRatio_eq_supportRatio_principalProjection (a x : X) (ha : 0 ≤ a) :
    supportRatio a x = supportRatio a (eventProjection (σ a) x) := by
  apply IntrinsicRationalScalar.ext
  intro q
  apply Subtype.ext
  rw [supportRatio_cut_eq_support_posPart a x ha,
    supportRatio_cut_eq_support_posPart a (eventProjection (σ a) x) ha,
    ← support_eventProjection, ← support_eventProjection]
  congr 1
  apply congrArg (fun z : X => z.scalar)
  change eventProjection (σ a) ((x - (q : ℝ) • a) ⊔ 0) =
    eventProjection (σ a) ((eventProjection (σ a) x - (q : ℝ) • a) ⊔ 0)
  simp only [eventProjection_sup, eventProjection_zero, eventProjection_sub,
    eventProjection_smul, eventProjection_idempotent]

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "M" => originalBallStructure (m := μ) L hp
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp

/-- For a nonzero projected finite tuple, a positive definable anchor in the
generated lattice gives exactly the same projections as the parameter band. -/
theorem exists_generatedAnchor_parameterBandProjection
    {κ : Cardinal.{u}} (hsat : IsSaturated (M).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall X r)) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    {ι : Type*} [Finite ι] (v : ι → X)
    (hnz : ∃ i, eventProjection (parameterSupport (realBallParameters A)) (v i) ≠ 0) :
    ∃ a ∈ ClosedBanachSublattice.generated (realBallParameters A),
      0 < a ∧ a ∈ realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A ∧
      ∀ i, eventProjection (σ a) (v i) = eventProjection (parameterSupport (realBallParameters A)) (v i) := by
  let S := realBallParameters A
  let e := parameterSupport S
  let w := fun i => eventProjection e (v i)
  have hw (i : ι) : σ (w i) ≤ e := by
    dsimp only [w]
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨a, ha, ha₀, hcover, hne⟩ := exists_parameterCoveringAnchor S w hw
  refine ⟨a, ha, lt_of_le_of_ne ha₀ (hne hnz).symm,
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ A hA ha, ?_⟩
  intro i
  have hsub : σ a ≤ e := anchorSupport_le_parameterSupport ha
  have hfix : eventProjection (σ a) (w i) = w i :=
    (eventProjection_eq_self_iff _ _).mpr ((mem_principalBand_iff_support_le a (w i)).mp (hcover i))
  have hzero : eventProjection (σ a) (eventProjection eᶜ (v i)) = 0 := by
    apply eventProjection_eq_zero_iff.mpr
    dsimp only
    rw [support_eventProjection, ← inf_assoc, (disjoint_compl_right.mono_left hsub).eq_bot,
      bot_inf_eq]
  calc
    eventProjection (σ a) (v i) =
        eventProjection (σ a) (w i + eventProjection eᶜ (v i)) :=
      congrArg (eventProjection (σ a)) (eventProjection_add_compl e (v i)).symm
    _ = w i := by rw [eventProjection_add, hfix, hzero, add_zero]

end
end NakanoLattices.BooleanNakanoSpace
