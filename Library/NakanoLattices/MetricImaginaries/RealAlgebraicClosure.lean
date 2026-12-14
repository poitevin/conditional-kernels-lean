import NakanoLattices.MetricImaginaries.CompactRealizations
import NakanoLattices.Nondividing.SmallSets
import NakanoLattices.ParameterBands.DefinableClosureCriterion

/-! Real algebraic closure in the original Boolean Nakano lattice (Lemma 11.2). -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic ContinuousLogic.CompleteTypeSpace
  GurarijBanachLattice MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe v

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local instance realAlgebraicClosureEvents {C : Type*} [CompleteBooleanAlgebra C] (e : C) :
    CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C joins} {p : BooleanNakanoExponent (C := C) joins joinLUB}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x => booleanScalarSupport joins joinLUB (scalar x)

/-- Test the common law on the closed lower ray of the named ratio.
Over the larger algebra its probability is the indicator itself, so the
smaller algebra contains that event and hence its complementary cut. -/
theorem SupportConditionalLawAgreement.cut_mem_of_named
    {A B : Set X} {a u : X} (hu : u ∈ B)
    (hlaw : SupportConditionalLawAgreement A B a (fun _ : Fin 1 => u) (fun _ => u))
    (q : ℚ) : (supportRatio a u).cut q ∈ supportRatioAlgebra A a := by
  let Z := fun _ : Fin 1 => supportRatio a u
  let β := intrinsicJointBorel joins joinLUB Z
  let D := (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Ioi (q : ℝ)
  have hD : MeasurableSet D := measurable_pi_apply 0 measurableSet_Ioi
  let ν := conditionalScaleSupportMeasure a
  have hν := conditionalScaleSupportMeasure_finite a
  let Pr (S : Set X) := booleanEventProbability ν hν (supportRatioAlgebra S a)
    (supportRatioAlgebra_countablyClosed S a)
  have he : β.value Dᶜ hD.compl = ((supportRatio a u).cut q)ᶜ := by
    rw [β.map_compl D hD]
    exact congrArg compl (intrinsicJointBorel_coordinateCut joins joinLUB Z 0 q)
  have hB : β.value Dᶜ hD.compl ∈ supportRatioAlgebra B a := by
    rw [he]
    exact (supportRatioAlgebra B a).compl_mem (subset_booleanSigmaClosure (Or.inr ⟨u, hu, q, rfl⟩))
  have heq : Pr A (β.value Dᶜ hD.compl) =
      booleanScalarIndicator joins joinLUB (β.value Dᶜ hD.compl) := by
    refine Eq.trans ?_ (booleanEventProbability_fix ν hν _ (supportRatioAlgebra_countablyClosed B a) _ hB)
    unfold Pr
    rw [booleanEventProbability_eq_conditionalLawIndicator,
      booleanEventProbability_eq_conditionalLawIndicator]
    exact (hlaw.indicator hD.compl).symm
  have hcut : (Pr A (β.value Dᶜ hD.compl)).cut 0 ∈ supportRatioAlgebra A a :=
    (booleanEventProbability_spec ν hν _ (supportRatioAlgebra_countablyClosed A a) _).2.1 0
  rw [heq, booleanScalarIndicator_cut, he] at hcut
  simpa using (supportRatioAlgebra A a).compl_mem hcut

variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{v}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

local notation "M" => originalBallStructure (m := μ) L hp
local notation "S" => realBallParameters A
local notation "sA" => parameterSupport S
local notation "dclA" => realBallParameters (definableClosure M A)

include hK hM hfull hsat hκ hhom hA

set_option maxHeartbeats 900000 in
/-- Lemma 11.2. First recover the projection by Theorem 9.11, then
apply the same theorem at a covering anchor and recover every ratio cut. -/
theorem mem_definableClosure_of_compact_realizations {r : BallRadius} (u : ClosedBall X r)
    (hc : IsCompact (pointTypeRealizations M A r u)) : u ∈ definableClosure M A r := by
  let B := adjoinRealName (U := M) A (s := r) u
  have hAB : ∀ t, A t ⊆ B t := fun _ _ hx => Or.inl hx
  have huB : u.1 ∈ realBallParameters B := ⟨⟨r, ⟨u, Or.inr rfl⟩⟩, rfl⟩
  have hB := adjoinRealName_small (U := M) hκ hA (s := r) u
  have hnd := self_nondividing_of_compact_realizations hsat hκ hhom hA hc
  obtain ⟨hproj, hlaw⟩ := (realizedType_doesNotDivide_iff_finiteTupleBandLawConditions
    hp hK hM hfull hsat hκ hhom hAB hA hB ((M).toPrestructure.singletonAssignment r u)).mp hnd
  have hAu : eventProjection (sA) u.1 = u.1 :=
    (congrArg Subtype.val (hproj 0)).symm.trans
      ((eventProjection_eq_self_iff _ _).mpr (support_le_parameterSupport huB))
  have hs := (eventProjection_eq_self_iff _ _).mp hAu
  suffices hu : u.1 ∈ dclA by
    apply (ball_mem_definableClosure_iff_mem_fixedRealSublattice hsat hhom hκ.le A hA u).mpr
    exact (realDefinableClosure_eq_fixedRealSublattice hsat hhom hκ.le A hA).le hu
  have hgen := generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA
  by_cases hzero : u.1 = 0
  · rw [hzero]
    exact hgen (ClosedBanachSublattice.generated S).toClosedSubmodule.zero_mem
  obtain ⟨a, haA, ha, hband, hne⟩ :=
    exists_parameterCoveringAnchor S (fun _ : Fin 1 => u.1) (fun _ => hs)
  have hcover := (mem_principalBand_iff_support_le a _).mp (hband 0)
  have hcommon : SupportConditionalLawAgreement S (realBallParameters B) a
      (fun _ : Fin 1 => u.1) (fun _ => u.1) := by
    have h := hlaw a ha (hgen haA) (fun _ => by
      change σ (eventProjection (sA) u.1) ≤ σ a
      rwa [hAu])
    change SupportConditionalLawAgreement S (realBallParameters B) a
      (fun _ : Fin 1 => eventProjection (sA) u.1) (fun _ => eventProjection (sA) u.1) at h
    rwa [hAu] at h
  apply (mem_realDefinableClosure_iff_exists_coveringAnchor hp A hK hM hfull
    hsat hhom hκ hA u.1 hzero).mpr
  refine ⟨mem_eventBand_iff.mpr hs, a, haA, lt_of_le_of_ne ha (hne ⟨0, hzero⟩).symm,
    hband 0, fun q => ?_⟩
  rw [(parameterRatioAlgebra_restrictions S K.compact.measurableSet hfull a haA ha).1]
  exact hcommon.cut_mem_of_named huB q

/-- The two real closures agree, in every ball sort. -/
theorem algebraicClosure_eq_definableClosure :
    algebraicClosure M A = definableClosure M A := by
  funext r
  apply Set.Subset.antisymm _ (definableClosure_subset_algebraicClosure M A r)
  intro u hu
  exact mem_definableClosure_of_compact_realizations hp hK hM hfull hsat hκ hhom hA u
    ((mem_algebraicClosure_iff_isCompact_pointTypeRealizations hsat hhom
      (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ) A hA).mp hu)

end
end NakanoLattices.BooleanNakanoSpace
