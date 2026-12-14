import NakanoLattices.ConditionalLaws.DefinableLawAgreement
import NakanoLattices.Nondividing.SmallSets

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

local notation "X" => BooleanNakanoSpace μ p
local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "Family" => (∀ r, Set (ClosedBall X r))
local notation "Names[" A "]" => LiftedSubsetNames M A
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "proj[" A "](" v ")" => fun i => projectBall (s[A]) (v i)
local notation "σ" => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "eval" => booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "closed[" A "]" => ContinuousLogic.definableClosure M A
variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)


local instance paperAdjoinIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e
local notation "S[" A "]" => realBallParameters A
local notation "H[" A "]" => parameterRatioAlgebra S[A] K.compact.measurableSet
local notation "Hc[" A "]" => completeParameterRatioAlgebra S[A] K.compact.measurableSet

include hK hM hfull hsat hκ hhom hB

/-- On a definable support the complete and countably closed traces coincide.
Pass to the definable hull where the denominator belongs to the generating set. -/
theorem paper_definable_trace (a : X) (ha : 0 ≤ a) (hd : a ∈ dcl[B]) :
    ∃ he : σ a.scalar ≤ s[B],
      restrictBooleanSubalgebra he H[B] = supportRatioAlgebra S[B] a ∧
      restrictBooleanSubalgebra he Hc[B] = supportRatioAlgebra S[B] a := by
  obtain ⟨he, ht⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp B
    hK hM hfull hsat hhom hκ hB a ha hd
  obtain ⟨hs, _, hh⟩ := parameterRatioAlgebras_realDefinableClosure hp B
    hK hM hfull hsat hhom hκ hB
  have hg : a ∈ ClosedBanachSublattice.generated dcl[B] :=
    ClosedBanachSublattice.subset_generated _ hd
  refine ⟨he, ht.symm, ?_⟩
  rw [← hh, restrictBooleanSubalgebra_restrict,
    (parameterRatioAlgebra_restrictions dcl[B] K.compact.measurableSet hfull a hg ha).2]
  exact supportRatioAlgebra_eq_of_definableClosure hp hK hM hfull hsat hκ hhom hB a ha hd

include hAB in
set_option maxHeartbeats 1500000 in
/-- Theorem 5.8. B names A together with the coordinates of u. The last
conclusion restricts the ratio h/g to the intersection of the supports. -/
theorem paper_adjoined_algebra {n : ℕ} (u : Fin n → X) (hu : S[B] = S[A] ∪ range u)
    (a : X) (ha : 0 ≤ a) (hd : a ∈ dcl[A]) :
    let G := booleanAdjoinTuple (fun i => supportRatio a (u i)) (supportRatioAlgebra S[A] a)
    ∃ he : σ a.scalar ≤ s[B],
      restrictBooleanSubalgebra he H[B] = G ∧ restrictBooleanSubalgebra he Hc[B] = G ∧
      (∀ h ∈ dcl[B], ∀ q : ℚ, (supportRatio a h).cut q ∈ G) ∧
      (∀ g ∈ dcl[B], ∀ h ∈ dcl[B], ∀ q : ℚ,
        relativeEventRestriction (inf_le_right : σ a.scalar ⊓ σ g.scalar ≤ σ g.scalar)
          ((supportRatio g h).cut q) ∈ restrictBooleanSubalgebra inf_le_left G) := by
  intro G
  have haB : a ∈ dcl[B] := realBallParameters_mono (definableClosure_mono M hAB) hd
  obtain ⟨he, ht, hc⟩ := paper_definable_trace hp hK hM hfull hsat hκ hhom hB a ha haB
  have hG : supportRatioAlgebra S[B] a = G := by
    rw [hu, supportRatioAlgebra_union_range]
  refine ⟨he, ht.trans hG, hc.trans hG, ?_, ?_⟩
  · intro h hh q
    rw [← hG, ← ht]
    exact supportRatio_cut_mem_of_definableDenominator hp B hK hM hfull hsat hhom hκ hB
      a h haB hh q
  · intro g hg h hh q
    have hgB := mem_eventBand_iff.mp
      (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ B hhom hB hg)
    rw [← hG, ← ht, restrictBooleanSubalgebra_restrict,
      ← restrictBooleanSubalgebra_restrict inf_le_right hgB]
    exact ⟨_, supportRatio_cut_mem_of_definableDenominator hp B hK hM hfull hsat hhom hκ hB
      g h hg hh q, rfl⟩

end
end NakanoLattices.BooleanNakanoSpace
