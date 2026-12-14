import ConditionalKernelsPaper.Stationarity
import ConditionalKernelsPaper.Geometry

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

local instance paperExtensionIdeal (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)
  (hD : Cardinal.mk (Σ s, LiftedSubsetNames
    (CountableImaginaryFamily.universalStructure (originalBallStructure (m := μ) L hp))
    (CountableImaginaryFamily.universalAlgebraicBase (originalBallStructure (m := μ) L hp) A) s) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB hD

set_option maxHeartbeats 1700000 in
/-- Theorem 7.6, identification of the specified extension. -/
theorem geometricExtension_iff_nondividing (π : tpSpace[A]) (t : tpSpace[B]) :
    PreservesBandAndLaw hp A B π t ↔
      subsetRestriction hAB t = π ∧ DoesNotDivideOverInExtensions (param[A]) t := by
  letI : Nonempty (nakanoSignature L).SortType := ⟨(1 : BallRadius)⟩
  obtain ⟨E, hE, hu⟩ := existsUnique_geometricExtension hp hK hM hfull hsat hκ hhom hAB hA hB π
  obtain ⟨v, w, a, hv, hw, ha, haA, hc, he⟩ := hE
  obtain ⟨q, hq⟩ := exists_globalBandLawType hp hK hM hsat hκ hhom A hA a ha haA v hc
  have hinv := hq.isInvariantOver hp hK hM hfull hsat hκ hhom A hA a ha haA v hc
  have hqB : restrict[B] q = E := (hq B hAB hB w he).trans hw
  have hsub : subsetRestriction hAB E = π :=
    (congrArg (subsetRestriction hAB) hw.symm).trans
      ((parameterRestriction_realizedType (subsetNameInclusion hAB) P (param[B]) w).trans
        ((Subtype.ext (realizedCompleteTypeProfile_eq_iff.mpr he.1).symm).trans hv))
  have hqA : restrict[A] q = π := (subsetRestriction_restrictGlobal hAB q).symm.trans
    ((congrArg (subsetRestriction hAB) hqB).trans hsub)
  have hs := (CountableImaginaryFamily.paper_stationarity hsat hhom hκ
    (originalBallStructure_hasStableFormulas hp hM) hAB hA hB hD hinv).2.2
  constructor
  · intro ht
    have hr := (congrArg (subsetRestriction hAB) (hu t ht)).trans hsub
    exact ⟨hr, (hs t (hr.trans hqA.symm)).mpr ((hu t ht).trans hqB.symm)⟩
  · rintro ⟨hr, hnd⟩
    exact ⟨v, w, a, hv, hw.trans ((hs t (hr.trans hqA.symm)).mp hnd |>.trans hqB).symm,
      ha, haA, hc, he⟩

theorem paper_unique_nondividing (π : tpSpace[A]) :
    ∃! t : tpSpace[B], subsetRestriction hAB t = π ∧
      DoesNotDivideOverInExtensions (param[A]) t := by
  simp only [← geometricExtension_iff_nondividing hp hK hM hfull hsat hκ hhom hAB hA hB hD π]
  exact existsUnique_geometricExtension hp hK hM hfull hsat hκ hhom hAB hA hB π

/-- Test the specified extension using the given tuple twice. -/
theorem paper_generatedAnchor
    (v : (P).Assignment Γ) (a : X) (ha : 0 ≤ a)
    (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (hcover : ∀ i, σ ((proj[A](v)) i).1 ≤ σ a) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      (∀ i, (proj[B](v)) i = (proj[A](v)) i) ∧ Law[A,B,a](v) := by
  have hsub : subsetRestriction hAB (tp[B](v)) = tp[A](v) :=
    parameterRestriction_realizedType (subsetNameInclusion hAB) P (param[B]) v
  refine (and_iff_right hsub).symm.trans
    ((geometricExtension_iff_nondividing hp hK hM hfull hsat hκ hhom hAB hA hB hD _ _).symm.trans ?_)
  exact ⟨fun he => (he.realizations hp hK hM hfull hsat hκ hhom hAB hA hB
    (v := v) (w := v) rfl rfl a ha haA).2,
    fun h => ⟨v, v, a, rfl, rfl, ha, haA, hcover, fun _ => Iff.rfl, h⟩⟩

/-- Theorem 7.6 at any covering anchor in definable closure. -/
theorem paper_definableAnchor
    (v : (P).Assignment Γ) (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[A])
    (hcover : ∀ i, σ ((proj[A](v)) i).1 ≤ σ a) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      (∀ i, (proj[B](v)) i = (proj[A](v)) i) ∧ Law[A,B,a](v) := by
  have hs (i : Fin n) : σ ((proj[A](v)) i).1 ≤ s[A] := by
    change σ (eventProjection (s[A]) (v i).1) ≤ s[A]
    dsimp only
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨b, hbA, hb, hbcover, _⟩ := exists_parameterCoveringAnchor (realBallParameters A)
    (fun i => ((proj[A](v)) i).1) hs
  have hc (i : Fin n) : σ ((proj[A](v)) i).1 ≤ σ b :=
    (mem_principalBand_iff_support_le b _).mp (hbcover i)
  have hbD : b ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA hbA
  exact (paper_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB hD v b hb hbA hc).trans
    (and_congr Iff.rfl (supportConditionalLawAgreement_self_iff_changeDefinableAnchor
      hp hK hM hfull hsat hκ hhom hAB hA hB v b a hb ha hbD haD hc hcover))

/-- With a zero smaller-band tuple, the equality of projections is the
entire nondividing criterion. -/
theorem paper_zeroProjection
    (v : (P).Assignment Γ) (hz : ∀ i, ((proj[A](v)) i).1 = 0) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      ∀ i, (proj[B](v)) i = (proj[A](v)) i := by
  have hcover (i : Fin n) : σ ((proj[A](v)) i).1 ≤ σ (0 : X) := by rw [hz i]
  refine (paper_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB hD v 0 le_rfl
      (ClosedBanachSublattice.generated (realBallParameters A)).toClosedSubmodule.zero_mem hcover).trans ?_
  exact and_iff_left (lawAgreement_zeroAnchor (realBallParameters A) (realBallParameters B) _ _)

/-- Example 7.7. Zero projection on B is disjointness from its band. -/
theorem paper_emptyBase (h : ∀ r, A r = ∅) (v : (P).Assignment Γ) :
    DoesNotDivideOverInExtensions (param[A]) (tp[B](v)) ↔
      ∀ i, ((proj[B](v)) i).1 = 0 := by
  have he : realBallParameters A = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨⟨r, b⟩, rfl⟩
    exact (show b.1 ∈ (∅ : Set (ClosedBall X r)) from h r ▸ b.2).elim
  have hs : s[A] = ⊥ := by rw [he]; exact iSup_eq_bot.mpr (fun x => x.2.elim)
  have hz (i : Fin n) : ((proj[A](v)) i).1 = 0 := by
    change eventProjection (s[A]) (v i).1 = 0
    rw [hs]
    exact eventProjection_eq_zero_iff.mpr (bot_inf_eq _)
  refine (paper_zeroProjection hp hK hM hfull hsat hκ hhom hAB hA hB hD v hz).trans ?_
  exact ⟨fun heq i => (congrArg Subtype.val (heq i)).trans (hz i),
    fun hzero i => Subtype.ext ((hzero i).trans (hz i).symm)⟩

end
end NakanoLattices.BooleanNakanoSpace
