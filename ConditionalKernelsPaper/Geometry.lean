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

local instance (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

/-- Definition 6.3 on complete types. We use witnesses here. The lemma
below recovers the assertion for every realization and covering anchor.
At zero the anchor can be taken to be zero and its law is automatic. -/
def PreservesBandAndLaw (A B : Family) (π : tpSpace[A]) (t : tpSpace[B]) : Prop :=
  ∃ (v w : (P).Assignment Γ) (a : X), tp[A](v) = π ∧ tp[B](w) = t ∧ 0 ≤ a ∧
    a ∈ ClosedBanachSublattice.generated (realBallParameters A) ∧
    (∀ i, σ ((proj[A](v)) i).1 ≤ σ a) ∧ IsBandLawExtension hp A B a v w

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) p.scalar).value
    K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB

set_option maxHeartbeats 1800000 in
theorem PreservesBandAndLaw.realizations {π : tpSpace[A]} {t : tpSpace[B]}
    (ht : PreservesBandAndLaw hp A B π t)
    {v w : (P).Assignment Γ} (hv : tp[A](v) = π) (hw : tp[B](w) = t)
    (a : X) (ha : 0 ≤ a) (haA : a ∈ ClosedBanachSublattice.generated (realBallParameters A)) :
    IsBandLawExtension hp A B a v w := by
  obtain ⟨y, z, b, hy, hz, hb, hbA, hc, he⟩ := ht
  have htA : TypeEq[A](y,v) :=
    realizedCompleteTypeProfile_eq_iff.mp (congrArg Subtype.val (hy.trans hv.symm))
  have htB : TypeEq[B](z,w) :=
    realizedCompleteTypeProfile_eq_iff.mp (congrArg Subtype.val (hz.trans hw.symm))
  have haD : a ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haA
  have hbD : b ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA hbA
  have hyz := bandLawExtension_changeAnchor hp hK hM hsat hκ hhom A B hA hB hfull hAB
    b a hb ha hbD haD hc he
  have hproj := ((parameterizedSameType_iff_parameterBandProjections hp A hM hhom hκ.le hA
    y v).mp htA).1
  have hlaw := sameSupportLaw_of_parameterizedSameType hp A hK hM hfull hsat hhom hκ hA
    a ha haD _ _ hproj
  have hvz : IsBandLawExtension hp A B a v z :=
    ⟨fun φ => (htA φ).symm.trans (he.1 φ), he.2.1,
      fun F hF R hR => (hyz.2.2 F hF R hR).trans (hlaw F hF R hR)⟩
  exact hvz.of_sameType_over_largerBase hp hK hM hfull hsat hκ hhom hAB hB ha haA htB

set_option maxHeartbeats 1500000 in
/-- Theorem 6.4. The construction and uniqueness here precede stationarity. -/
theorem existsUnique_geometricExtension (π : tpSpace[A]) :
    ∃! t : tpSpace[B], PreservesBandAndLaw hp A B π t := by
  obtain ⟨v, hv⟩ := realizedType_surjective_of_isSaturated hsat (param[A]) hA π
  have hs (i : Fin n) : σ ((proj[A](v)) i).1 ≤ s[A] := by
    change σ (eventProjection (s[A]) (v i).1) ≤ s[A]
    dsimp only
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨a, haA, ha, hc, _⟩ := exists_parameterCoveringAnchor (realBallParameters A)
    (fun i => ((proj[A](v)) i).1) hs
  have hcover (i : Fin n) : σ ((proj[A](v)) i).1 ≤ σ a :=
    (mem_principalBand_iff_support_le a _).mp (hc i)
  obtain ⟨w, hw, hu⟩ := exists_unique_bandLawExtension hp hK hM hsat hκ hhom A B hA hB hAB
    a ha haA v hcover
  refine ⟨tp[B](w), ⟨v, w, a, hv, rfl, ha, haA, hcover, hw⟩, ?_⟩
  intro t ht
  obtain ⟨z, hz⟩ := realizedType_surjective_of_isSaturated hsat (param[B]) hB t
  have he := ht.realizations hp hK hM hfull hsat hκ hhom hAB hA hB hv hz a ha haA
  exact hz.symm.trans (Subtype.ext (realizedCompleteTypeProfile_eq_iff.mpr (hu z he)).symm)

end
end NakanoLattices.BooleanNakanoSpace
