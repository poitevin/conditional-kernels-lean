import NakanoLattices.Nondividing.FiniteTupleCriterion
import ConditionalKernelsNondividing.DefinableClosureNondividingSupport

/-! Nondividing of small sets on the original Boolean algebra. -/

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
local notation "Law[" A "," B "," a "](" v ")" =>
  SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B) a
    (fun i => ((proj[A](v)) i).1) (fun i => ((proj[A](v)) i).1)

local instance (e : C) : CompleteBooleanAlgebra (Iic e) := principalIdealCompleteBooleanAlgebra e

/-- Both tests of Theorem 9.11 for a finite tuple. The law is tested at
each covering anchor in real definable closure. A zero anchor is allowed. -/
def FiniteTupleBandLawConditions (A B : Family) {n : ℕ} {Γ : Context (nakanoSignature L) n}
    (v : (P).Assignment Γ) : Prop :=
  (∀ i, (proj[B](v)) i = (proj[A](v)) i) ∧
    ∀ a : X, 0 ≤ a → a ∈ dcl[A] →
      (∀ i, σ ((proj[A](v)) i).1.scalar ≤ σ a.scalar) → Law[A,B,a](v)

section SmallSets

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

/-- The two tests taken together are equivalent to ordinary nondividing
of the tuple type. The covering element can be chosen from the generated lattice. -/
theorem realizedType_doesNotDivide_iff_finiteTupleBandLawConditions
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (v : (P).Assignment Γ) :
    DoesNotDivideOverInExtensions (param[A]) (realizedType P (param[B]) v) ↔
      FiniteTupleBandLawConditions hp A B v := by
  have hs (i : Fin n) : σ ((proj[A](v)) i).1.scalar ≤ s[A] := by
    change σ (eventProjection (s[A]) (v i).1).scalar ≤ s[A]
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨a, haA, ha, hband, _⟩ := exists_parameterCoveringAnchor (realBallParameters A)
    (fun i => ((proj[A](v)) i).1) hs
  have hac (i : Fin n) : σ ((proj[A](v)) i).1.scalar ≤ σ a.scalar :=
    (mem_principalBand_iff_support_le a _).mp (hband i)
  have haD : a ∈ dcl[A] :=
    generated_realBallParameters_subset_realDefinableClosure hsat hhom hκ.le A hA haA
  have criterion := realizedType_doesNotDivide_iff_bandLaw hp hK hM hfull hsat hκ hhom hAB hA hB v
  constructor
  · intro h
    exact ⟨((criterion a ha haD hac).mp h).1,
      fun b hb hbD hbc => ((criterion b hb hbD hbc).mp h).2⟩
  · intro h
    exact (criterion a ha haD hac).mpr ⟨h.1, h.2 a ha haD hac⟩

/-- Corollary 9.12 for any named family. A test of nondividing for the
whole enumeration is equivalent to the geometric tests on its finite selections. -/
theorem familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions
    {Left : BallRadius → Type u} (objects : ∀ r, Left r → (M).Carrier r) :
    FamilyDoesNotDivideOverInExtensions (param[A]) (param[B]) objects ↔
      ∀ {n : ℕ} {Γ : Context (nakanoSignature L) n} (selected : Assignment Left Γ),
        FiniteTupleBandLawConditions hp A B (fun i => objects (Γ i) (selected i)) := by
  rw [familyDoesNotDivideOverInExtensions_iff_finiteSelection]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    realizedType_doesNotDivide_iff_finiteTupleBandLawConditions hp hK hM hfull hsat hκ hhom hAB hA hB _

omit hAB hA in
/-- At a definable denominator, adjoining the definable vectors adds no
events to the conditioning algebra on the weighted support. -/
theorem supportRatioAlgebra_eq_of_definableClosure
    (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[B]) :
    supportRatioAlgebra (realBallParameters closed[B]) a = supportRatioAlgebra (realBallParameters B) a := by
  obtain ⟨_, htrace⟩ := supportRatioAlgebra_eq_trace_of_definableAnchor hp B hK hM hfull
    hsat hhom hκ hB a ha haD
  apply le_antisymm
  · apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed (realBallParameters B) a)
    rintro c (hc | ⟨b, hb, q, rfl⟩)
    · exact subset_booleanSigmaClosure (Or.inl hc)
    · rw [htrace]
      exact supportRatio_cut_mem_of_definableDenominator hp B hK hM hfull hsat hhom hκ hB a b haD hb q
  · exact supportRatioAlgebra_mono a (realBallParameters_mono (subset_definableClosure M B))

omit hA in
/-- Neither geometric test changes when the larger parameter family is
replaced with its definable closure. Smallness is used for the original families. -/
theorem finiteTupleBandLawConditions_iff_definableClosure_right
    {n : ℕ} {Γ : Context (nakanoSignature L) n} (v : (P).Assignment Γ) :
    FiniteTupleBandLawConditions hp A B v ↔ FiniteTupleBandLawConditions hp A closed[B] v := by
  have hs : s[closed[B]] = s[B] :=
    (parameterSupport_realDefinableClosure hp B hK hM hsat hhom hκ hB).1
  unfold FiniteTupleBandLawConditions
  rw [hs]
  apply and_congr_right
  intro _
  have hlaw (a : X) (ha : 0 ≤ a) (haD : a ∈ dcl[A])
      (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) (R : NNReal) (hR : ∀ z, |F z| ≤ (R : ℝ)) :
      supportConditionalLaw (realBallParameters closed[B]) a (fun i => ((proj[A](v)) i).1) F hF R hR =
      supportConditionalLaw (realBallParameters B) a (fun i => ((proj[A](v)) i).1) F hF R hR := by
    have haB : a ∈ dcl[B] := realBallParameters_mono (definableClosure_mono M hAB) haD
    have h := supportRatioAlgebra_eq_of_definableClosure hp hK hM hfull hsat hκ hhom hB a ha haB
    unfold supportConditionalLaw
    congr 1
  exact ⟨fun h a ha haD hc F hF R hR => (hlaw a ha haD F hF R hR).trans (h a ha haD hc F hF R hR),
    fun h a ha haD hc F hF R hR => (hlaw a ha haD F hF R hR).symm.trans (h a ha haD hc F hF R hR)⟩

/-- Corollary 9.12 after adjoining definable closure on both sides. The
original smaller base stays fixed and the tuples range over dcl(A ∪ S). -/
theorem familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions_definableClosure
    (S : Family) :
    FamilyDoesNotDivideOverInExtensions (param[A]) (param[B]) (param[S]) ↔
      ∀ {n : ℕ} {Γ : Context (nakanoSignature L) n}
        (selected : Assignment (Names[closed[fun r => A r ∪ S r]]) Γ),
        FiniteTupleBandLawConditions hp A closed[B]
          (fun i => param[closed[fun r => A r ∪ S r]] (Γ i) (selected i)) := by
  refine (familyDoesNotDivideOverInExtensions_iff_left_definableClosure_of_small_defining_family
    («X» := S) hAB hsat hhom hκ hA hB).trans ?_
  refine (familyDoesNotDivideOverInExtensions_iff_finiteTupleBandLawConditions hp hK hM hfull
    hsat hκ hhom hAB hA hB _).trans ?_
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    finiteTupleBandLawConditions_iff_definableClosure_right hp hK hM hfull hsat hκ hhom hAB hB _

end SmallSets

end
end NakanoLattices.BooleanNakanoSpace
