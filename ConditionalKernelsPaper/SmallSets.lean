import ConditionalKernelsPaper.Extension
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

  (hD : Cardinal.mk (Σ s, LiftedSubsetNames
    (CountableImaginaryFamily.universalStructure (originalBallStructure (m := μ) L hp))
    (CountableImaginaryFamily.universalAlgebraicBase (originalBallStructure (m := μ) L hp) A) s) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB hD

/-- The two tests taken together are equivalent to ordinary nondividing
of the tuple type. The covering element can be chosen from the generated lattice. -/
theorem paper_finiteTuple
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
  have criterion := paper_definableAnchor hp hK hM hfull hsat hκ hhom hAB hA hB hD v
  constructor
  · intro h
    exact ⟨((criterion a ha haD hac).mp h).1,
      fun b hb hbD hbc => ((criterion b hb hbD hbc).mp h).2⟩
  · intro h
    exact (criterion a ha haD hac).mpr ⟨h.1, h.2 a ha haD hac⟩

/-- Finite character for any named family. A test of nondividing for the
whole enumeration is equivalent to the geometric tests on its finite selections. -/
theorem paper_family
    {Left : BallRadius → Type u} (objects : ∀ r, Left r → (M).Carrier r) :
    FamilyDoesNotDivideOverInExtensions (param[A]) (param[B]) objects ↔
      ∀ {n : ℕ} {Γ : Context (nakanoSignature L) n} (selected : Assignment Left Γ),
        FiniteTupleBandLawConditions hp A B (fun i => objects (Γ i) (selected i)) := by
  rw [familyDoesNotDivideOverInExtensions_iff_finiteSelection]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    paper_finiteTuple hp hK hM hfull hsat hκ hhom hAB hA hB hD _

/-- Theorem 8.2 with B = A ∪ Z and selections in dcl(A ∪ S). -/
theorem paper_smallSets
    (S : Family) :
    FamilyDoesNotDivideOverInExtensions (param[A]) (param[B]) (param[S]) ↔
      ∀ {n : ℕ} {Γ : Context (nakanoSignature L) n}
        (selected : Assignment (Names[closed[fun r => A r ∪ S r]]) Γ),
        FiniteTupleBandLawConditions hp A B
          (fun i => param[closed[fun r => A r ∪ S r]] (Γ i) (selected i)) := by
  refine (familyDoesNotDivideOverInExtensions_iff_left_definableClosure_of_small_defining_family
    («X» := S) hAB hsat hhom hκ hA hB).trans ?_
  exact paper_family hp hK hM hfull hsat hκ hhom hAB hA hB hD _

end
end NakanoLattices.BooleanNakanoSpace
