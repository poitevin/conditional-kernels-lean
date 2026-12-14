import ConditionalKernelsPaper.Extension

/-! Theorem 1.3 (thm:intro-main) of Independence and canonical bases in atomless Nakano lattices.
The ambient monster is expressed by the manuscript's original Boolean ball
structure. Parameter sets are sorted by balls, as in the real language. -/

namespace ConditionalKernelsPaper
open NakanoLattices NakanoLattices.BooleanNakanoSpace ConditionalKernelsNondividing
  ContinuousLogic ContinuousLogic.CompleteTypeSpace GurarijBanachLattice
  Nakano.ContinuousLogic Set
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
local notation "param[" A "]" => liftedSubsetParameter M A
local notation "s[" A "]" => parameterSupport (realBallParameters A)
local notation "proj[" A "](" v ")" => fun i => (projectBall (s[A]) (v i)).1
local notation "σ" => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)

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

/-- The smaller projection may vanish. Otherwise the law can be tested at
any nonzero positive covering element in the generated closed sublattice. -/
theorem nondividing {n : ℕ} (Γ : Context (nakanoSignature L) n) :
    (∀ v : (P).Assignment Γ,
      DoesNotDivideOverInExtensions (param[A]) (realizedType P (param[B]) v) ↔
        (∀ i, (proj[B](v)) i = (proj[A](v)) i) ∧
        ((∃ i, (proj[A](v)) i ≠ 0) →
          ∀ a ∈ ClosedBanachSublattice.generated (realBallParameters A), 0 ≤ a → a ≠ 0 →
            (∀ i, σ ((proj[A](v)) i).scalar ≤ σ a.scalar) →
            SupportConditionalLawAgreement (realBallParameters A) (realBallParameters B)
              a (proj[A](v)) (proj[A](v)))) ∧
    (∀ π : CompleteTypeSpace P (param[A]) Γ, ∃! t : CompleteTypeSpace P (param[B]) Γ,
      subsetRestriction hAB t = π ∧ DoesNotDivideOverInExtensions (param[A]) t) := by
  refine ⟨?_, paper_unique_nondividing hp hK hM hfull hsat hκ hhom hAB hA hB hD⟩
  intro v
  by_cases hz : ∀ i, (proj[A](v)) i = 0
  · rw [paper_zeroProjection hp hK hM hfull hsat hκ hhom
      hAB hA hB hD v hz]
    exact ⟨fun h => ⟨fun i => congrArg Subtype.val (h i),
      fun ⟨i, hi⟩ => (hi (hz i)).elim⟩, fun h i => Subtype.ext (h.1 i)⟩
  have hn := not_forall.mp hz
  have hs (i : Fin n) : σ ((proj[A](v)) i).scalar ≤ s[A] := by
    change σ (eventProjection (s[A]) (v i).1).scalar ≤ s[A]
    rw [support_eventProjection]
    exact inf_le_left
  obtain ⟨a, haA, ha, hband, hne⟩ :=
    exists_parameterCoveringAnchor (realBallParameters A) (proj[A](v)) hs
  have hc (i : Fin n) : σ ((proj[A](v)) i).scalar ≤ σ a.scalar :=
    (mem_principalBand_iff_support_le a _).mp (hband i)
  have criterion := paper_generatedAnchor
    hp hK hM hfull hsat hκ hhom hAB hA hB hD v
  constructor
  · intro h
    exact ⟨fun i => congrArg Subtype.val (((criterion a ha haA hc).mp h).1 i),
      fun _ b hbB hb _ hcover => ((criterion b hb hbB hcover).mp h).2⟩
  · rintro ⟨he, hlaw⟩
    exact (criterion a ha haA hc).mpr
      ⟨fun i => Subtype.ext (he i), hlaw hn a haA ha (hne hn) hc⟩

end
end ConditionalKernelsPaper
