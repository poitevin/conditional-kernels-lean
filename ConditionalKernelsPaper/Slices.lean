import ConditionalKernelsPaper.Stationarity
import NakanoLattices.CanonicalBases.SliceCriterion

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
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "S[" A "]" => realBallParameters A
local notation "s[" A "]" => parameterSupport S[A]
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "slice[" A "," f "," t "]" => conditionalSlice S[A] f (t.1 : ℝ) t.2.1 t.2.2
local notation "param[" A "]" => liftedSubsetParameter M A
variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A B : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)} (hAB : ∀ r, A r ⊆ B r)
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)
  (hB : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) B r) < κ)

  (hD : Cardinal.mk (Σ s, LiftedSubsetNames
    (CountableImaginaryFamily.universalStructure (originalBallStructure (m := μ) L hp))
    (CountableImaginaryFamily.universalAlgebraicBase (originalBallStructure (m := μ) L hp) A) s) < κ)

include hK hM hfull hsat hκ hhom hAB hA hB hD

open CountableImaginaryFamily CountableDefinableMetricQuotientFamily

local notation "V" => universalStructure M
local notation "D" => universalAlgebraicBase M A
local notation "NF[" Δ "](" v ")" =>
  ∃ Q : OverModel (V).toPrestructure (Sum.inl ∘ Δ),
    IsInvariantOver (liftedSubsetParameter V D) Q ∧
    parameterRestriction (param[B]) P (fun _ a => a)
      (restrictRealType (family P) (distances P) (approximates P) Q) = realizedType P (param[B]) v


/-- Theorem 9.3. -/
theorem paper_nonforking_iff_latticeTermSlices (v : (P).Assignment Γ) :
    let same := ∀ {r : BallRadius} (τ : Term (nakanoSignature L) Γ r) (t : Levels),
      slice[B,(τ.realize P v).1,t] = slice[A,(τ.realize P v).1,t]
    let definable := ∀ {r : BallRadius} (τ : Term (nakanoSignature L) Γ r) (t : Levels),
      slice[B,(τ.realize P v).1,t] ∈ dcl[A]
    (NF[Γ](v) ↔ same) ∧ (same ↔ definable) := by
  letI : Nonempty (nakanoSignature L).SortType := ⟨(1 : BallRadius)⟩
  have h := realizedType_doesNotDivide_iff_latticeTermSlices hp hK hM hfull hsat hκ hhom hAB hA hB v
  have he := paper_nonforking_iff_nondividing hsat hhom hκ
    (originalBallStructure_hasStableFormulas hp hM) hA hB hD (realizedType P (param[B]) v)
  exact ⟨he.trans h.1, h.2⟩

/-- Theorem 9.3. -/
theorem paper_nonforking_iff_rationalLinearSlices (v : (P).Assignment Γ) :
    let f := fun q => rationalLinearVector q (fun i => (v i).1)
    let same := ∀ q (t : Levels), slice[B,f q,t] = slice[A,f q,t]
    let definable := ∀ q (t : Levels), slice[B,f q,t] ∈ dcl[A]
    (NF[Γ](v) ↔ same) ∧ (same ↔ definable) := by
  letI : Nonempty (nakanoSignature L).SortType := ⟨(1 : BallRadius)⟩
  have h := realizedType_doesNotDivide_iff_rationalLinearSlices hp hK hM hfull hsat hκ hhom hAB hA hB v
  have he := paper_nonforking_iff_nondividing hsat hhom hκ
    (originalBallStructure_hasStableFormulas hp hM) hA hB hD (realizedType P (param[B]) v)
  exact ⟨he.trans h.1, h.2⟩

/-- Theorem 9.3. -/
theorem paper_nonforking_iff_identitySlices
    {Δ : Context (nakanoSignature L) 1} (v : (P).Assignment Δ) :
    let same := ∀ t : Levels, slice[B,(v 0).1,t] = slice[A,(v 0).1,t]
    let definable := ∀ t : Levels, slice[B,(v 0).1,t] ∈ dcl[A]
    (NF[Δ](v) ↔ same) ∧ (same ↔ definable) := by
  letI : Nonempty (nakanoSignature L).SortType := ⟨(1 : BallRadius)⟩
  have h := realizedType_doesNotDivide_iff_identitySlices hp hK hM hfull hsat hκ hhom hAB hA hB v
  have he := paper_nonforking_iff_nondividing hsat hhom hκ
    (originalBallStructure_hasStableFormulas hp hM) hA hB hD (realizedType P (param[B]) v)
  exact ⟨he.trans h.1, h.2⟩

end
end NakanoLattices.BooleanNakanoSpace
