import NakanoLattices.CanonicalBases.RealBaseAlgebra
import NakanoLattices.CanonicalBases.SmallestRealBase

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {n : ℕ}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "Rel[" b "]" => IntrinsicRationalScalar (Iic (σ (b).scalar)) ⊥ ⊤
local notation "ν[" b "]" => conditionalScaleSupportMeasure b
local notation "hν[" b "]" => conditionalScaleSupportMeasure_finite b
local notation "H[" S "," b "]" => supportRatioAlgebra S b
local notation "hH[" S "," b "]" => supportRatioAlgebra_countablyClosed S b
local notation "proj[" S "]" => eventProjection (parameterSupport S)
local notation "Z[" b "," u "]" => fun i => supportRatio b (u i)
local notation "Q[" S "," b "]" => booleanConditionalLowerQuantile ν[b] hν[b] H[S,b] hH[S,b]
local notation "Levels" => {t : ℚ // 0 < (t : ℝ) ∧ (t : ℝ) < 1}
local notation "slice[" S "," f "," t "]" => conditionalSlice S f (t.1 : ℝ) t.2.1 t.2.2
local notation "weightModular[" b "]" => fun h =>
  booleanNakanoModular joins joinLUB ν[b] h (conditionalScaleSupportExponent b)

local instance paperBaseIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e
variable {L : LanguageParameters} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  {Γ : Context (nakanoSignature L) n}

local notation "Model" => originalBallStructure (m := μ) L hp
local notation "P" => (Model).toPrestructure
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "bound" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "diffBound" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl[" A "]" => realDefinableClosure («Θ» := Θ) (hbound := bound) (hdiff := diffBound) A
local notation "S[" A "]" => realBallParameters A

variable {K : CompactNakanoRange} (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
  (hM : (atomlessCompactRangeTheory L K).Models (originalBallStructure (m := μ) L hp).toPrestructure)
  (hfull : (booleanScalarEvaluation (fun f : ℕ → C => ⨆ j, f j) (fun _ => isLUB_iSup)
    p.scalar).value K.values K.compact.measurableSet = ⊤)
  {κ : Cardinal.{u}} (hsat : IsSaturated (originalBallStructure (m := μ) L hp).toPrestructure κ)
  (hκ : Cardinal.aleph0 < κ) (hhom : IsStronglyHomogeneous (originalBallStructure (m := μ) L hp) κ)
  {A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r)}
  (hA : Cardinal.mk (Σ r, LiftedSubsetNames (originalBallStructure (m := μ) L hp) A r) < κ)

include hK hM hfull hsat hκ hhom hA

open ContinuousLogic.CompleteTypeSpace
local notation "param[" A "]" => liftedSubsetParameter Model A
local notation "tp[" A "](" v ")" => realizedType P (param[A]) v

/-- Proposition 9.6. Identify the least real base itself with the
integrable products on the single support of the sum of the slices. -/
theorem paper_least_weighted_base
    (hD : Cardinal.mk (Σ r, LiftedSubsetNames Model (definableClosure Model A) r) < κ)
    (v : (P).Assignment Γ)
    (e : ℕ → Fin n × Levels) (he : Function.Surjective e)
    (hu : ∃ i, proj[S[A]] (v i).1 ≠ 0) :
    let b := coordinateSliceSupportSum S[A] (fun i => (v i).1) e
    let W := {f : X | ∃ h : Rel[b],
      (∀ r : ℚ, h.cut r ∈ exponentAndSliceLawAlgebra S[A] b (fun i => proj[S[A]] (v i).1)) ∧
      weightModular[b] h < ⊤ ∧ f.scalar = fromSupportScalar b h}
    dcl[fullTermSliceParameters hp A v] = W ∧
      dcl[rationalLinearSliceParameters hp A v] = W ∧
      IsLeast {V : Set X | V ⊆ dcl[A] ∧ dcl[ballParametersOfVectors V] = V ∧
        DoesNotDivideOverInExtensions (param[ballParametersOfVectors V]) (tp[definableClosure Model A](v))} W := by
  intro b W
  have hr : dcl[rationalLinearSliceParameters hp A v] = W :=
    (realSliceBase_eq_weightedProducts hp hK hM hfull hsat hκ hhom hA v e he hu).2.2.2.2
  have hf := (realDefinableClosure_fullTermSliceParameters_eq_rationalLinear
    hp hK hM hfull hsat hκ hhom hA hD v).trans hr
  refine ⟨hf, hr, ?_⟩
  rw [← hf]
  exact isLeast_realDefinablyClosed_nondividingBase hp hK hM hfull hsat hκ hhom hA hD v

end
end NakanoLattices.BooleanNakanoSpace
