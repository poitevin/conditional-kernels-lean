import NakanoLattices.ConditionalLaws.Support
import NakanoLattices.Conditioning.ConditionalAdjoinTuple

/-! Adjoining a ratio tuple to the original conditioning algebra (Lemma 8.7). -/

namespace NakanoLattices.BooleanNakanoSpace

open Set
open scoped NNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p)

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "ν" => conditionalScaleSupportMeasure a
local notation "hν" => conditionalScaleSupportMeasure_finite a
local instance adjoinedRatioAlgebraIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

theorem supportRatioAlgebra_mono {A B : Set X} (hAB : A ⊆ B) :
    supportRatioAlgebra A a ≤ supportRatioAlgebra B a := by
  apply booleanSigmaClosure_le (supportRatioAlgebra_countablyClosed B a)
  rintro _ (h | ⟨b, hb, q, rfl⟩)
  · exact subset_booleanSigmaClosure (Or.inl h)
  · exact subset_booleanSigmaClosure (Or.inr ⟨b, hAB hb, q, rfl⟩)

variable {ι : Type*} [Countable ι] (u : ι → BooleanNakanoSpace μ p)

local notation "Z" => (fun i : ι => supportRatio a (u i))

/-- Adding tuple coordinates to the parameters adjoins their ratio cuts
to the conditioning algebra on the original weighted support. -/
theorem supportRatioAlgebra_union_range (A : Set X) :
    supportRatioAlgebra (A ∪ range u) a = booleanAdjoinTuple Z (supportRatioAlgebra A a) := by
  apply le_antisymm
  · apply booleanSigmaClosure_le (booleanAdjoinTuple_countableSupClosed Z _)
    rintro _ (h | ⟨b, hb | ⟨i, rfl⟩, q, rfl⟩)
    · exact le_booleanAdjoinTuple Z (supportRatioAlgebra A a) (subset_booleanSigmaClosure (Or.inl h))
    · exact le_booleanAdjoinTuple Z (supportRatioAlgebra A a)
        (subset_booleanSigmaClosure (Or.inr ⟨b, hb, q, rfl⟩))
    · exact booleanAdjoinTuple_cut_mem Z (supportRatioAlgebra A a) i q
  · refine (booleanAdjoinTuple_le_iff Z ν hν (supportRatioAlgebra_countablyClosed _ a)).mpr ⟨?_, ?_⟩
    · exact supportRatioAlgebra_mono a subset_union_left
    · intro i q
      exact subset_booleanSigmaClosure (Or.inr ⟨u i, Or.inr (mem_range_self i), q, rfl⟩)

variable {A B : Set (BooleanNakanoSpace μ p)}

local notation "H₁" => supportRatioAlgebra A a
local notation "H₂" => supportRatioAlgebra B a
local notation "CE₁" => booleanConditionalExpectation ν hν H₁ (supportRatioAlgebra_countablyClosed A a)
local notation "CE₂" => booleanConditionalExpectation ν hν H₂ (supportRatioAlgebra_countablyClosed B a)

/-- The two conditional laws agree exactly when the two conditional
expectations agree on all bounded scalars measurable after adjoining the tuple. -/
theorem supportConditionalLaw_agreement_iff_adjoined (hAB : A ⊆ B) :
    (∀ (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)),
      supportConditionalLaw B a u L hL M hM = supportConditionalLaw A a u L hL M hM) ↔
    ∀ (F : IntrinsicRationalScalar (Iic e) ⊥ ⊤) (M : ℝ≥0) (hF : BooleanScalarBoundedBy M F),
      (∀ q, F.cut q ∈ supportRatioAlgebra (A ∪ range u) a) → CE₂ F M hF = CE₁ F M hF := by
  rw [supportRatioAlgebra_union_range a u A]
  exact booleanConditionalLawAgreement_iff_adjoinTuple Z ν hν H₁ H₂
    (supportRatioAlgebra_countablyClosed A a) (supportRatioAlgebra_countablyClosed B a)
    (supportRatioAlgebra_mono a hAB)

/-- Law agreement passes to any tuple whose ratios are measurable in
the adjoined algebra. -/
theorem supportConditionalLaw_agreement_of_adjoinedRatioCuts (hAB : A ⊆ B)
    (h : BooleanConditionalLawAgreement Z ν hν H₁ H₂
      (supportRatioAlgebra_countablyClosed A a) (supportRatioAlgebra_countablyClosed B a))
    {J : Type*} [Countable J] (v : J → X)
    (hv : ∀ i q, (supportRatio a (v i)).cut q ∈ supportRatioAlgebra (A ∪ range u) a) :
    BooleanConditionalLawAgreement (fun i => supportRatio a (v i)) ν hν H₁ H₂
      (supportRatioAlgebra_countablyClosed A a) (supportRatioAlgebra_countablyClosed B a) := by
  intro L hL M hM
  let w (i : J) := supportRatio a (v i)
  let β := intrinsicJointBorel (fun f : ℕ → Iic e => ⨆ i, f i) joinLUB w
  let F := (coordinateScalar β joinLUB L hL).toRational
  have hF : BooleanScalarBoundedBy M F := coordinate_boundedBy_of_pointwise β L hL M hM
  have hcuts (q : ℚ) : F.cut q ∈ supportRatioAlgebra (A ∪ range u) a :=
    conditioning_jointBorelValue_mem ν hν _ (supportRatioAlgebra_countablyClosed _ a) w hv
      (hL measurableSet_Ioi)
  exact (supportConditionalLaw_agreement_iff_adjoined a u hAB).mp h F M hF hcuts

end
end NakanoLattices.BooleanNakanoSpace
