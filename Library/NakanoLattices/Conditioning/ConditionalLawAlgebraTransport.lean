import NakanoLattices.Conditioning.ConditionalDistributionAffine
import NakanoLattices.Conditioning.ConditionalExpectationTransport
import NakanoLattices.Conditioning.ConditionalMinimalLaw

/-! The two invariance assertions following Theorem 6.23. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" A => IntrinsicRationalScalar A ⊥ ⊤
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

/-- A positive integrable conditioning density preserves all the test cuts. -/
theorem booleanConditionalQuantileAlgebra_withDensity {n : ℕ} (z : Fin n → Scalar C)
    (g : Scalar C) (hpos : g.cut 0 = ⊤) (hfin : booleanPositiveIntegral joinSeq joinLUB μ g ≠ ∞)
    (hg : ∀ q, g.cut q ∈ H) :
    booleanConditionalQuantileAlgebra (booleanWeightedMeasureDataFull μ g hpos)
      (booleanWeightedMeasureDataFull_finite μ g hpos hfin) H hH z =
      booleanConditionalQuantileAlgebra μ hμ H hH z := by
  simp only [booleanConditionalQuantileAlgebra_eq_testCutClosure,
    booleanConditionalLaw_withDensity μ hμ H hH z g hpos hfin hg]

/-- Boolean isomorphisms carry generated sigma algebras to generated sigma algebras. -/
theorem booleanSigmaClosure_orderIso (j : C ≃o D) {S : Set C} {T : Set D}
    (h : ∀ a, j a ∈ T ↔ a ∈ S) :
    booleanSigmaClosure T = (booleanSigmaClosure S).map (booleanHomOfOrderIso j) := by
  apply le_antisymm
  · apply booleanSigmaClosure_le
      (IsCountableSupClosed.map_orderIso j (booleanSigmaClosure_countableSupClosed S))
    intro b hb
    refine ⟨j.symm b, subset_booleanSigmaClosure ((h _).mp ?_), j.apply_symm_apply b⟩
    rwa [j.apply_symm_apply]
  · have hi : booleanSigmaClosure S ≤ (booleanSigmaClosure T).map (booleanHomOfOrderIso j.symm) := by
      apply booleanSigmaClosure_le
        (IsCountableSupClosed.map_orderIso j.symm (booleanSigmaClosure_countableSupClosed T))
      exact fun a ha => ⟨j a, subset_booleanSigmaClosure ((h a).mpr ha), j.symm_apply_apply a⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, he⟩ := hi ha
    change j.symm b = a at he
    change j a ∈ booleanSigmaClosure T
    rwa [← he, j.apply_symm_apply]

variable (ν : BooleanSigmaMeasureData D (fun a : ℕ → D => ⨆ n, a n))
  (j : C ≃o D) (hj : ∀ a, ν.mass (j a) = μ.mass a)

local notation "K" => H.map (booleanHomOfOrderIso j)
local notation "hK" => IsCountableSupClosed.map_orderIso j hH

/-- Transport of bounded Borel tests follows from joint evaluation and Proposition 6.3. -/
theorem booleanConditionalLaw_transport {ι : Type*} [Countable ι] (z : ι → Scalar C)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    booleanConditionalLaw (fun i => liftScalar j (z i)) ν (by rw [← map_top j, hj]; exact hμ)
      K hK L hL M hM =
      liftScalar j (booleanConditionalLaw z μ hμ H hH L hL M hM) := by
  unfold booleanConditionalLaw
  rw [← booleanConditionalExpectation_transport μ ν hμ j hj H hH]
  apply conditionalExpectation_eq_of_input_eq
  exact (intrinsicScalarMap_jointBorelApply joinSeq joinSeq joinLUB joinLUB
    (booleanHomOfOrderIso j) (booleanHomOfOrderIso_continuous j) z L hL).symm

/-- The image of the original law algebra is exactly the law algebra of the image tuple. -/
theorem booleanConditionalQuantileAlgebra_transport {n : ℕ} (z : Fin n → Scalar C) :
    booleanConditionalQuantileAlgebra ν (by rw [← map_top j, hj]; exact hμ)
      K hK (fun i => liftScalar j (z i)) =
      (booleanConditionalQuantileAlgebra μ hμ H hH z).map (booleanHomOfOrderIso j) := by
  rw [booleanConditionalQuantileAlgebra_eq_testCutClosure,
    booleanConditionalQuantileAlgebra_eq_testCutClosure]
  apply booleanSigmaClosure_orderIso j
  intro a
  simp only [mem_setOf_eq, booleanConditionalLaw_transport μ hμ H hH ν j hj z,
    intrinsicScalarOrderIsoOfBooleanIso_cut, j.injective.eq_iff]

end
end NakanoLattices
