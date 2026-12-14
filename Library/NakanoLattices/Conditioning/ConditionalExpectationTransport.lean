import NakanoLattices.Conditioning.ConditionalExpectation
import NakanoFoundations.BooleanOrderIso

/-! Transport of conditional expectation by an isomorphism of the original events. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

local notation "joinSeq" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Mass" A => BooleanSigmaMeasureData A (fun a : ℕ → A => ⨆ n, a n)
local notation "Scalar" A => IntrinsicRationalScalar A ⊥ ⊤
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso

/-- The image of a conditioning algebra has the original countable joins. -/
theorem IsCountableSupClosed.map_orderIso (j : C ≃o D) {H : BooleanSubalgebra C}
    (hH : IsCountableSupClosed joinSeq H) :
    IsCountableSupClosed joinSeq (H.map (booleanHomOfOrderIso j)) := by
  intro f hf
  have hmem (n : ℕ) : j.symm (f n) ∈ H := by
    obtain ⟨a, ha, h⟩ := hf n
    change j a = f n at h
    rwa [← h, j.symm_apply_apply]
  refine ⟨⨆ n, j.symm (f n), hH _ hmem, ?_⟩
  change j (⨆ n, j.symm (f n)) = ⨆ n, f n
  rw [j.leftOrdContinuous.map_iSup]
  simp only [j.apply_symm_apply]

theorem booleanScalarBoundedBy_transport (j : C ≃o D) {f : Scalar C} {M : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f) : BooleanScalarBoundedBy M (liftScalar j f) := by
  have hc (r : ℝ) : liftScalar j (booleanScalarConst joinSeq joinLUB r) =
      booleanScalarConst joinSeq joinLUB r := by
    apply IntrinsicRationalScalar.ext
    intro q
    rw [intrinsicScalarOrderIsoOfBooleanIso_cut, booleanScalarConst_cut, booleanScalarConst_cut]
    split <;> simp
  constructor
  · rw [← hc]
    exact (liftScalar j).monotone hf.1
  · rw [← hc]
    exact (liftScalar j).monotone hf.2

/-- A mass-preserving Boolean isomorphism preserves signed integration
on corresponding events. -/
theorem booleanSignedEventIntegral_transport (μ : Mass C) (ν : Mass D)
    (j : C ≃o D) (hj : ∀ a, ν.mass (j a) = μ.mass a) (f : Scalar C) (a : C) :
    booleanSignedEventIntegral ν (liftScalar j f) (j a) = booleanSignedEventIntegral μ f a := by
  let J := intrinsicScalarMap (booleanHomOfOrderIso j) (booleanHomOfOrderIso_continuous j)
  have hw (g : Scalar C) :
      booleanWeightedEventMass joinSeq joinLUB ν (J g) (j a) =
        booleanWeightedEventMass joinSeq joinLUB μ g a := by
    rw [booleanWeightedEventMass_eq_lintegral, booleanWeightedEventMass_eq_lintegral]
    apply lintegral_congr
    intro t
    rw [intrinsicScalarMap_booleanRealCut joinSeq joinSeq joinLUB joinLUB
      (booleanHomOfOrderIso j) (booleanHomOfOrderIso_continuous j)]
    change ν.mass (j a ⊓ j ((booleanScalarReal joinSeq joinLUB g).cut t)) = _
    rw [← map_inf, hj]
  have hn : J (booleanScalarNeg joinSeq joinLUB f) = booleanScalarNeg joinSeq joinLUB (J f) := by
    unfold booleanScalarNeg
    exact intrinsicScalarMap_jointBorelApply joinSeq joinSeq joinLUB joinLUB
      (booleanHomOfOrderIso j) (booleanHomOfOrderIso_continuous j)
      (fun _ : Fin 1 => f) (fun z => -z 0) (measurable_pi_apply (0 : Fin 1)).neg
  change booleanSignedEventIntegral ν (J f) (j a) = _
  rw [booleanSignedEventIntegral, booleanSignedEventIntegral, ← hn, hw, hw]

private theorem finite_mass_transport (μ : Mass C) (ν : Mass D) (hμ : μ.mass ⊤ ≠ ∞)
    (j : C ≃o D) (hj : ∀ a, ν.mass (j a) = μ.mass a) : ν.mass ⊤ ≠ ∞ := by
  rw [← map_top j, hj]
  exact hμ

/-- The transport clause of Proposition 6.3. The transported expectation
is characterized by the integral tests on the image of the conditioning algebra. -/
theorem booleanConditionalExpectation_transport (μ : Mass C) (ν : Mass D) (hμ : μ.mass ⊤ ≠ ∞)
    (j : C ≃o D) (hj : ∀ a, ν.mass (j a) = μ.mass a)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joinSeq H)
    (f : Scalar C) (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation ν (finite_mass_transport μ ν hμ j hj)
      (H.map (booleanHomOfOrderIso j)) (IsCountableSupClosed.map_orderIso j hH)
      (liftScalar j f) M (booleanScalarBoundedBy_transport j hf) =
    liftScalar j (booleanConditionalExpectation μ hμ H hH f M hf) := by
  let g := booleanConditionalExpectation μ hμ H hH f M hf
  have hg := booleanConditionalExpectation_spec μ hμ H hH f M hf
  have hν := finite_mass_transport μ ν hμ j hj
  have hJ := booleanConditionalExpectation_spec ν hν (H.map (booleanHomOfOrderIso j))
    (IsCountableSupClosed.map_orderIso j hH) (liftScalar j f) M (booleanScalarBoundedBy_transport j hf)
  refine booleanConditionalExpectation_unique ν hν hJ.1
    (booleanScalarBoundedBy_transport j hg.1) hJ.2 ⟨?_, ?_⟩
  · intro q
    exact ⟨g.cut q, hg.2.1 q, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    change booleanSignedEventIntegral ν (liftScalar j g) (j a) =
      booleanSignedEventIntegral ν (liftScalar j f) (j a)
    rw [booleanSignedEventIntegral_transport μ ν j hj, booleanSignedEventIntegral_transport μ ν j hj]
    exact hg.2.2 a ha

end
end NakanoLattices
