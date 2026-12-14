import NakanoLattices.Conditioning.ConditionalDistribution
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Conditional Borel tests with conditioning-measurable arguments. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

variable {ι κ : Type*} [Countable ι] [Countable κ]

private theorem jointBorel_reindex (u : ι → Scalar) (i : κ → ι) :
    (intrinsicJointBorel joinSeq joinLUB u).comap (fun x j => x (i j))
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (i j)) =
        intrinsicJointBorel joinSeq joinLUB (u ∘ i) := by
  have h (j : κ) : intrinsicJointBorelApply joinSeq joinLUB u (fun x => x (i j))
      (measurable_pi_apply (i j)) = u (i j) :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut joinSeq joinLUB u (i j))
  simpa only [h, Function.comp_def] using
    (intrinsicJointBorel_map joinSeq joinLUB u (fun j x => x (i j))
      (fun j => measurable_pi_apply (i j))).symm

/-- The Borel evaluation of a pair of tuples on the original algebra. -/
def intrinsicPairedBorel (w : ι → Scalar) (z : κ → Scalar) :
    SigmaBooleanEvaluation ((ι → ℝ) × (κ → ℝ)) C joinSeq :=
  (intrinsicJointBorel joinSeq joinLUB (Sum.elim w z)).comap
    (fun x => (x ∘ Sum.inl, x ∘ Sum.inr))
    ((measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j)))

theorem intrinsicPairedBorel_fst (w : ι → Scalar) (z : κ → Scalar) :
    (intrinsicPairedBorel w z).comap Prod.fst measurable_fst =
      intrinsicJointBorel joinSeq joinLUB w :=
  jointBorel_reindex (Sum.elim w z) Sum.inl

theorem intrinsicPairedBorel_snd (w : ι → Scalar) (z : κ → Scalar) :
    (intrinsicPairedBorel w z).comap Prod.snd measurable_snd =
      intrinsicJointBorel joinSeq joinLUB z :=
  jointBorel_reindex (Sum.elim w z) Sum.inr

theorem intrinsicPairedBorel_rectangle (w : ι → Scalar) (z : κ → Scalar)
    {A : Set (ι → ℝ)} {B : Set (κ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (intrinsicPairedBorel w z).value (A ×ˢ B) (hA.prod hB) =
      (intrinsicJointBorel joinSeq joinLUB w).value A hA ⊓
        (intrinsicJointBorel joinSeq joinLUB z).value B hB := by
  let γ := intrinsicJointBorel joinSeq joinLUB (Sum.elim w z)
  have h₁ : Measurable (fun x : (ι ⊕ κ) → ℝ => x ∘ Sum.inl) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i)
  have h₂ : Measurable (fun x : (ι ⊕ κ) → ℝ => x ∘ Sum.inr) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j)
  change γ.value ((fun x => (x ∘ Sum.inl, x ∘ Sum.inr)) ⁻¹' (A ×ˢ B))
    ((h₁.prodMk h₂) (hA.prod hB)) = _
  calc
    _ = γ.value ((fun x => x ∘ Sum.inl) ⁻¹' A ∩ (fun x => x ∘ Sum.inr) ⁻¹' B)
        ((h₁ hA).inter (h₂ hB)) := rfl
    _ = (γ.comap (fun x => x ∘ Sum.inl) h₁).value A hA ⊓
        (γ.comap (fun x => x ∘ Sum.inr) h₂).value B hB :=
      γ.map_inter joinLUB _ _ (h₁ hA) (h₂ hB)
    _ = _ := by
      have hleft : γ.comap (fun x => x ∘ Sum.inl) h₁ = intrinsicJointBorel joinSeq joinLUB w :=
        jointBorel_reindex (Sum.elim w z) Sum.inl
      have hright : γ.comap (fun x => x ∘ Sum.inr) h₂ = intrinsicJointBorel joinSeq joinLUB z :=
        jointBorel_reindex (Sum.elim w z) Sum.inr
      rw [hleft, hright]

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)
  (w : ι → IntrinsicRationalScalar C ⊥ ⊤) (z z' : κ → IntrinsicRationalScalar C ⊥ ⊤)

local notation "evalPair[" z₀ "," L "," hL "]" =>
  IntrinsicRealScalar.toRational (coordinateScalar (intrinsicPairedBorel w z₀) joinLUB L hL)
local notation "Val" => (ι → ℝ) × (κ → ℝ)

/-- Equality on the indicator tests for the second tuple gives equality
of the joint distributions on each original conditioning event. -/
theorem pairedEventDistribution_eq_of_sameConditionalLaw
    (hw : ∀ i q, (w i).cut q ∈ H) (hz : SameBooleanConditionalLaw z μ hμ H hH z')
    (a : C) (ha : a ∈ H) :
    coordinateEventDistribution (intrinsicPairedBorel w z) μ a =
      coordinateEventDistribution (intrinsicPairedBorel w z') μ a := by
  let rectangles : Set (Set Val) :=
    image2 (· ×ˢ ·) {A : Set (ι → ℝ) | MeasurableSet A} {B : Set (κ → ℝ) | MeasurableSet B}
  letI := isFiniteMeasure_coordinateEventDistribution (intrinsicPairedBorel w z) μ hμ a
  refine Measure.ext_of_generateFrom_of_iUnion rectangles (fun _ : ℕ => univ) generateFrom_prod.symm
    isPiSystem_prod ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0, mem_univ x⟩
  · intro _
    exact ⟨univ, mem_setOf_eq.mpr MeasurableSet.univ, univ,
      mem_setOf_eq.mpr MeasurableSet.univ, univ_prod_univ⟩
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA' : MeasurableSet A := hA
    have hB' : MeasurableSet B := hB
    let b := a ⊓ (intrinsicJointBorel joinSeq joinLUB w).value A hA'
    have hb : b ∈ H := H.inf_mem ha (conditioning_jointBorelValue_mem μ hμ H hH w hw hA')
    rw [coordinateEventDistribution_apply _ μ a (hA'.prod hB'),
      coordinateEventDistribution_apply _ μ a (hA'.prod hB'),
      intrinsicPairedBorel_rectangle w z hA' hB', intrinsicPairedBorel_rectangle w z' hA' hB',
      ← inf_assoc, ← inf_assoc]
    have hi := SameBooleanConditionalLaw.indicator z μ hμ H hH hz hB'
    have ht := congrArg (fun u => booleanSignedEventIntegral μ u b) hi
    change booleanSignedEventIntegral μ (booleanConditionalLawIndicator z μ hμ H hH B hB') b =
      booleanSignedEventIntegral μ (booleanConditionalLawIndicator z' μ hμ H hH B hB') b at ht
    rw [booleanConditionalLawIndicator_eventIntegral z μ hμ H hH b hb B hB',
      booleanConditionalLawIndicator_eventIntegral z' μ hμ H hH b hb B hB'] at ht
    exact (ENNReal.toReal_eq_toReal_iff' (booleanMass_ne_top μ hμ _) (booleanMass_ne_top μ hμ _)).mp ht

/-- The nonnegative clause of Lemma 6.6, with extended real integrals.
For any real test, the same formula applies to its positive part. -/
theorem booleanPositiveEventIntegral_eq_of_sameConditionalLaw
    (hw : ∀ i q, (w i).cut q ∈ H) (hz : SameBooleanConditionalLaw z μ hμ H hH z')
    (L : Val → ℝ) (hL : Measurable L) (a : C) (ha : a ∈ H) :
    booleanWeightedEventMass joinSeq joinLUB μ evalPair[z, L, hL] a =
      booleanWeightedEventMass joinSeq joinLUB μ evalPair[z', L, hL] a := by
  unfold booleanWeightedEventMass
  rw [booleanPositiveIntegral_on_coordinate, booleanPositiveIntegral_on_coordinate,
    pairedEventDistribution_eq_of_sameConditionalLaw μ hμ H hH w z z' hw hz a ha]

/-- The bounded signed clause of Lemma 6.6 on every original conditioning event. -/
theorem booleanSignedEventIntegral_eq_of_sameConditionalLaw
    (hw : ∀ i q, (w i).cut q ∈ H) (hz : SameBooleanConditionalLaw z μ hμ H hH z')
    (L : Val → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ))
    (a : C) (ha : a ∈ H) :
    booleanSignedEventIntegral μ evalPair[z, L, hL] a =
      booleanSignedEventIntegral μ evalPair[z', L, hL] a := by
  have hi (u : κ → Scalar) : Integrable L (coordinateEventDistribution (intrinsicPairedBorel w u) μ a) :=
    eventCoordinate_integrable μ hμ _ a hL (coordinate_boundedBy_of_pointwise _ L hL M hM)
  rw [booleanSignedEventIntegral_coordinate _ μ a L hL (hi z),
    booleanSignedEventIntegral_coordinate _ μ a L hL (hi z'),
    pairedEventDistribution_eq_of_sameConditionalLaw μ hμ H hH w z z' hw hz a ha]

/-- Equality of the original signed event tests identifies the conditional
expectations of the two bounded Borel evaluations. -/
theorem booleanConditionalExpectation_eq_of_sameConditionalLaw
    (hw : ∀ i q, (w i).cut q ∈ H) (hz : SameBooleanConditionalLaw z μ hμ H hH z')
    (L : Val → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    booleanConditionalExpectation μ hμ H hH evalPair[z, L, hL] M
      (coordinate_boundedBy_of_pointwise _ L hL M hM) =
    booleanConditionalExpectation μ hμ H hH evalPair[z', L, hL] M
      (coordinate_boundedBy_of_pointwise _ L hL M hM) := by
  have h₁ := booleanConditionalExpectation_spec μ hμ H hH evalPair[z, L, hL] M
    (coordinate_boundedBy_of_pointwise _ L hL M hM)
  have h₂ := booleanConditionalExpectation_spec μ hμ H hH evalPair[z', L, hL] M
    (coordinate_boundedBy_of_pointwise _ L hL M hM)
  refine booleanConditionalExpectation_unique μ hμ h₁.1 h₂.1 h₁.2 ⟨h₂.2.1, ?_⟩
  intro a ha
  rw [h₂.2.2 a ha, booleanSignedEventIntegral_eq_of_sameConditionalLaw μ hμ H hH w z z'
    hw hz L hL M hM a ha]

end
end NakanoLattices
