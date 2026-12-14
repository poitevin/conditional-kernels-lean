import NakanoLattices.Conditioning.ConditionalDistributionArguments
import NakanoLattices.Conditioning.ConditionalExpectationDensity

/-! Conditioning-measurable affine arguments and change of density. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

variable {ι κ : Type*} [Countable ι] [Countable κ]

private theorem paired_fst_coordinate (w : ι → Scalar) (z : κ → Scalar) (i : ι) :
    (coordinateScalar (intrinsicPairedBorel w z) joinLUB (fun p => p.1 i)
      ((measurable_pi_apply i).comp measurable_fst)).toRational = w i := by
  have h := jointCoordinate_eq w i
  rw [← intrinsicPairedBorel_fst w z] at h
  exact h

private theorem paired_snd_coordinate (w : ι → Scalar) (z : κ → Scalar) (j : κ) :
    (coordinateScalar (intrinsicPairedBorel w z) joinLUB (fun p => p.2 j)
      ((measurable_pi_apply j).comp measurable_snd)).toRational = z j := by
  have h := jointCoordinate_eq z j
  rw [← intrinsicPairedBorel_snd w z] at h
  exact h

/-- The tuple obtained by the same scalar multiplier and a coordinatewise
translation, using the original Boolean scalar operations. -/
def booleanAffineTuple (h : Scalar) (k z : κ → Scalar) (j : κ) : Scalar :=
  booleanScalarAdd joinSeq joinLUB (booleanScalarMul joinSeq joinLUB h (z j)) (k j)

omit [Countable κ] in
private def affineOnValues (p : ((Unit ⊕ κ) → ℝ) × (κ → ℝ)) (j : κ) : ℝ :=
  p.1 (Sum.inl ()) * p.2 j + p.1 (Sum.inr j)

omit [Countable κ] in
private theorem measurable_affineOnValues (j : κ) :
    Measurable (fun p => affineOnValues p j) :=
  (((measurable_pi_apply (Sum.inl ())).comp measurable_fst).mul
    ((measurable_pi_apply j).comp measurable_snd)).add
      ((measurable_pi_apply (Sum.inr j)).comp measurable_fst)

private theorem affineBorel_eq (h : Scalar) (k z : κ → Scalar) :
    intrinsicJointBorel joinSeq joinLUB (booleanAffineTuple h k z) =
      (intrinsicPairedBorel (Sum.elim (fun _ : Unit => h) k) z).comap affineOnValues
        (measurable_pi_iff.mpr measurable_affineOnValues) := by
  let w := Sum.elim (fun _ : Unit => h) k
  let β := intrinsicPairedBorel w z
  have hrow (j : κ) : (coordinateScalar β joinLUB (fun p => affineOnValues p j)
      (measurable_affineOnValues j)).toRational = booleanAffineTuple h k z j := by
    have hv : Measurable (fun p : ((Unit ⊕ κ) → ℝ) × (κ → ℝ) => p.1 (Sum.inl ())) :=
      (measurable_pi_apply _).comp measurable_fst
    have hz : Measurable (fun p : ((Unit ⊕ κ) → ℝ) × (κ → ℝ) => p.2 j) :=
      (measurable_pi_apply _).comp measurable_snd
    have hk : Measurable (fun p : ((Unit ⊕ κ) → ℝ) × (κ → ℝ) => p.1 (Sum.inr j)) :=
      (measurable_pi_apply _).comp measurable_fst
    refine (booleanScalarAdd_coordinate joinSeq joinLUB β _ _ (hv.mul hz) hk).symm.trans ?_
    exact congrArg₂ (booleanScalarAdd joinSeq joinLUB)
      ((booleanScalarMul_coordinate joinSeq joinLUB β _ _ hv hz).symm.trans
        (congrArg₂ (booleanScalarMul joinSeq joinLUB) (paired_fst_coordinate w z (Sum.inl ()))
          (paired_snd_coordinate w z j))) (paired_fst_coordinate w z (Sum.inr j))
  have hr := intrinsicJointBorel_reconstruct joinSeq joinLUB
    (β.comap affineOnValues (measurable_pi_iff.mpr measurable_affineOnValues))
  change intrinsicJointBorel joinSeq joinLUB
    (fun j => (coordinateScalar β joinLUB (fun p => affineOnValues p j)
      (measurable_affineOnValues j)).toRational) = _ at hr
  simpa only [hrow] using hr

variable (μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n))
  (hμ : μ.mass ⊤ ≠ ∞) (H : BooleanSubalgebra C)
  (hH : IsCountableSupClosed (fun a : ℕ → C => ⨆ n, a n) H)

/-- A conditioning-measurable affine transformation depends only on the
conditional law of the input tuple. -/
theorem sameBooleanConditionalLaw_affine (h : Scalar) (k z z' : κ → Scalar)
    (hh : ∀ q, h.cut q ∈ H) (hk : ∀ i q, (k i).cut q ∈ H)
    (hz : SameBooleanConditionalLaw z μ hμ H hH z') :
    SameBooleanConditionalLaw (booleanAffineTuple h k z) μ hμ H hH (booleanAffineTuple h k z') := by
  apply sameBooleanConditionalLaw_of_eventDistributions
  intro a ha
  let w := Sum.elim (fun _ : Unit => h) k
  have hw (i : Unit ⊕ κ) (q : ℚ) : (w i).cut q ∈ H := by
    cases i with
    | inl _ => exact hh q
    | inr i => exact hk i q
  have he := pairedEventDistribution_eq_of_sameConditionalLaw μ hμ H hH w z z' hw hz a ha
  ext D hD
  rw [affineBorel_eq, affineBorel_eq, coordinateEventDistribution_apply _ μ a hD,
    coordinateEventDistribution_apply _ μ a hD]
  have hpre := (measurable_pi_iff.mpr measurable_affineOnValues : Measurable affineOnValues) hD
  exact (coordinateEventDistribution_apply (intrinsicPairedBorel w z) μ a hpre).symm.trans
    ((congrArg (fun ρ : Measure (((Unit ⊕ κ) → ℝ) × (κ → ℝ)) => ρ (affineOnValues ⁻¹' D)) he).trans
      (coordinateEventDistribution_apply (intrinsicPairedBorel w z') μ a hpre))

/-- The bounded Borel test values are unchanged by a strictly positive,
integrable density measurable over the same conditioning algebra. -/
theorem booleanConditionalLaw_withDensity (z : κ → Scalar)
    (g : Scalar) (hpos : g.cut 0 = ⊤) (hfin : booleanPositiveIntegral joinSeq joinLUB μ g ≠ ∞)
    (hg : ∀ q, g.cut q ∈ H) (L : (κ → ℝ) → ℝ) (hL : Measurable L)
    (M : ℝ≥0) (hM : ∀ x, |L x| ≤ (M : ℝ)) :
    booleanConditionalLaw z (booleanWeightedMeasureDataFull μ g hpos)
      (booleanWeightedMeasureDataFull_finite μ g hpos hfin) H hH L hL M hM =
      booleanConditionalLaw z μ hμ H hH L hL M hM :=
  booleanConditionalExpectation_withDensity μ hμ H hH g hpos hfin hg _ M
    (coordinate_boundedBy_of_pointwise _ L hL M hM)

end
end NakanoLattices
