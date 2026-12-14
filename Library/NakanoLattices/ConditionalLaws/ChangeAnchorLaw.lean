import NakanoLattices.ConditionalLaws.SupportLawRestriction
import NakanoLattices.Conditioning.ConditionalDistributionArguments

/-! Changing the ratios in a conditional law on the original overlap. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "divS" => booleanScalarDiv joins joinLUB
local instance changeAnchorLawIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

private theorem jointBorel_divisor {ι : Type*} [Countable ι] (z : ι → Scalar) (t : Scalar) :
    intrinsicJointBorel joins joinLUB (fun i => divS (z i) t) =
      (intrinsicPairedBorel (fun _ : Unit => t) z).comap
        (fun xy i => xy.2 i / xy.1 ())
        (measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp measurable_snd).div
            ((measurable_pi_apply ()).comp measurable_fst)) := by
  let w := fun _ : Unit => t
  let β := intrinsicPairedBorel w z
  let T (xy : (Unit → ℝ) × (ι → ℝ)) := xy.1 ()
  let U (i : ι) (xy : (Unit → ℝ) × (ι → ℝ)) := xy.2 i
  have hT : Measurable T := (measurable_pi_apply ()).comp measurable_fst
  have hU (i : ι) : Measurable (U i) := (measurable_pi_apply i).comp measurable_snd
  have et : (coordinateScalar β joinLUB T hT).toRational = t := by
    have h := jointCoordinate_eq w ()
    rw [← intrinsicPairedBorel_fst w z] at h
    exact h
  have eu (i : ι) : (coordinateScalar β joinLUB (U i) (hU i)).toRational = z i := by
    have h := jointCoordinate_eq z i
    rw [← intrinsicPairedBorel_snd w z] at h
    exact h
  let F (xy : (Unit → ℝ) × (ι → ℝ)) (i : ι) := U i xy / T xy
  have hF : Measurable F := measurable_pi_iff.mpr fun i => (hU i).div hT
  have hquot (i : ι) : (coordinateScalar (β.comap F hF) joinLUB (Function.eval i)
      (measurable_pi_apply i)).toRational = divS (z i) t := by
    change (coordinateScalar β joinLUB (fun x => U i x / T x) ((hU i).div hT)).toRational = _
    rw [← et, ← eu i, booleanScalarDiv_coordinate]
  simpa only [hquot] using intrinsicJointBorel_reconstruct joins joinLUB (β.comap F hF)

/-- Dividing a tuple by a fixed conditioning-measurable scalar depends
only on the old conditional law. -/
theorem sameBooleanConditionalLaw_divisor (μ : BooleanSigmaMeasureData C joins) (hμ : μ.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra C) (hH : IsCountableSupClosed joins H) {ι : Type*} [Countable ι]
    (z z' : ι → Scalar) (t : Scalar) (ht : ∀ q, t.cut q ∈ H)
    (h : SameBooleanConditionalLaw z μ hμ H hH z') :
    SameBooleanConditionalLaw (fun i => divS (z i) t) μ hμ H hH (fun i => divS (z' i) t) := by
  apply sameBooleanConditionalLaw_of_eventDistributions
  intro c hc
  let w := fun _ : Unit => t
  let F (xy : (Unit → ℝ) × (ι → ℝ)) (i : ι) := xy.2 i / xy.1 ()
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_snd).div ((measurable_pi_apply ()).comp measurable_fst)
  have hpair := pairedEventDistribution_eq_of_sameConditionalLaw μ hμ H hH w z z'
    (fun _ => ht) h c hc
  ext D hD
  rw [jointBorel_divisor z t, jointBorel_divisor z' t,
    coordinateEventDistribution_apply _ μ c hD, coordinateEventDistribution_apply _ μ c hD]
  change μ.mass (c ⊓ (intrinsicPairedBorel w z).value (F ⁻¹' D) (hF hD)) =
    μ.mass (c ⊓ (intrinsicPairedBorel w z').value (F ⁻¹' D) (hF hD))
  rw [← coordinateEventDistribution_apply _ μ c (hF hD), hpair,
    coordinateEventDistribution_apply _ μ c (hF hD)]

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a b : BooleanNakanoSpace μ p) {d : C}

local notation "supportOf" => fun x : BooleanNakanoSpace μ p => booleanScalarSupport joins joinLUB x.scalar
local notation "eₐ" => supportOf a
local notation "eᵦ" => supportOf b
local notation "relJoins" => fun f : ℕ → Iic d => ⨆ n, f n
local notation "t" => booleanScalarRestrict d (divS b.scalar a.scalar)

set_option maxHeartbeats 800000 in
/-- The new law on a common conditioning event is obtained by evaluating
the test at the old tuple divided by the anchor quotient, using the old
weight there. -/
theorem anchorConditionalLaw_changeAnchor (ha : d ≤ eₐ) (hb : d ≤ eᵦ)
    (Hₐ : BooleanSubalgebra (Iic eₐ)) (Hᵦ : BooleanSubalgebra (Iic eᵦ))
    (hHₐ : IsCountableSupClosed (fun f : ℕ → Iic eₐ => ⨆ n, f n) Hₐ)
    (hHᵦ : IsCountableSupClosed (fun f : ℕ → Iic eᵦ => ⨆ n, f n) Hᵦ)
    (hd : (⟨d, hb⟩ : Iic eᵦ) ∈ Hᵦ)
    (htrace : restrictBooleanSubalgebra hb Hᵦ = restrictBooleanSubalgebra ha Hₐ)
    (ht : ∀ q, (t).cut q ∈ restrictBooleanSubalgebra ha Hₐ)
    (hp : ∀ q, (booleanScalarRestrict d p.scalar).cut q ∈ restrictBooleanSubalgebra ha Hₐ)
    {ι : Type*} [Countable ι] (u : ι → BooleanNakanoSpace μ p)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ z, |L z| ≤ (M : ℝ)) :
    intrinsicScalarOrderIsoOfBooleanIso (nestedRelativeOrderIso hb)
      (booleanScalarRestrict (⟨d, hb⟩ : Iic eᵦ) (booleanConditionalLaw (fun i => supportRatio b (u i))
        (conditionalScaleSupportMeasure b) (conditionalScaleSupportMeasure_finite b) Hᵦ hHᵦ L hL M hM)) =
      booleanConditionalLaw (fun i => booleanScalarDiv relJoins joinLUB
          (booleanScalarRestrict d (divS (u i).scalar a.scalar)) t)
        (anchorWeightOn a ha) (anchorWeightOn_finite a ha) (restrictBooleanSubalgebra ha Hₐ)
        (restrictBooleanSubalgebra_countablyClosed ha Hₐ hHₐ) L hL M hM := by
  let H := restrictBooleanSubalgebra ha Hₐ
  let hH := restrictBooleanSubalgebra_countablyClosed ha Hₐ hHₐ
  let Z := fun i => booleanScalarDiv relJoins joinLUB (booleanScalarRestrict d (divS (u i).scalar a.scalar)) t
  let β := intrinsicJointBorel relJoins joinLUB Z
  have hr := anchorConditionalLaw_restrict b hb Hᵦ hHᵦ hd u L hL M hM
  have hZ : (fun i => booleanScalarRestrict d (divS (u i).scalar b.scalar)) = Z :=
    funext fun i => restrictedRatio_changeAnchor a b ha (u i)
  rw [hr]
  simp only [hZ, htrace]
  exact booleanConditionalExpectation_changeAnchor a b ha hb H hH
    (anchorRatioDensity_cut_mem a b ha H hH ht hp) _ M
    (coordinate_boundedBy_of_pointwise β L hL M hM)

/-- A ratio restricts to zero on any event disjoint from its numerator. -/
theorem restrictedRatio_eq_zero_of_disjoint (u : BooleanNakanoSpace μ p)
    (hu : Disjoint d (supportOf u)) :
    booleanScalarRestrict d (divS u.scalar b.scalar) = booleanScalarConst relJoins joinLUB 0 := by
  let z : Fin 2 → Scalar := ![u.scalar, b.scalar]
  let β := intrinsicJointBorel joins joinLUB z
  let γ := relativeEventEvaluation d β
  let η := booleanRestrictMeasure d μ
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let B : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hU : Measurable U := measurable_pi_apply 0
  have hB : Measurable B := measurable_pi_apply 1
  have eu : (coordinateScalar β joinLUB U hU).toRational = u.scalar := jointCoordinate_eq z 0
  have eb : (coordinateScalar β joinLUB B hB).toRational = b.scalar := jointCoordinate_eq z 1
  let E := {x | U x ≠ 0}
  have hE : MeasurableSet E := hU (measurableSet_singleton 0).compl
  have htop : γ.value Eᶜ hE.compl = ⊤ := by
    apply Subtype.ext
    change d ⊓ β.value Eᶜ hE.compl = d
    rw [β.map_compl E hE]
    have hsupport := booleanScalarSupport_coordinate joins joinLUB β U hU
    change booleanScalarSupport joins joinLUB (coordinateScalar β joinLUB U hU).toRational =
      β.value E hE at hsupport
    rw [← hsupport, eu, inf_eq_left.mpr hu.le_compl_right]
  have hzero : (fun x => U x / B x) =ᵐ[coordinateEventDistribution γ η ⊤] fun _ => 0 :=
    (ae_mem_coordinateEventDistribution γ η hE.compl htop.ge).mono fun x hx => by
      have h : U x = 0 := not_not.mp hx
      change U x / B x = 0
      rw [h, zero_div]
  rw [← eu, ← eb, booleanScalarDiv_coordinate, ← relativeEventEvaluation_scalar,
    booleanScalarConst_coordinate relJoins joinLUB γ]
  exact le_antisymm (coordinateScalar_le_of_ae η γ _ _ hzero.le)
    (coordinateScalar_le_of_ae η γ _ _ hzero.symm.le)

/-- Where the tuple vanishes on a conditioning event, every law test has
the constant value at the zero tuple on that event. -/
theorem anchorConditionalLaw_eq_const_of_disjoint (hb : d ≤ eᵦ)
    (H : BooleanSubalgebra (Iic eᵦ)) (hH : IsCountableSupClosed (fun f : ℕ → Iic eᵦ => ⨆ n, f n) H)
    (hd : (⟨d, hb⟩ : Iic eᵦ) ∈ H) {ι : Type*} [Countable ι] (u : ι → BooleanNakanoSpace μ p)
    (hu : ∀ i, Disjoint d (supportOf (u i)))
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ z, |L z| ≤ (M : ℝ)) :
    intrinsicScalarOrderIsoOfBooleanIso (nestedRelativeOrderIso hb)
      (booleanScalarRestrict (⟨d, hb⟩ : Iic eᵦ) (booleanConditionalLaw (fun i => supportRatio b (u i))
        (conditionalScaleSupportMeasure b) (conditionalScaleSupportMeasure_finite b) H hH L hL M hM)) =
      booleanScalarConst relJoins joinLUB (L 0) := by
  rw [anchorConditionalLaw_restrict b hb H hH hd u L hL M hM]
  exact booleanConditionalLaw_eq_const_of_constTuple _ _ _ _ _ 0
    (fun i => restrictedRatio_eq_zero_of_disjoint b (u i) (hu i)) L hL M hM

end BooleanNakanoSpace
end
end NakanoLattices
