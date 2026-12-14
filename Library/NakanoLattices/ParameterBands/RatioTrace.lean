import NakanoLattices.ParameterBands.MeasurableRatios

/-! The sigma and complete ratio algebras have the same trace on each
positive support (Lemma 7.5). -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ j, a j
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local instance ratioTraceComplete (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ j, a j)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ j, a j) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar

set_option maxHeartbeats 650000 in
/-- Restricting a homogeneous condition to an anchor's support is the
same Boolean test on the ratios and the restricted exponent. -/
theorem tupleExponentValue_supportRatio {n : ℕ} {K : Set ℝ} (a : X) (ha : 0 ≤ a)
    (u : Fin n → X) (hK : MeasurableSet K) (D : Set ((Fin n → ℝ) × K))
    (hD : MeasurableSet D) (hhom : PositivelyHomogeneousCondition D) :
    ((tupleExponentValue (fun i => supportRatio (μ := μ) (p := p) a (u i))
        (conditionalScaleSupportExponent a) hK D hD : Iic (σ a)) : C) =
      σ a ⊓ tupleExponentValue (fun i => (u i).scalar) p.scalar hK D hD := by
  let s : Fin n ⊕ Bool → Scalar :=
    Sum.elim (fun i => (u i).scalar) (fun b => if b then p.scalar else a.scalar)
  let β := intrinsicJointBorel joins joinLUB s
  let γ := supportEvaluation a β
  let Z := Fin n ⊕ Bool → ℝ
  let U (i : Fin n) : Z → ℝ := Function.eval (Sum.inl i)
  let P : Z → ℝ := Function.eval (Sum.inr true)
  let T : Z → ℝ := Function.eval (Sum.inr false)
  let A (z : Z) := |T z|
  have hU (i : Fin n) : Measurable (U i) := measurable_pi_apply (Sum.inl i : Fin n ⊕ Bool)
  have hP : Measurable P := measurable_pi_apply (Sum.inr true : Fin n ⊕ Bool)
  have hT : Measurable T := measurable_pi_apply (Sum.inr false : Fin n ⊕ Bool)
  have hA : Measurable A := hT.abs
  have eu (i : Fin n) : (coordinateScalar β joinLUB (U i) (hU i)).toRational = (u i).scalar :=
    jointCoordinate_eq s (Sum.inl i)
  have ep : (coordinateScalar β joinLUB P hP).toRational = p.scalar :=
    jointCoordinate_eq s (Sum.inr true)
  have et : (coordinateScalar β joinLUB T hT).toRational = a.scalar :=
    jointCoordinate_eq s (Sum.inr false)
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := by
    have h := booleanScalarAbs_coordinate joins joinLUB β T hT
    change booleanScalarAbs joins joinLUB (coordinateScalar β joinLUB T hT).toRational =
      (coordinateScalar β joinLUB A hA).toRational at h
    rw [et, ← scalar_abs, abs_of_nonneg ha] at h
    exact h.symm
  let S : Set Z := A ⁻¹' Ioi 0
  have hS : MeasurableSet S := hA measurableSet_Ioi
  have he : σ a = β.value S hS := by
    change booleanScalarSupport joins joinLUB a.scalar = _
    rw [← ea, booleanScalarSupport_coordinate]
    congr 1
    ext z
    exact ⟨fun hz => lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz), fun hz => ne_of_gt hz⟩
  have htop : γ.value S hS = ⊤ := by
    apply Subtype.ext
    change σ a ⊓ β.value S hS = σ a
    rw [← he, inf_idem]
  let B := embedExponent '' D
  have hB : MeasurableSet B := (measurableEmbedding_embedExponent hK).measurableSet_image.mpr hD
  let F (z : Z) : (Fin n → ℝ) × ℝ := ((fun i => U i z), P z)
  let R (z : Z) : (Fin n → ℝ) × ℝ := ((fun i => U i z / A z), P z)
  have hF : Measurable F := (measurable_pi_lambda _ hU).prodMk hP
  have hdiv (i : Fin n) : Measurable (fun z => U i z / A z) := (hU i).div hA
  have hR : Measurable R := (measurable_pi_lambda _ hdiv).prodMk hP
  have hFR : R ⁻¹' B ∩ S = F ⁻¹' B ∩ S := by
    ext z
    change (R z ∈ B ∧ 0 < A z) ↔ (F z ∈ B ∧ 0 < A z)
    apply and_congr_left
    intro hz
    change ((fun i => U i z / A z), P z) ∈ embedExponent '' D ↔
      ((fun i => U i z), P z) ∈ embedExponent '' D
    rw [mem_image_embedExponent, mem_image_embedExponent]
    exact exists_congr fun hp => by
      simpa only [inv_mul_eq_div] using (hhom (fun i => U i z) ⟨P z, hp⟩ (A z)⁻¹ (inv_pos.mpr hz)).symm
  have hvalue : γ.value (R ⁻¹' B) (hR hB) = γ.value (F ⁻¹' B) (hF hB) := by
    calc
      _ = γ.value (R ⁻¹' B ∩ S) ((hR hB).inter hS) := by
        rw [γ.map_inter joinLUB _ _ (hR hB) hS, htop, inf_top_eq]
      _ = γ.value (F ⁻¹' B ∩ S) ((hF hB).inter hS) := by congr 1
      _ = _ := by rw [γ.map_inter joinLUB _ _ (hF hB) hS, htop, inf_top_eq]
  have hFcoord : tupleExponentEvaluation (fun i => (u i).scalar) p.scalar = β.comap F hF := by
    rw [← funext eu, ← ep, tupleExponentEvaluation_of_coordinate]
  have hRcoord : tupleExponentEvaluation (fun i => supportRatio (μ := μ) (p := p) a (u i))
      (conditionalScaleSupportExponent a) = γ.comap R hR := by
    have hr : (fun i => supportRatio (μ := μ) (p := p) a (u i)) =
        fun i => (coordinateScalar γ joinLUB (fun z => U i z / A z) (hdiv i)).toRational :=
      funext fun i => supportRatio_coordinate a β A (U i) hA (hU i) (u i) ea (eu i)
    have hp := supportEvaluation_scalar a β P hP
    rw [ep] at hp
    change conditionalScaleSupportExponent a = _ at hp
    rw [hr, hp, tupleExponentEvaluation_of_coordinate]
  change (((tupleExponentEvaluation (fun i => supportRatio (μ := μ) (p := p) a (u i))
    (conditionalScaleSupportExponent a)).value B hB) : C) =
    σ a ⊓ (tupleExponentEvaluation (fun i => (u i).scalar) p.scalar).value B hB
  rw [hRcoord, hFcoord]
  exact congrArg Subtype.val hvalue

/-- The sigma and complete global algebras restrict to the same local
exponent-and-ratio algebra. -/
theorem parameterRatioAlgebra_restrictions {K : Set ℝ} (S : Set X) (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (a : X) (ha : a ∈ ClosedBanachSublattice.generated S) (ha₀ : 0 ≤ a) :
    restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) (parameterRatioAlgebra S hK) =
        supportRatioAlgebra S a ∧
      restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha)
          (completeParameterRatioAlgebra S hK) = supportRatioAlgebra S a := by
  let j := relativeEventRestriction (anchorSupport_le_parameterSupport ha)
  let R := supportRatioAlgebra S a
  let H := parameterRatioAlgebra S hK
  let Hc := completeParameterRatioAlgebra S hK
  let B := BooleanSubalgebra.comap j R
  have hB (T : Set (Iic (parameterSupport S))) (hT : T ⊆ B) : sSup T ∈ B := by
    change j (sSup T) ∈ R
    rw [relativeEventRestriction_sSup]
    exact supportRatioAlgebra_sSup_mem S a (by rintro _ ⟨x, hx, rfl⟩; exact hT hx)
  have hgen : parameterRatioGenerators S hK ⊆ B := by
    rintro c ⟨n, u, hu, D, hD, hhom, hc⟩
    have hu' (i : Fin n) (q : ℚ) : (supportRatio (μ := μ) (p := p) a (u i)).cut q ∈ R :=
      supportRatio_cut_mem_of_mem_generated a ha₀ S (hu i) q
    have hp' (q : ℚ) : (conditionalScaleSupportExponent a).cut q ∈ R :=
      subset_booleanSigmaClosure (Or.inl (mem_range_self q))
    have hm := tupleExponentValue_mem (conditionalScaleSupportMeasure a)
      (conditionalScaleSupportMeasure_finite a) R (supportRatioAlgebra_countablyClosed S a)
      (fun i => supportRatio (μ := μ) (p := p) a (u i))
      (conditionalScaleSupportExponent a) hu' hp' hK D hD
    change j c ∈ R
    have he : j c =
        tupleExponentValue (fun i => supportRatio (μ := μ) (p := p) a (u i))
          (conditionalScaleSupportExponent a) hK D hD := by
      apply Subtype.ext
      rw [relativeEventRestriction_val, hc, tupleExponentValue_supportRatio a ha₀ u hK D hD hhom,
        ← inf_assoc, inf_eq_left.mpr (anchorSupport_le_parameterSupport ha)]
    exact he.symm ▸ hm
  have hc : Hc ≤ B := completeParameterRatioAlgebra_le S hK hB hgen
  have h₀ : R ≤ restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) H :=
    supportRatioAlgebra_le_restrict_parameterRatioAlgebra S hK hp ha ha₀
  have h₁ : restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) H ≤
      restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) Hc := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, parameterRatioAlgebra_le_complete S hK hb, rfl⟩
  have h₂ : restrictBooleanSubalgebra (anchorSupport_le_parameterSupport ha) Hc ≤ R := by
    rintro _ ⟨b, hb, rfl⟩
    exact hc hb
  exact ⟨le_antisymm (h₁.trans h₂) h₀, le_antisymm h₂ (h₀.trans h₁)⟩

end
end NakanoLattices.BooleanNakanoSpace
