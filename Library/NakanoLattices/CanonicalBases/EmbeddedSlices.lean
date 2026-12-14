import NakanoLattices.CanonicalBases.ConditionalSlices
import NakanoLattices.Conditioning.ConditionalQuantileSupports
import NakanoLattices.ConditionalLaws.SupportLawTransport

/-! Transport of a slice computed at a covering anchor into an extension. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing GurarijBanachLattice MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

local notation "joins" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "eval" => booleanScalarEvaluation joins joinLUB
local notation "σ" => booleanScalarSupport joins joinLUB

local instance embeddedSliceIdeal {C : Type*} [CompleteBooleanAlgebra C] (d : C) :
    CompleteBooleanAlgebra (Iic d) := principalIdealCompleteBooleanAlgebra d

local notation "lowerRay" => fun r : ℚ =>
  (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Iic (r : ℝ)

private theorem measurableSet_lowerRay (r : ℚ) : MeasurableSet (lowerRay r) :=
  measurable_pi_apply 0 measurableSet_Iic

private theorem conditionalCDF_eq_lawIndicator_rational {A : Type*} [CompleteBooleanAlgebra A]
    (m : BooleanSigmaMeasureData A joins) (hm : m.mass ⊤ ≠ ∞)
    (H : BooleanSubalgebra A) (hH : IsCountableSupClosed joins H)
    (f : IntrinsicRationalScalar A ⊥ ⊤) (r : ℚ) :
    booleanConditionalCDF m hm H hH f (r : ℝ) =
      booleanConditionalLawIndicator (fun _ : Fin 1 => f) m hm H hH (lowerRay r) (measurableSet_lowerRay r) := by
  let β := intrinsicJointBorel joins joinLUB (fun _ : Fin 1 => f)
  let V := (Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Ioi (r : ℝ)
  have hV : MeasurableSet V := measurable_pi_apply 0 measurableSet_Ioi
  have hcut : β.value V hV = f.cut r :=
    intrinsicJointBorel_coordinateCut joins joinLUB (fun _ : Fin 1 => f) 0 r
  have hUV : lowerRay r = Vᶜ := by
    change _ = ((Function.eval (0 : Fin 1) : (Fin 1 → ℝ) → ℝ) ⁻¹' Ioi (r : ℝ))ᶜ
    rw [← preimage_compl, compl_Ioi]
  have hclosed : β.value (lowerRay r) (measurableSet_lowerRay r) = (f.cut r)ᶜ := by
    exact (show β.value (lowerRay r) (measurableSet_lowerRay r) = β.value Vᶜ hV.compl from by
      congr 1).trans ((β.map_compl V hV).trans (congrArg compl hcut))
  rw [booleanConditionalCDF_eq_closedCut, ← hclosed]
  exact booleanEventProbability_eq_conditionalLawIndicator m hm H hH _ _ (measurableSet_lowerRay r)

variable {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {ν : BooleanSigmaMeasureData D (fun f : ℕ → D => ⨆ n, f n)}
  {q : BooleanNakanoExponent (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace (C := C) μ p
local notation "Y" => BooleanNakanoSpace (C := D) ν q
local notation "σX" => fun x : X => booleanScalarSupport (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup) x.scalar
local notation "σY" => fun y : Y => booleanScalarSupport (fun f : ℕ → D => ⨆ n, f n) (fun _ => isLUB_iSup) y.scalar
local notation "Q[" S "," a "]" =>
  booleanConditionalLowerQuantile (conditionalScaleSupportMeasure a) (conditionalScaleSupportMeasure_finite a)
    (supportRatioAlgebra S a) (supportRatioAlgebra_countablyClosed S a)

variable (J : LatticeLinearIsometry (BooleanNakanoSpace μ p) (BooleanNakanoSpace ν q))
  (a : BooleanNakanoSpace μ p) (ha : 0 ≤ a)
  (hJ : ∀ x, cutModular (J x) = cutModular x) (S : Set (BooleanNakanoSpace μ p))

local notation "j" => supportEventHom J a ha
local notation "φ" => supportScalarMap J a ha hJ

include ha in
set_option maxHeartbeats 550000 in
private theorem map_anchorSupport_le {x : X} (hx : σX x ≤ σX a) :
    σY (J x) ≤ σY (J a) := by
  have hfix := (eventProjection_eq_self_iff (σX a) x).mpr hx
  exact (eventProjection_eq_self_iff (σY (J a)) (J x)).mp
    ((map_principalProjection J a x ha).symm.trans (congrArg J hfix))

include S ha hJ in
set_option maxHeartbeats 800000 in
/-- Borel conditionals transport along an embedding. Applying this to closed
lower rays and then taking the strict lower cut of the CDF transports the quantile. -/
theorem supportScalarMap_conditionalLowerQuantile {K : Set ℝ} (hK : IsCompact K)
    (hp : (eval p.scalar).value K hK.measurableSet = ⊤)
    (hq : (eval q.scalar).value K hK.measurableSet = ⊤)
    (x : X) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    supportScalarMap J a ha hJ
        (Q[S,a] (supportRatio a x) t ht₀ ht₁) =
      (Q[J '' S,J a] (supportRatio (J a) (J x)) t ht₀ ht₁ :
        IntrinsicRationalScalar (Iic (σY (J a))) ⊥ ⊤) := by
  apply IntrinsicRationalScalar.ext
  intro r
  let U := lowerRay r
  have hU : MeasurableSet U := measurableSet_lowerRay r
  have hlaw :
      φ (supportConditionalLawIndicator S a (fun _ : Fin 1 => x) U hU) =
        supportConditionalLawIndicator (J '' S) (J a) (fun _ : Fin 1 => J x) U hU := by
    unfold supportConditionalLawIndicator booleanConditionalLawIndicator
    exact supportConditionalLaw_transport J a ha hJ S hK hp hq (fun _ : Fin 1 => x) _ _ _ _
  rw [supportScalarMap_cut, booleanConditionalLowerQuantile_cut, booleanConditionalLowerQuantile_cut,
    conditionalCDF_eq_lawIndicator_rational, conditionalCDF_eq_lawIndicator_rational]
  change j (booleanStrictLowerCut (supportConditionalLawIndicator S a (fun _ : Fin 1 => x) U hU) t) =
    booleanStrictLowerCut (supportConditionalLawIndicator (J '' S) (J a) (fun _ : Fin 1 => J x) U hU) t
  rw [← hlaw, booleanStrictLowerCut_value, booleanStrictLowerCut_value]
  exact (intrinsicScalarMap_booleanValue joins joins joinLUB joinLUB j
    (supportEventHom_leftOrdContinuous J a ha hJ) _ measurableSet_Iio).symm

include S ha hJ in
set_option maxHeartbeats 550000 in
/-- Applying a modular-preserving lattice isometry transports a slice on
the original supports, including when the target has additional events. -/
theorem conditionalSliceAtAnchor_embedding {K : Set ℝ} (hK : IsCompact K)
    (hp : (eval p.scalar).value K hK.measurableSet = ⊤)
    (hq : (eval q.scalar).value K hK.measurableSet = ⊤)
    (x : X) (hx : σX x ≤ σX a) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    J (conditionalSliceAtAnchor S a x hx t ht₀ ht₁) =
      conditionalSliceAtAnchor (J '' S) (J a) (J x) (map_anchorSupport_le J a ha hx) t ht₀ ht₁ := by
  let u := conditionalSliceAtAnchor S a x hx t ht₀ ht₁
  let w := conditionalSliceAtAnchor (J '' S) (J a) (J x) (map_anchorSupport_le J a ha hx) t ht₀ ht₁
  have hratio : supportRatio (J a) (J u) = supportRatio (J a) w := by
    rw [← supportScalarMap_ratio J a u ha hJ]
    change φ (supportRatio a (conditionalSliceAtAnchor S a x hx t ht₀ ht₁)) =
      supportRatio (J a) (conditionalSliceAtAnchor (J '' S) (J a) (J x) (map_anchorSupport_le J a ha hx)
        t ht₀ ht₁)
    rw [conditionalSliceAtAnchor_ratio, conditionalSliceAtAnchor_ratio]
    exact supportScalarMap_conditionalLowerQuantile J a ha hJ S hK hp hq x t ht₀ ht₁
  have hu : σY (J u) ≤ σY (J a) := map_anchorSupport_le J a ha
    (conditionalSliceAtAnchor_support_le S a x hx t ht₀ ht₁)
  have hw : σY w ≤ σY (J a) := conditionalSliceAtAnchor_support_le
    (J '' S) (J a) (J x) (map_anchorSupport_le J a ha hx) t ht₀ ht₁
  have he := principalProjection_eq_of_supportRatio_eq (J a) (J u) w hratio
  rwa [(eventProjection_eq_self_iff _ _).mpr hu, (eventProjection_eq_self_iff _ _).mpr hw] at he

end
end NakanoLattices.BooleanNakanoSpace
