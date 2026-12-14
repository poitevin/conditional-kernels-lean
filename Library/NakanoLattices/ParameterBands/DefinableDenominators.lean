import NakanoLattices.ParameterBands.DefinableClosureCriterion

/-! The common-denominator argument for a positive definable anchor. -/

namespace NakanoLattices.BooleanNakanoSpace

open ConditionalKernelsNondividing ContinuousLogic GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe v

variable {C : Type v} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}

local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB
local notation "divS" => booleanScalarDiv joins joinLUB
local notation "X" => BooleanNakanoSpace μ p
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

local instance definableDenominatorIdeal (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

/-- On the support of a common anchor, dividing the ratios cancels that anchor. -/
theorem divide_supportRatios (b a f : X) (ha : a ∈ principalBand b) (hf : f ∈ principalBand b) :
    booleanScalarRestrict (σ b.scalar) (divS f.scalar a.scalar) =
      divS (supportRatio b f) (supportRatio b a) := by
  let e := σ b.scalar
  let x := intrinsicScalarZeroExtend e (supportRatio b f)
  let y := intrinsicScalarZeroExtend e (supportRatio b a)
  let z : Fin 3 → Scalar := ![b.scalar, x, y]
  let β := intrinsicJointBorel joins joinLUB z
  let γ := supportEvaluation b β
  let B : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let V : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hB : Measurable B := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have hV : Measurable V := measurable_pi_apply 2
  have eb : (coordinateScalar β joinLUB B hB).toRational = b.scalar := jointCoordinate_eq z 0
  have ex : (coordinateScalar β joinLUB U hU).toRational = x := jointCoordinate_eq z 1
  have ey : (coordinateScalar β joinLUB V hV).toRational = y := jointCoordinate_eq z 2
  have hproj (g : X) (hg : g ∈ principalBand b) : fromSupportScalar b (supportRatio b g) = g.scalar := by
    rw [principalBand_eq_supportBand, mem_eventBand_iff] at hg
    rw [fromSupportScalar_supportRatio, (eventProjection_eq_self_iff _ _).mpr hg]
  have ef : (coordinateScalar β joinLUB (fun z => B z * U z) (hB.mul hU)).toRational = f.scalar := by
    rw [← hproj f hf]
    change _ = booleanScalarMul joins joinLUB b.scalar x
    rw [← eb, ← ex, booleanScalarMul_coordinate]
  have ea : (coordinateScalar β joinLUB (fun z => B z * V z) (hB.mul hV)).toRational = a.scalar := by
    rw [← hproj a ha]
    change _ = booleanScalarMul joins joinLUB b.scalar y
    rw [← eb, ← ey, booleanScalarMul_coordinate]
  have hu : (coordinateScalar γ joinLUB U hU).toRational = supportRatio b f := by
    rw [← supportEvaluation_scalar b β, ex, booleanScalarRestrict_zeroExtend]
  have hv : (coordinateScalar γ joinLUB V hV).toRational = supportRatio b a := by
    rw [← supportEvaluation_scalar b β, ey, booleanScalarRestrict_zeroExtend]
  let E := {z | B z ≠ 0}
  have hE : MeasurableSet E := hB (measurableSet_singleton (0 : ℝ)).compl
  have hfull : γ.value E hE = ⊤ := by
    apply Subtype.ext
    change e ⊓ β.value E hE = e
    rw [← booleanScalarSupport_coordinate joins joinLUB β B hB]
    change e ⊓ σ (coordinateScalar β joinLUB B hB).toRational = e
    rw [eb, inf_idem]
  have hpoint : (fun z => (B z * U z) / (B z * V z)) =ᵐ[
      coordinateEventDistribution γ (conditionalScaleSupportMeasure b) ⊤] fun z => U z / V z := by
    filter_upwards [ae_mem_coordinateEventDistribution γ (conditionalScaleSupportMeasure b) hE hfull.ge]
      with z hz
    exact mul_div_mul_left _ _ hz
  rw [← ef, ← ea, booleanScalarDiv_coordinate, supportEvaluation_scalar, ← hu, ← hv,
    booleanScalarDiv_coordinate]
  exact le_antisymm (coordinateScalar_le_of_ae (conditionalScaleSupportMeasure b) γ _ _ hpoint.le)
    (coordinateScalar_le_of_ae (conditionalScaleSupportMeasure b) γ _ _ hpoint.symm.le)

variable {L : LanguageParameters} {K : CompactNakanoRange} (hp : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)
  (A : ∀ r, Set (ClosedBall (BooleanNakanoSpace μ p) r))

local notation "M" => originalBallStructure (m := μ) L hp
local notation "P" => (M).toPrestructure
local notation "S" => realBallParameters A
local notation "H" => parameterRatioAlgebra S K.compact.measurableSet
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hp
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hp
local notation "dcl" => realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A

/-- Ratios at a definable denominator have measurable cuts on its original support. -/
theorem supportRatio_cut_mem_of_definableDenominator
    (hK : (2 : ℝ≥0∞) ^ K.upper ≤ L.k₀)
    (hM : (atomlessCompactRangeTheory L K).Models P)
    (hfull : (booleanScalarEvaluation joins joinLUB p.scalar).value K.values K.compact.measurableSet = ⊤)
    {κ : Cardinal.{v}} (hsat : IsSaturated P κ) (hhom : IsStronglyHomogeneous M κ)
    (hκ : Cardinal.aleph0 < κ) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M A r) < κ)
    (a f : X) (ha : a ∈ dcl) (hf : f ∈ dcl) (r : ℚ) :
    (supportRatio a f).cut r ∈ restrictBooleanSubalgebra
      (mem_eventBand_iff.mp (realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA ha)) H := by
  let w : Fin 2 → X := ![a, f]
  have hband : ∀ i, σ (w i).scalar ≤ parameterSupport S := by
    intro i
    apply mem_eventBand_iff.mp
    apply realDefinableClosure_subset_parameterBand hp hK hM hsat hκ A hhom hA
    fin_cases i
    · exact ha
    · exact hf
  obtain ⟨b, hbS, hb₀, hcover, _⟩ := exists_parameterCoveringAnchor S w hband
  have haBand : a ∈ principalBand b := hcover 0
  have hfBand : f ∈ principalBand b := hcover 1
  have hab : σ a.scalar ≤ σ b.scalar := (mem_principalBand_iff_support_le b a).mp haBand
  let Q := divS (supportRatio b f) (supportRatio b a)
  let H₀ := restrictBooleanSubalgebra (anchorSupport_le_parameterSupport hbS) H
  have hH₀ : IsCountableSupClosed joins H₀ :=
    restrictBooleanSubalgebra_countablyClosed (anchorSupport_le_parameterSupport hbS) H
      (parameterRatioAlgebra_countablyClosed S K.compact.measurableSet)
  have haCuts := supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA b hb₀ hbS a ha
  have hfCuts := supportRatio_cut_mem_of_realDefinableClosure hp A hK hM hfull hsat hhom hκ hA b hb₀ hbS f hf
  have hQ : Q.cut r ∈ H₀ := by
    change (divS (supportRatio b f) (supportRatio b a)).cut r ∈ H₀
    rw [booleanScalarDiv, intrinsicJointBorelApply_cut]
    refine conditioning_jointBorelValue_mem (conditionalScaleSupportMeasure b)
      (conditionalScaleSupportMeasure_finite b) H₀ hH₀ ![supportRatio b f, supportRatio b a] ?_ _
    intro i
    fin_cases i
    · exact hfCuts
    · exact haCuts
  have heq : (supportRatio a f).cut r = relativeEventRestriction hab (Q.cut r) := by
    rw [show Q = _ from (divide_supportRatios b a f haBand hfBand).symm]
    apply Subtype.ext
    change σ a.scalar ⊓ (divS f.scalar a.scalar).cut r =
      σ a.scalar ⊓ (σ b.scalar ⊓ (divS f.scalar a.scalar).cut r)
    rw [← inf_assoc, inf_eq_left.mpr hab]
  obtain ⟨d, hdmem, hdcut⟩ := hQ
  refine ⟨d, hdmem, ?_⟩
  rw [heq, ← hdcut]
  apply Subtype.ext
  change σ a.scalar ⊓ d.1 = σ a.scalar ⊓ (σ b.scalar ⊓ d.1)
  rw [← inf_assoc, inf_eq_left.mpr hab]

end
end NakanoLattices.BooleanNakanoSpace
