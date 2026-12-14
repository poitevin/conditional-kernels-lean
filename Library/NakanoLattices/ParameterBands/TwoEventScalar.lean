import NakanoLattices.Conditioning.ConditionalExpectation
import NakanoLattices.MeasureAlgebras.BooleanNakanoProjections

/-! Scalars on a Boolean-full two-point coordinate. -/

namespace NakanoLattices

open Filter MeasureTheory Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {B : Type*} [CompleteBooleanAlgebra B]

local notation "joins" => fun f : ℕ → B => ⨆ n, f n
local notation "hjoins" => fun _ => isLUB_iSup

local notation "χ" => booleanScalarIndicator joins hjoins

/-- Evaluating the value-space indicator gives the original Boolean indicator. -/
theorem coordinateScalar_indicator_one {Z : Type*} [MeasurableSpace Z]
    (γ : SigmaBooleanEvaluation Z B joins) (U : Set Z) (hU : MeasurableSet U) :
    (coordinateScalar γ hjoins (U.indicator (fun _ => 1)) (measurable_const.indicator hU)).toRational =
      χ (γ.value U hU) := by
  let C (f : Z → ℝ) (hf : Measurable f) := (coordinateScalar γ hjoins f hf).toRational
  change C _ _ = _
  have h := booleanScalarOnEvent_coordinate (hcSup := hjoins) γ U hU (fun _ => 1) measurable_const
  change booleanScalarOnEvent (hcSup := hjoins) (γ.value U hU)
    (C (fun _ => 1) measurable_const) = C (U.indicator (fun _ => 1)) (measurable_const.indicator hU) at h
  rw [← h]
  have h₁ : booleanScalarConst joins hjoins 1 = C (fun _ => 1) measurable_const :=
    booleanScalarConst_coordinate joins hjoins γ 1
  rw [← h₁]
  apply IntrinsicRationalScalar.ext
  intro r
  rw [booleanScalarOnEvent_cut, booleanScalarConst_cut, booleanScalarIndicator_cut]
  have hr₁ : ((r : ℝ) < 1) ↔ r < 1 := by norm_cast
  by_cases hr : r < 0
  · simp [hr₁, hr, hr.trans zero_lt_one]
  · by_cases h₁ : r < 1 <;> simp [hr₁, hr, h₁]

variable (γ : SigmaBooleanEvaluation ℝ B (fun f : ℕ → B => ⨆ n, f n))
  (ν : BooleanSigmaMeasureData B (fun f : ℕ → B => ⨆ n, f n))

local notation "C" => fun f hf => (coordinateScalar γ hjoins f hf).toRational

include ν in
/-- On a Boolean-full pair of distinct real coordinates, a Borel function
evaluates to the weighted sum of the two original singleton indicators. -/
theorem coordinateScalar_eq_smul_indicators_of_pair_full (u v : ℝ) (hne : u ≠ v)
    (hfull : γ.value ({u, v} : Set ℝ) ((measurableSet_singleton u).union (measurableSet_singleton v)) = ⊤)
    (g : ℝ → ℝ) (hg : Measurable g) :
    C g hg = booleanScalarAdd joins hjoins
      (booleanScalarSmul joins hjoins (g u) (χ (γ.value {u} (measurableSet_singleton u))))
      (booleanScalarSmul joins hjoins (g v) (χ (γ.value {v} (measurableSet_singleton v)))) := by
  rw [← coordinateScalar_indicator_one γ {u} (measurableSet_singleton u),
    ← coordinateScalar_indicator_one γ {v} (measurableSet_singleton v),
    booleanScalarSmul_coordinate, booleanScalarSmul_coordinate, booleanScalarAdd_coordinate]
  let H (q : ℝ) :=
    g u * ({u} : Set ℝ).indicator (fun _ => 1) q + g v * ({v} : Set ℝ).indicator (fun _ => 1) q
  have hH : Measurable H := by
    dsimp only [H]
    exact ((measurable_const.indicator (measurableSet_singleton u)).const_mul _).add
      ((measurable_const.indicator (measurableSet_singleton v)).const_mul _)
  have hpair := ae_mem_coordinateEventDistribution γ ν
    ((measurableSet_singleton u).union (measurableSet_singleton v)) hfull.ge
  have he : g =ᵐ[coordinateEventDistribution γ ν ⊤] H :=
    hpair.mono fun q hq => by
      rcases mem_insert_iff.mp hq with rfl | hq
      · simp [H, hne]
      · rw [mem_singleton_iff] at hq
        subst q
        simp [H, hne.symm]
  change C g hg = C H hH
  exact le_antisymm (coordinateScalar_le_of_ae ν γ hg hH he.le)
    (coordinateScalar_le_of_ae ν γ hH hg he.symm.le)

end
end NakanoLattices
