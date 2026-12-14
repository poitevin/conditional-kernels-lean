import NakanoLattices.Conditioning.ConditionalLawFromQuantiles
import NakanoLattices.ParameterBands.Support
import NakanoLattices.ParameterBands.SupportRelativeProduct
import NakanoLattices.Stability.ScaledTermModular

/-! Rational linear forms before and after division by the covering anchor. -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice MeasureTheory Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]
  {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  {n : ℕ}

local notation "X" => BooleanNakanoSpace μ p
local notation "joins" => fun f : ℕ → _ => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "σ" => booleanScalarSupport joins joinLUB

local instance sliceTermRatiosIdeal (d : C) : CompleteBooleanAlgebra (Iic d) :=
  principalIdealCompleteBooleanAlgebra d

/-- Evaluation of a rational linear form in the original lattice. -/
def rationalLinearVector (q : Fin n → ℚ) (v : Fin n → X) : X := ∑ i, (q i : ℝ) • v i

theorem rationalLinearVector_single (v : Fin n → X) (i : Fin n) :
    rationalLinearVector (Pi.single i 1) v = v i := by
  unfold rationalLinearVector
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem eventProjection_rationalLinearVector (d : C) (q : Fin n → ℚ) (v : Fin n → X) :
    eventProjection d (rationalLinearVector q v) =
      rationalLinearVector q (fun i => eventProjection d (v i)) := by
  change eventProjectionMap d (∑ i, (q i : ℝ) • v i) =
    ∑ i, (q i : ℝ) • eventProjectionMap d (v i)
  simp only [map_sum, map_smul]

theorem support_rationalLinearVector_le (d : C) (q : Fin n → ℚ) (v : Fin n → X)
    (hv : ∀ i, σ (v i).scalar ≤ d) : σ (rationalLinearVector q v).scalar ≤ d := by
  apply (eventProjection_eq_self_iff d _).mp
  rw [eventProjection_rationalLinearVector]
  congr 1
  funext i
  exact (eventProjection_eq_self_iff d (v i)).mpr (hv i)

set_option maxHeartbeats 800000 in
/-- The ratio of a rational linear combination is the joint Borel evaluation
of the same rational linear form on the tuple of ratios. -/
theorem supportRatio_rationalLinearVector (a : X) (q : Fin n → ℚ) (v : Fin n → X) :
    supportRatio a (rationalLinearVector q v) =
      booleanScalarRationalLinearForm (fun i => supportRatio a (v i)) q := by
  let Z := fun i => supportRatio a (v i)
  let β := intrinsicJointBorel joins joinLUB Z
  let W (i : Fin n) (z : Fin n → ℝ) := (q i : ℝ) * z i
  have hW (i : Fin n) : Measurable (W i) := (measurable_pi_apply i).const_mul _
  have hsum (s : Finset (Fin n)) : Measurable (fun z => ∑ i ∈ s, W i z) :=
    Finset.measurable_sum s (fun i _ => hW i)
  have h₀ : supportRatio a (0 : X) = booleanScalarConst joins joinLUB 0 := by
    rw [← zero_smul ℝ a, supportRatio_smul, supportRatio_anchor, booleanScalarSmul_const, zero_mul]
  have h (s : Finset (Fin n)) : supportRatio a (∑ i ∈ s, (q i : ℝ) • v i) =
      (coordinateScalar β joinLUB (fun z => ∑ i ∈ s, W i z) (hsum s)).toRational := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, h₀] using booleanScalarConst_coordinate joins joinLUB β 0
    | @insert i s hi ih =>
      have hcoord : (coordinateScalar β joinLUB (Function.eval i) (measurable_pi_apply i)).toRational =
          supportRatio a (v i) := jointCoordinate_eq Z i
      rw [Finset.sum_insert hi, supportRatio_add, supportRatio_smul, ← hcoord,
        booleanScalarSmul_coordinate, ih, booleanScalarAdd_coordinate]
      have he : (fun z => ∑ j ∈ insert i s, W j z) = fun z => W i z + ∑ j ∈ s, W j z := by
        funext z
        exact Finset.sum_insert hi
      simp only [he, W, Function.eval]
  exact h Finset.univ

set_option maxHeartbeats 900000 in
/-- Positive homogeneity lets us evaluate a lattice term on the ratios
by dividing the term value by the anchor. -/
theorem supportRatio_termEval (a : X) (ha : 0 ≤ a) (term : NumericalRealLatticeTerm n) (v : Fin n → X) :
    supportRatio a (term.eval v) =
      intrinsicJointBorelApply joins joinLUB (fun i => supportRatio a (v i))
        (fun z : Fin n → ℝ => term.eval z) (continuous_realTerm term).measurable := by
  let W : Option (Fin n) → IntrinsicRationalScalar C ⊥ ⊤ :=
    fun i => i.elim a.scalar (fun j => (v j).scalar)
  let β := intrinsicJointBorel joins joinLUB W
  let F (i : Fin n) (z : Option (Fin n) → ℝ) := z (some i)
  let A (z : Option (Fin n) → ℝ) := |z none|
  let g (z : Option (Fin n) → ℝ) := term.eval (fun i => F i z)
  have hF (i : Fin n) : Measurable (F i) := measurable_pi_apply _
  have hA : Measurable A := (measurable_pi_apply none).abs
  have hg : Measurable g := (continuous_realTerm term).measurable.comp (measurable_pi_iff.mpr hF)
  have hFv (i : Fin n) : (coordinateScalar β joinLUB (F i) (hF i)).toRational = (v i).scalar :=
    jointCoordinate_eq W (some i)
  have hAa : (coordinateScalar β joinLUB A hA).toRational = a.scalar := by
    have hcoord : (coordinateScalar β joinLUB (Function.eval none) (measurable_pi_apply none)).toRational =
        a.scalar := jointCoordinate_eq W none
    rw [← abs_of_nonneg ha, scalar_abs, ← hcoord, booleanScalarAbs_coordinate]
  have hgv : (coordinateScalar β joinLUB g hg).toRational = (term.eval v).scalar :=
    (scalar_term_eval_coordinate β term v F hF (fun i => (hFv i).symm)).symm
  let R (i : Fin n) (z : Option (Fin n) → ℝ) := F i z / A z
  have hR (i : Fin n) : Measurable (R i) := (hF i).div hA
  have hratio (i : Fin n) : supportRatio a (v i) =
      (coordinateScalar (supportEvaluation a β) joinLUB (R i) (hR i)).toRational :=
    supportRatio_coordinate a β A (F i) hA (hF i) (v i) hAa (hFv i)
  rw [supportRatio_coordinate a β A g hA hg _ hAa hgv, funext hratio,
    intrinsicJointBorelApply_of_coordinate joins joinLUB (supportEvaluation a β) R hR]
  have he : (fun z => g z / A z) = fun z => term.eval (fun i => R i z) := by
    funext z
    simpa only [g, R, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul] using
      (realTerm_eval_mul term (inv_nonneg.mpr (abs_nonneg (z none))) (fun i => F i z)).symm
  simp only [he]

end
end NakanoLattices.BooleanNakanoSpace
