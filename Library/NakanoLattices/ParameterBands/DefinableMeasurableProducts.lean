import NakanoLattices.ParameterBands.DefinableMeasurableRatios
import NakanoLattices.ParameterBands.MeasurableRatios

/-! Bounded measurable products of generated vectors (Lemma 7.8). -/

namespace NakanoLattices.BooleanNakanoSpace

open ContinuousLogic ConditionalKernelsNondividing GurarijBanachLattice
  MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

local notation "joins" => fun a : ℕ → _ => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "mul" => booleanScalarMul joins joinLUB
local notation "absS" => booleanScalarAbs joins joinLUB
local instance definableProductsRelative (e : C) : CompleteBooleanAlgebra (Iic e) :=
  principalIdealCompleteBooleanAlgebra e

variable {μ : BooleanSigmaMeasureData C (fun a : ℕ → C => ⨆ n, a n)}
  {p : BooleanNakanoExponent (fun a : ℕ → C => ⨆ n, a n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar

/-- Zero extension preserves the two-sided scalar bound on a relative event. -/
theorem bounded_zeroExtend {e : C} {M : ℝ≥0} {ψ : IntrinsicRationalScalar (Iic e) ⊥ ⊤}
    (hψ : BooleanScalarBoundedBy M ψ) : BooleanScalarBoundedBy M (intrinsicScalarZeroExtend e ψ) := by
  constructor
  · intro r
    rw [booleanScalarConst_cut, intrinsicScalarZeroExtend_cut]
    by_cases hr : (r : ℝ) < -(M : ℝ)
    · have hr₀ : r < 0 := Rat.cast_lt_zero.mp (hr.trans_le (neg_nonpos.mpr M.2))
      have ht := hψ.1 r
      rw [booleanScalarConst_cut, if_pos hr] at ht
      rw [if_pos hr, if_pos hr₀, show ψ.cut r = ⊤ from top_unique ht]
      exact (sup_compl_eq_top : e ⊔ eᶜ = ⊤).ge
    · simp only [if_neg hr, bot_le]
  · intro r
    rw [booleanScalarConst_cut, intrinsicScalarZeroExtend_cut]
    by_cases hr : (r : ℝ) < (M : ℝ)
    · simp only [if_pos hr, le_top]
    · have hr₀ : ¬ r < 0 := fun h => hr ((Rat.cast_lt_zero.mpr h).trans_le M.2)
      have ht := hψ.2 r
      rw [booleanScalarConst_cut, if_neg hr] at ht
      rw [if_neg hr, if_neg hr₀, show ψ.cut r = ⊥ from le_bot_iff.mp ht]
      change (⊥ : C) ⊔ ⊥ ≤ ⊥
      simp

private theorem boundedScalarProduct_abs (x : X) (ψ : Scalar) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) :
    absS (mul x.scalar ψ) ≤ absS ((M : ℝ) • x).scalar := by
  let u : Fin 2 → Scalar := ![x.scalar, ψ]
  let β := intrinsicJointBorel joins joinLUB u
  let U : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hU : Measurable U := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have eU : (coordinateScalar β joinLUB U hU).toRational = x.scalar := jointCoordinate_eq u 0
  have eF : (coordinateScalar β joinLUB F hF).toRational = ψ := jointCoordinate_eq u 1
  have hlo := coordinateEventDistribution_ae_le β μ ⊤
    (f := fun _ => -(M : ℝ)) (g := F) measurable_const hF (by
      have hconst : (coordinateScalar β joinLUB (fun _ => -(M : ℝ)) measurable_const).toRational =
          booleanScalarConst joins joinLUB (-(M : ℝ)) :=
        (booleanScalarConst_coordinate joins joinLUB β (-(M : ℝ))).symm
      rw [hconst, eF]
      exact hψ.1)
  have hhi := coordinateEventDistribution_ae_le β μ ⊤
    (f := F) (g := fun _ => (M : ℝ)) hF measurable_const (by
      have hconst : (coordinateScalar β joinLUB (fun _ => (M : ℝ)) measurable_const).toRational =
          booleanScalarConst joins joinLUB (M : ℝ) :=
        (booleanScalarConst_coordinate joins joinLUB β (M : ℝ)).symm
      rw [hconst, eF]
      exact hψ.2)
  rw [scalar_smul, ← eU, ← eF, booleanScalarMul_coordinate, booleanScalarSmul_coordinate,
    booleanScalarAbs_coordinate, booleanScalarAbs_coordinate]
  apply coordinateScalar_le_of_ae μ β
  filter_upwards [hlo, hhi] with z hl hh
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (M : ℝ) from M.2), mul_comm (M : ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl, hh⟩) (abs_nonneg _)

/-- Multiplication by a bounded original scalar is a finite-modular vector. -/
def boundedScalarProduct (x : X) (ψ : Scalar) (M : ℝ≥0) (hψ : BooleanScalarBoundedBy M ψ) : X :=
  ⟨mul x.scalar ψ, (booleanNakanoModular_mono_abs joins joinLUB μ _ _ p.scalar
    (boundedScalarProduct_abs x ψ M hψ)).trans_lt ((M : ℝ) • x).finite_modular⟩

/-- A scalar bound on a multiplier gives the corresponding lattice bound on the product. -/
theorem abs_boundedScalarProduct_le (x : X) (ψ : Scalar) (M : ℝ≥0) (hψ : BooleanScalarBoundedBy M ψ) :
    |boundedScalarProduct x ψ M hψ| ≤ (M : ℝ) • |x| := by
  rw [← latticeAbs_smul_of_nonneg (M : ℝ) M.2 x]
  apply scalar_le_iff.mp
  rw [scalar_abs, scalar_abs]
  exact boundedScalarProduct_abs x ψ M hψ

private theorem supportRatio_boundedScalarProduct (a x : X) (ψ : Scalar) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) :
    supportRatio a (boundedScalarProduct x ψ M hψ) =
      mul (supportRatio a x) (booleanScalarRestrict (σ a) ψ) := by
  let u : Fin 3 → Scalar := ![a.scalar, x.scalar, ψ]
  let β := intrinsicJointBorel joins joinLUB u
  let A : (Fin 3 → ℝ) → ℝ := Function.eval 0
  let U : (Fin 3 → ℝ) → ℝ := Function.eval 1
  let F : (Fin 3 → ℝ) → ℝ := Function.eval 2
  have hA : Measurable A := measurable_pi_apply 0
  have hU : Measurable U := measurable_pi_apply 1
  have hF : Measurable F := measurable_pi_apply 2
  have eA : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u 0
  have eU : (coordinateScalar β joinLUB U hU).toRational = x.scalar := jointCoordinate_eq u 1
  have eF : (coordinateScalar β joinLUB F hF).toRational = ψ := jointCoordinate_eq u 2
  have eprod : (coordinateScalar β joinLUB (fun z => U z * F z) (hU.mul hF)).toRational =
      (boundedScalarProduct x ψ M hψ).scalar := by
    change _ = mul x.scalar ψ
    rw [← eU, ← eF, booleanScalarMul_coordinate]
  have er := supportEvaluation_scalar a β F hF
  rw [eF] at er
  rw [supportRatio_coordinate a β A _ hA (hU.mul hF) _ eA eprod,
    supportRatio_coordinate a β A U hA hU x eA eU, er, booleanScalarMul_coordinate]
  congr 2
  funext z
  exact mul_div_right_comm (U z) (F z) (A z)

private theorem boundedScalarProduct_mem_absBand (x : X) (ψ : Scalar) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) : boundedScalarProduct x ψ M hψ ∈ principalBand |x| := by
  rw [principalBand_eq_supportBand, mem_eventBand_iff]
  change booleanScalarSupport joins joinLUB (mul x.scalar ψ) ≤ σ |x|
  rw [support_mul_restrict]
  have h : σ |x| = σ x := by
    simp only [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_abs]
  rw [h]
  exact (booleanScalarSupport joins joinLUB (booleanScalarRestrict (σ x) ψ)).2

private theorem restricted_zeroExtend_cut {d e : C} (h : d ≤ e)
    (ψ : IntrinsicRationalScalar (Iic e) ⊥ ⊤) (r : ℚ) :
    (booleanScalarRestrict d (intrinsicScalarZeroExtend e ψ)).cut r =
      relativeEventRestriction h (ψ.cut r) := by
  apply Subtype.ext
  change d ⊓ (intrinsicScalarZeroExtend e ψ).cut r = d ⊓ (ψ.cut r).1
  rw [intrinsicScalarZeroExtend_cut, inf_sup_left]
  have hz : d ⊓ eᶜ = ⊥ := le_bot_iff.mp ((inf_le_inf_right _ h).trans_eq inf_compl_eq_bot)
  split_ifs <;> simp only [hz, inf_bot_eq, sup_bot_eq]

/-- The product of a generated vector and a bounded scalar on the original
parameter support is formed by zero-extending the scalar off that support. -/
def boundedParameterProduct (S : Set X) (x : X)
    (ψ : IntrinsicRationalScalar (Iic (parameterSupport S)) ⊥ ⊤) (M : ℝ≥0)
    (hψ : BooleanScalarBoundedBy M ψ) : X :=
  boundedScalarProduct x (intrinsicScalarZeroExtend (parameterSupport S) ψ) M (bounded_zeroExtend hψ)

variable {L : LanguageParameters} (hL : (2 : ℝ≥0∞) ^ p.upper ≤ L.k₀)

local notation "M₀" => originalBallStructure (m := μ) L hL
local notation "Θ" => cutModular (m := μ) (p := p)
local notation "hb" => cutModular_toReal_le_modularBound (m := μ) L hL
local notation "hd" => abs_cutModular_toReal_sub_le_on_ball (m := μ) L hL

set_option maxHeartbeats 1000000 in
/-- A bounded measurable multiplier for the global parameter algebra yields
a definable product with any vector in the closed generated lattice. -/
theorem realDefinableClosure_boundedParameterProduct
    {κ : Cardinal.{u}} (hsat : IsSaturated (M₀).toPrestructure κ)
    (hhom : IsStronglyHomogeneous M₀ κ) (hκ : Cardinal.aleph0 ≤ κ)
    (A : ∀ r, Set (ClosedBall X r)) (hA : Cardinal.mk (Σ r, LiftedSubsetNames M₀ A r) < κ)
    {K : Set ℝ} (hK : MeasurableSet K)
    (hp : (booleanScalarEvaluation joins joinLUB p.scalar).value K hK = ⊤)
    (x : X) (hx : x ∈ ClosedBanachSublattice.generated (realBallParameters A))
    (ψ : IntrinsicRationalScalar (Iic (parameterSupport (realBallParameters A))) ⊥ ⊤)
    (M : ℝ≥0) (hψ : BooleanScalarBoundedBy M ψ)
    (hψcuts : ∀ r, ψ.cut r ∈ parameterRatioAlgebra (realBallParameters A) hK) :
    boundedParameterProduct (realBallParameters A) x ψ M hψ ∈
      realDefinableClosure («Θ» := Θ) (hbound := hb) (hdiff := hd) A := by
  let S := realBallParameters A
  let a := |x|
  let Ψ := intrinsicScalarZeroExtend (parameterSupport S) ψ
  have ha : 0 ≤ a := abs_nonneg _
  have haS : a ∈ ClosedBanachSublattice.generated S :=
    (ClosedBanachSublattice.generated S).latticeAbs_mem hx
  have htrace := (parameterRatioAlgebra_restrictions S hK hp a haS ha).1
  have hm : ∀ r, (booleanScalarRestrict (σ a) Ψ).cut r ∈ supportRatioAlgebra S a := by
    intro r
    rw [restricted_zeroExtend_cut (anchorSupport_le_parameterSupport haS), ← htrace]
    exact ⟨ψ.cut r, hψcuts r, rfl⟩
  change boundedScalarProduct x Ψ M (bounded_zeroExtend hψ) ∈ _
  apply realDefinableClosure_of_measurable_supportRatio hL hsat hhom hκ A hA hK hp
    a _ ha haS (boundedScalarProduct_mem_absBand x Ψ M (bounded_zeroExtend hψ))
  intro r
  rw [htrace]
  rw [supportRatio_boundedScalarProduct]
  apply conditioning_jointBorelValue_mem (conditionalScaleSupportMeasure a)
    (conditionalScaleSupportMeasure_finite a) (supportRatioAlgebra S a)
    (supportRatioAlgebra_countablyClosed S a)
    (![supportRatio a x, booleanScalarRestrict (σ a) Ψ] : Fin 2 → _)
  · intro i t
    fin_cases i
    · exact supportRatio_cut_mem_of_mem_generated a ha S hx t
    · exact hm t
  · exact (((measurable_pi_apply (0 : Fin 2)).mul (measurable_pi_apply (1 : Fin 2))) measurableSet_Ioi)

end
end NakanoLattices.BooleanNakanoSpace
