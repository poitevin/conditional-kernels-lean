import NakanoLattices.ParameterBands.BandProjectionTransport
import NakanoLattices.ParameterBands.RatioAlgebraRestriction
import NakanoLattices.ParameterBands.SupportTransport

/-! Rational ratio cuts are read off from principal-band projections (Lemma 7.7). -/

namespace NakanoLattices.BooleanNakanoSpace

open GurarijBanachLattice MeasureTheory Set

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun u : ℕ → _ => ⨆ n, u n
local notation "joinLUB" => fun _ => isLUB_iSup

variable {μ : BooleanSigmaMeasureData C (fun u : ℕ → C => ⨆ n, u n)}
  {p : BooleanNakanoExponent (fun u : ℕ → C => ⨆ n, u n) (fun _ => isLUB_iSup)}

local notation "X" => BooleanNakanoSpace μ p
local notation "σ" => fun x : X => booleanScalarSupport joins joinLUB x.scalar
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "mask" => booleanScalarOnEvent (cSup := joins) (hcSup := joinLUB)

private theorem mul_on_anchorSupport (a : X) (f : Scalar) :
    booleanScalarMul joins joinLUB a.scalar (mask (σ a) f) =
      booleanScalarMul joins joinLUB a.scalar f := by
  let u : Fin 2 → Scalar := ![a.scalar, f]
  let β := intrinsicJointBorel joins joinLUB u
  let A : (Fin 2 → ℝ) → ℝ := Function.eval 0
  let F : (Fin 2 → ℝ) → ℝ := Function.eval 1
  have hA : Measurable A := measurable_pi_apply 0
  have hF : Measurable F := measurable_pi_apply 1
  have ea : (coordinateScalar β joinLUB A hA).toRational = a.scalar := jointCoordinate_eq u 0
  have ef : (coordinateScalar β joinLUB F hF).toRational = f := jointCoordinate_eq u 1
  change booleanScalarMul joins joinLUB a.scalar
    (mask (booleanScalarSupport joins joinLUB a.scalar) f) = _
  rw [← ea, ← ef, booleanScalarSupport_coordinate, booleanScalarOnEvent_coordinate,
    booleanScalarMul_coordinate, booleanScalarMul_coordinate]
  congr 1
  funext z
  by_cases hz : A z = 0 <;> simp [hz]

/-- Multiplying the ratio by the anchor recovers the principal-band projection. -/
theorem fromSupportScalar_supportRatio (a x : X) :
    fromSupportScalar a (supportRatio a x) = (eventProjection (σ a) x).scalar := by
  let f := booleanScalarDiv joins joinLUB x.scalar a.scalar
  have h : intrinsicScalarZeroExtend (σ a) (supportRatio a x) =
      mask (σ a) f :=
    zeroExtend_booleanScalarRestrict (σ a) f
  unfold fromSupportScalar
  rw [h, mul_on_anchorSupport a f]
  exact mul_div_eq_projection a x

/-- Comparing ratios gives equality after projection onto the common support. -/
theorem principalProjection_eq_of_supportRatio_eq (a x y : X)
    (h : supportRatio a x = supportRatio a y) :
    eventProjection (σ a) x = eventProjection (σ a) y := by
  apply ext
  rw [← fromSupportScalar_supportRatio a x, ← fromSupportScalar_supportRatio a y, h]

private theorem support_posPart_eq_cut_zero (x : X) : σ x⁺ = x.scalar.cut 0 := by
  change booleanScalarSupport joins joinLUB (x⁺ : X).scalar = _
  rw [booleanScalarSupport_eq_abs_cut_zero, ← scalar_abs, abs_of_nonneg (posPart_nonneg x)]
  change (x ⊔ 0).scalar.cut 0 = _
  rw [scalar_sup_cut, scalar_zero, booleanScalarConst_cut]
  simp

/-- The cut at a rational threshold is the intersection of the anchor support
with the support of the positive part of the corresponding linear difference. -/
theorem supportRatio_cut_eq_support_posPart (a x : X) (ha : 0 ≤ a) (r : ℚ) :
    ((supportRatio a x).cut r : C) = σ a ⊓ σ (x - (r : ℝ) • a)⁺ := by
  rw [supportRatio_cut_eq_signTest a x ha r, support_posPart_eq_cut_zero]
  let β := tupleExponentEvaluation ![a.scalar, x.scalar] p.scalar
  let Z := (Fin 2 → ℝ) × ℝ
  let f (i : Fin 2) (z : Z) : ℝ := z.1 i
  have hf (i : Fin 2) : Measurable (f i) := (measurable_pi_apply i).comp measurable_fst
  have hcoord (i : Fin 2) :
      (coordinateScalar β joinLUB (f i) (hf i)).toRational = ![a.scalar, x.scalar] i := by
    apply IntrinsicRationalScalar.ext
    intro t
    change β.value (f i ⁻¹' Ioi (t : ℝ)) (hf i measurableSet_Ioi) = _
    rw [tupleExponentEvaluation_coordinate _ _ i measurableSet_Ioi, booleanScalarEvaluation_cut]
  have ea : (coordinateScalar β joinLUB (f 0) (hf 0)).toRational = a.scalar := hcoord 0
  have ex : (coordinateScalar β joinLUB (f 1) (hf 1)).toRational = x.scalar := hcoord 1
  let F (z : Z) := f 1 z - (r : ℝ) * f 0 z
  have hF : Measurable F := (hf 1).sub ((hf 0).const_mul _)
  have eF : (x - (r : ℝ) • a).scalar = (coordinateScalar β joinLUB F hF).toRational := by
    rw [scalar_sub, scalar_smul, ← ea, ← ex, booleanScalarSmul_coordinate,
      booleanScalarSub_coordinate]
  rw [eF]
  congr 1
  change β.value (ratioSignTest r) (measurableSet_ratioSignTest r) =
    β.value (F ⁻¹' Ioi ((0 : ℚ) : ℝ)) (hF measurableSet_Ioi)
  congr 1
  ext z
  change ((r : ℝ) * f 0 z < f 1 z) ↔ ((0 : ℚ) : ℝ) < f 1 z - (r : ℝ) * f 0 z
  rw [Rat.cast_zero, sub_pos]

private theorem projection_ratioCut (a x : X) (ha : 0 ≤ a) (r : ℚ) :
    eventProjection ((supportRatio a x).cut r).1 a =
      eventProjection (σ (x - (r : ℝ) • a)⁺) a := by
  rw [supportRatio_cut_eq_support_posPart a x ha r, inf_comm,
    ← eventProjection_comp_nonneg ha,
    (eventProjection_eq_self_iff _ _).mpr le_rfl]

section Transport

variable {D : Type*} [CompleteBooleanAlgebra D]
  {ν : BooleanSigmaMeasureData D (fun u : ℕ → D => ⨆ n, u n)}
  {q : BooleanNakanoExponent (fun u : ℕ → D => ⨆ n, u n) (fun _ => isLUB_iSup)}

local notation "Y" => BooleanNakanoSpace ν q

/-- The map on support events carries every rational cut of a ratio to
the corresponding target cut. This uses only the lattice-linear isometry. -/
theorem supportEventHom_ratioCut (J : LatticeLinearIsometry X Y) (a x : X) (ha : 0 ≤ a)
    (r : ℚ) :
    supportEventHom J a ha ((supportRatio a x).cut r) =
      (supportRatio (J a) (J x)).cut r := by
  have ha' : 0 ≤ J a := J.map_zero.symm.le.trans (J.toLatticeLinearMap.monotone ha)
  let b := (x - (r : ℝ) • a)⁺
  have hb : 0 ≤ b := posPart_nonneg _
  have eb : J b = (J x - (r : ℝ) • J a)⁺ := by
    change J ((x - (r : ℝ) • a) ⊔ 0) = (J x - (r : ℝ) • J a) ⊔ 0
    rw [J.map_sup, J.map_zero, J.map_sub, J.map_smul]
  apply (supportComponentOrderIso (J a) ha').injective
  apply Subtype.ext
  change eventProjection (supportEventHom J a ha ((supportRatio a x).cut r)).1 (J a) =
    eventProjection ((supportRatio (J a) (J x)).cut r).1 (J a)
  rw [supportEventHom_projection, projection_ratioCut a x ha r,
    projection_ratioCut (J a) (J x) ha' r]
  have h := map_principalProjection J b a hb
  rw [eb] at h
  exact h

/-- The induced scalar map transports the ratio with any positive anchor. -/
theorem supportScalarMap_ratio (J : LatticeLinearIsometry X Y) (a x : X) (ha : 0 ≤ a)
    (hJ : ∀ y, cutModular (J y) = cutModular y) :
    supportScalarMap J a ha hJ (supportRatio a x) = supportRatio (J a) (J x) := by
  apply IntrinsicRationalScalar.ext
  intro r
  rw [supportScalarMap_cut, supportEventHom_ratioCut J a x ha]

/-- Multiplication of the transported ratio by the target anchor recovers
the image of the source principal-band projection. -/
theorem fromSupportScalar_transport_ratio (J : LatticeLinearIsometry X Y) (a x : X)
    (ha : 0 ≤ a) (hJ : ∀ y, cutModular (J y) = cutModular y) :
    fromSupportScalar (J a) (supportScalarMap J a ha hJ (supportRatio a x)) =
      (J (eventProjection (σ a) x)).scalar := by
  rw [supportScalarMap_ratio, fromSupportScalar_supportRatio, map_principalProjection J a x ha]

end Transport
end
end NakanoLattices.BooleanNakanoSpace
