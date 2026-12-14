import NakanoFoundations.SignedPower
import NakanoLattices.MeasureAlgebras.BooleanNakanoNormedLattice
import Nakano.ContinuousLogic.ManyBall

/-! Signed powers and the radius-wise exponent changes of §5.2 on the original Boolean algebra. -/

namespace NakanoLattices

open MeasureTheory Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ u, IsLUB (range u) (cSup u))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

private def changePower (x a b : ℝ) : ℝ := signedExponentPower (max 1 a / max 1 b) x

private theorem measurable_changePower {Z : Type*} [MeasurableSpace Z] {f p q : Z → ℝ}
    (hf : Measurable f) (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun z => changePower (f z) (p z) (q z)) :=
  measurable_signedExponentPower ((measurable_const.max hp).div (measurable_const.max hq)) hf

/-- The signed power of three cut scalars. The real Borel gate extends the
formula off the exponent intervals by using the same clamp as the modular. -/
def booleanSignedExponentChange (f p q : S) : S :=
  intrinsicJointBorelApply cSup hcSup ![f, p, q] (fun z => changePower (z 0) (z 1) (z 2))
    (measurable_changePower (measurable_pi_apply 0) (measurable_pi_apply 1) (measurable_pi_apply 2))

section Coordinates

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "F" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)

theorem booleanSignedExponentChange_coordinate (f p q : Z → ℝ)
    (hf : Measurable f) (hp : Measurable p) (hq : Measurable q) :
    booleanSignedExponentChange cSup hcSup (F f hf) (F p hp) (F q hq) =
      F (fun z => signedExponentPower (max 1 (p z) / max 1 (q z)) (f z))
        (measurable_changePower hf hp hq) := by
  let u : Fin 3 → Z → ℝ := ![f, p, q]
  have hu (i : Fin 3) : Measurable (u i) := by fin_cases i <;> assumption
  have htuple : (fun i => F (u i) (hu i)) = ![F f hf, F p hp, F q hq] := by
    funext i
    fin_cases i <;> rfl
  rw [booleanSignedExponentChange, ← htuple, intrinsicJointBorelApply_of_coordinate]
  rfl

private theorem coordinate_eq_of_pointwise_eq {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ z, f z = g z) : F f hf = F g hg := by
  obtain rfl := funext h
  rfl

end Coordinates

private theorem recover_coordinate {ι : Type*} [Countable ι] (u : ι → S) (i : ι) :
    (coordinateScalar (intrinsicJointBorel cSup hcSup u) hcSup (Function.eval i)
      (measurable_pi_apply i)).toRational = u i :=
  IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u i)

private theorem cutExponent_pos (a : ℝ) : 0 < max 1 a := zero_lt_one.trans_le (le_max_left _ _)

/-- The pointwise power identity as an equality of Boolean cut scalars. -/
theorem booleanNakanoPower_signedExponentChange (f p q : S) :
    booleanNakanoPower cSup hcSup (booleanSignedExponentChange cSup hcSup f p q) q =
      booleanNakanoPower cSup hcSup f p := by
  let u : Fin 3 → S := ![f, p, q]
  have hf := recover_coordinate cSup hcSup u 0
  have hp := recover_coordinate cSup hcSup u 1
  have hq := recover_coordinate cSup hcSup u 2
  change _ = f at hf
  change _ = p at hp
  change _ = q at hq
  rw [← hf, ← hp, ← hq, booleanSignedExponentChange_coordinate,
    booleanNakanoPower_coordinate, booleanNakanoPower_coordinate]
  apply coordinate_eq_of_pointwise_eq
  intro z
  rw [abs_signedExponentPower, ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ (cutExponent_pos (z 2)).ne']

/-- Integrating the power identity preserves the full extended-valued modular. -/
theorem booleanNakanoModular_signedExponentChange (m : BooleanSigmaMeasureData C cSup) (f p q : S) :
    booleanNakanoModular cSup hcSup m (booleanSignedExponentChange cSup hcSup f p q) q =
      booleanNakanoModular cSup hcSup m f p :=
  congrArg (booleanPositiveIntegral cSup hcSup m) (booleanNakanoPower_signedExponentChange cSup hcSup f p q)

theorem booleanSignedExponentChange_inverse (f p q : S) :
    booleanSignedExponentChange cSup hcSup (booleanSignedExponentChange cSup hcSup f p q) q p = f := by
  let u : Fin 3 → S := ![f, p, q]
  have hf := recover_coordinate cSup hcSup u 0
  have hp := recover_coordinate cSup hcSup u 1
  have hq := recover_coordinate cSup hcSup u 2
  change _ = f at hf
  change _ = p at hp
  change _ = q at hq
  rw [← hf, ← hp, ← hq, booleanSignedExponentChange_coordinate, booleanSignedExponentChange_coordinate]
  apply coordinate_eq_of_pointwise_eq
  intro z
  have hp' := cutExponent_pos (z 1)
  have hq' := cutExponent_pos (z 2)
  rw [signedExponentPower_comp (div_pos hp' hq') (div_pos hq' hp'),
    div_mul_div_cancel₀ hq'.ne', div_self hp'.ne', signedExponentPower_one]

theorem booleanSignedExponentChange_abs (f p q : S) :
    booleanSignedExponentChange cSup hcSup (booleanScalarAbs cSup hcSup f) p q =
      booleanScalarAbs cSup hcSup (booleanSignedExponentChange cSup hcSup f p q) := by
  let u : Fin 3 → S := ![f, p, q]
  have hf := recover_coordinate cSup hcSup u 0
  have hp := recover_coordinate cSup hcSup u 1
  have hq := recover_coordinate cSup hcSup u 2
  change _ = f at hf
  change _ = p at hp
  change _ = q at hq
  rw [← hf, ← hp, ← hq, booleanScalarAbs_coordinate, booleanSignedExponentChange_coordinate,
    booleanSignedExponentChange_coordinate, booleanScalarAbs_coordinate]
  exact coordinate_eq_of_pointwise_eq cSup hcSup _ _ _ (fun _ => signedExponentPower_abs _ _)

theorem booleanSignedExponentChange_monotone (p q : S) :
    Monotone (fun f => booleanSignedExponentChange cSup hcSup f p q) := by
  intro f g hfg
  change booleanSignedExponentChange cSup hcSup f p q ≤ booleanSignedExponentChange cSup hcSup g p q
  let u : Fin 4 → S := ![f, g, p, q]
  have hf := recover_coordinate cSup hcSup u 0
  have hg := recover_coordinate cSup hcSup u 1
  have hp := recover_coordinate cSup hcSup u 2
  have hq := recover_coordinate cSup hcSup u 3
  change _ = f at hf
  change _ = g at hg
  change _ = p at hp
  change _ = q at hq
  rw [← hf, ← hg] at hfg
  rw [← hf, ← hg, ← hp, ← hq, booleanSignedExponentChange_coordinate,
    booleanSignedExponentChange_coordinate]
  have hbad := (coordinateScalar_le_iff cSup hcSup _ _ _ _ _).mp hfg
  apply (coordinateScalar_le_iff cSup hcSup _ _ _ _ _).mpr
  apply le_bot_iff.mp
  refine (coordinateValue_mono cSup hcSup _ _ _ ?_).trans_eq hbad
  intro z hz
  exact lt_of_not_ge fun h => (not_lt_of_ge
    (signedExponentPower_monotone (div_pos (cutExponent_pos (z 2)) (cutExponent_pos (z 3))) h)) hz

namespace BooleanNakanoSpace

variable {cSup hcSup} {m : BooleanSigmaMeasureData C cSup}
  (p q : BooleanNakanoExponent cSup hcSup)

local notation "Θ" => booleanNakanoModular cSup hcSup m

/-- Change the exponent of a finite-modular vector on the same Boolean measure algebra. -/
def exponentChange (f : BooleanNakanoSpace m p) : BooleanNakanoSpace m q :=
  ⟨booleanSignedExponentChange cSup hcSup f.scalar p.scalar q.scalar,
    (booleanNakanoModular_signedExponentChange cSup hcSup m f.scalar p.scalar q.scalar).trans_lt
      f.finite_modular⟩

@[simp] theorem exponentChange_scalar (f : BooleanNakanoSpace m p) :
    (exponentChange p q f).scalar = booleanSignedExponentChange cSup hcSup f.scalar p.scalar q.scalar := rfl

/-- On the Boolean-full exponent domain this is exactly the Borel formula of §5.2. -/
theorem exponentChange_scalar_eq_borel (f : BooleanNakanoSpace m p) :
    (exponentChange p q f).scalar = intrinsicJointBorelApply cSup hcSup ![f.scalar, p.scalar, q.scalar]
      (fun z => signedExponentPower (z 1 / z 2) (z 0))
      (measurable_signedExponentPower ((measurable_pi_apply 1).div (measurable_pi_apply 2))
        (measurable_pi_apply 0)) := by
  let u : Fin 3 → S := ![f.scalar, p.scalar, q.scalar]
  let β := intrinsicJointBorel cSup hcSup u
  have hfull (i : Fin 3) (r : BooleanNakanoExponent cSup hcSup) (hi : u i = r.scalar) :
      β.value ((Function.eval i) ⁻¹' Icc r.lower r.upper) (measurable_pi_apply i measurableSet_Icc) = ⊤ := by
    let γ := β.comap (Function.eval i) (measurable_pi_apply i)
    change γ.value (Icc r.lower r.upper) measurableSet_Icc = ⊤
    rw [γ.value_eq_of_ratUpperCuts (booleanScalarEvaluation cSup hcSup r.scalar)
      (fun t => (intrinsicJointBorel_coordinateCut cSup hcSup u i t).trans
        (hi ▸ (booleanScalarEvaluation_cut cSup hcSup (u i) t).symm)) measurableSet_Icc]
    exact r.full
  rw [exponentChange_scalar, booleanSignedExponentChange]
  apply intrinsicJointBorelApply_eq_of_eqOn cSup hcSup u
    ((measurable_pi_apply (1 : Fin 3) measurableSet_Icc).inter
      (measurable_pi_apply (2 : Fin 3) measurableSet_Icc))
  · rw [β.map_inter hcSup _ _ (measurable_pi_apply (1 : Fin 3) measurableSet_Icc)
      (measurable_pi_apply (2 : Fin 3) measurableSet_Icc), hfull 1 p rfl, hfull 2 q rfl, inf_top_eq]
  · intro z hz
    change z 1 ∈ Icc p.lower p.upper ∧ z 2 ∈ Icc q.lower q.upper at hz
    simp only [changePower, max_eq_right (p.one_le_lower.trans hz.1.1),
      max_eq_right (q.one_le_lower.trans hz.2.1)]

theorem exponentChange_modular (f : BooleanNakanoSpace m p) :
    Θ (exponentChange p q f).scalar q.scalar = Θ f.scalar p.scalar :=
  booleanNakanoModular_signedExponentChange cSup hcSup m f.scalar p.scalar q.scalar

@[simp] theorem exponentChange_inverse (f : BooleanNakanoSpace m p) :
    exponentChange q p (exponentChange p q f) = f :=
  BooleanNakanoSpace.ext (booleanSignedExponentChange_inverse cSup hcSup f.scalar p.scalar q.scalar)

theorem exponentChange_monotone : Monotone (exponentChange (m := m) p q) :=
  fun _ _ h => booleanSignedExponentChange_monotone cSup hcSup p.scalar q.scalar h

/-- Reversing the exponent change gives the inverse order isomorphism. -/
def exponentChangeOrderIso : BooleanNakanoSpace m p ≃o BooleanNakanoSpace m q where
  toFun := exponentChange p q
  invFun := exponentChange q p
  left_inv := exponentChange_inverse p q
  right_inv := exponentChange_inverse q p
  map_rel_iff' := by
    intro f g
    change exponentChange p q f ≤ exponentChange p q g ↔ f ≤ g
    constructor
    · intro h
      simpa only [exponentChange_inverse] using exponentChange_monotone q p h
    · exact fun h => exponentChange_monotone p q h

theorem exponentChange_sup (f g : BooleanNakanoSpace m p) :
    exponentChange p q (f ⊔ g) = exponentChange p q f ⊔ exponentChange p q g :=
  (exponentChangeOrderIso p q).map_sup f g

theorem exponentChange_inf (f g : BooleanNakanoSpace m p) :
    exponentChange p q (f ⊓ g) = exponentChange p q f ⊓ exponentChange p q g :=
  (exponentChangeOrderIso p q).map_inf f g

theorem exponentChange_abs (f : BooleanNakanoSpace m p) : exponentChange p q |f| = |exponentChange p q f| := by
  apply BooleanNakanoSpace.ext
  rw [exponentChange_scalar, scalar_abs, scalar_abs, exponentChange_scalar,
    booleanSignedExponentChange_abs]

/-- On a nonnegative anchor the signed change is the ordinary positive power. -/
theorem exponentChange_scalar_eq_power_of_nonneg (f : BooleanNakanoSpace m p) (hf : 0 ≤ f) :
    (exponentChange p q f).scalar = intrinsicJointBorelApply cSup hcSup ![f.scalar, p.scalar, q.scalar]
      (fun z => |z 0| ^ (z 1 / z 2))
      ((measurable_pi_apply (0 : Fin 3)).abs.pow ((measurable_pi_apply 1).div (measurable_pi_apply 2))) := by
  have habs : |exponentChange p q f| = exponentChange p q f := by
    rw [← exponentChange_abs, abs_of_nonneg hf]
  conv_lhs => rw [← habs, scalar_abs, exponentChange_scalar_eq_borel]
  unfold intrinsicJointBorelApply
  rw [booleanScalarAbs_coordinate]
  simp only [abs_signedExponentPower]

theorem exponentChange_norm_le_one_iff (f : BooleanNakanoSpace m p) :
    ‖exponentChange p q f‖ ≤ 1 ↔ ‖f‖ ≤ 1 := by
  rw [norm_le_one_iff_modular_le_one, norm_le_one_iff_modular_le_one, exponentChange_modular]

private theorem radius_pos (n : BallRadius) : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos

/-- Apply the signed power at unit scale, then return to the declared radius. -/
def radiusExponentChange (n : BallRadius) (f : BooleanNakanoSpace m p) : BooleanNakanoSpace m q :=
  ((n : ℕ) : ℝ) • exponentChange p q ((((n : ℕ) : ℝ)⁻¹) • f)

theorem radiusExponentChange_normalize (n : BallRadius) (f : BooleanNakanoSpace m p) :
    (((n : ℕ) : ℝ)⁻¹) • radiusExponentChange p q n f =
      exponentChange p q ((((n : ℕ) : ℝ)⁻¹) • f) := by
  rw [radiusExponentChange, smul_smul, inv_mul_cancel₀ (radius_pos n).ne', one_smul]

theorem radiusExponentChange_modular (n : BallRadius) (f : BooleanNakanoSpace m p) :
    Θ ((((n : ℕ) : ℝ)⁻¹) • radiusExponentChange p q n f).scalar q.scalar =
      Θ ((((n : ℕ) : ℝ)⁻¹) • f).scalar p.scalar := by
  rw [radiusExponentChange_normalize, exponentChange_modular]

theorem radiusExponentChange_norm_le_iff (n : BallRadius) (f : BooleanNakanoSpace m p) :
    ‖radiusExponentChange p q n f‖ ≤ (n : ℕ) ↔ ‖f‖ ≤ (n : ℕ) := by
  rw [norm_le_iff_modular_inv_smul_le_one _ (radius_pos n),
    norm_le_iff_modular_inv_smul_le_one _ (radius_pos n), radiusExponentChange_modular]

theorem radiusExponentChange_inverse (n : BallRadius) (f : BooleanNakanoSpace m p) :
    radiusExponentChange q p n (radiusExponentChange p q n f) = f := by
  change ((n : ℕ) : ℝ) • exponentChange q p ((((n : ℕ) : ℝ)⁻¹) • radiusExponentChange p q n f) = f
  rw [radiusExponentChange_normalize, exponentChange_inverse,
    smul_smul, mul_inv_cancel₀ (radius_pos n).ne', one_smul]

/-- The radius-dependent maps are bijections between the original many-ball sorts. -/
def exponentChangeBallEquiv (n : BallRadius) : ClosedBall (BooleanNakanoSpace m p) n ≃
    ClosedBall (BooleanNakanoSpace m q) n where
  toFun f := ⟨radiusExponentChange p q n f.1, (radiusExponentChange_norm_le_iff p q n f.1).mpr f.2⟩
  invFun g := ⟨radiusExponentChange q p n g.1, (radiusExponentChange_norm_le_iff q p n g.1).mpr g.2⟩
  left_inv f := Subtype.ext (radiusExponentChange_inverse p q n f.1)
  right_inv g := Subtype.ext (radiusExponentChange_inverse q p n g.1)

end BooleanNakanoSpace
end
end NakanoLattices
