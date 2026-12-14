import NakanoLattices.MeasureAlgebras.BooleanScalarProducts
import NakanoLattices.Stability.TupleNormalization
import NakanoLattices.MeasureAlgebras.BooleanScalarRestriction

/-! The ratios of §5.3, evaluated inside the original relative support algebra. -/

namespace NakanoLattices

open MeasureTheory Nakano.ContinuousLogic Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ u, IsLUB (range u) (cSup u))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

section Restriction

variable (e : C)

local instance : BooleanAlgebra (Iic e) := principalIdealBooleanAlgebra e

local notation "joins" => principalIdealCountableSup cSup hcSup e
local notation "joinsLUB" => principalIdealCountableSup_isLUB cSup hcSup e

theorem booleanScalarRestrict_signedExponentChange (f p q : S) :
    booleanScalarRestrict e (booleanSignedExponentChange cSup hcSup f p q) =
      booleanSignedExponentChange joins joinsLUB (booleanScalarRestrict e f)
        (booleanScalarRestrict e p) (booleanScalarRestrict e q) := by
  unfold booleanSignedExponentChange
  rw [booleanScalarRestrict_jointBorelApply_of_isLUB cSup hcSup e]
  congr 1
  funext i
  fin_cases i <;> rfl

end Restriction

section Coordinates

variable {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup)

local notation "F" => fun h hh => IntrinsicRealScalar.toRational (coordinateScalar β hcSup h hh)

private theorem coordinate_leOn {D : Set Z} (hD : MeasurableSet D) (hfull : β.value D hD = ⊤)
    {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g) (hfg : ∀ z ∈ D, f z ≤ g z) : F f hf ≤ F g hg := by
  have hnull : β.value Dᶜ hD.compl = ⊥ := by rw [β.map_compl D hD, hfull, compl_top]
  apply (coordinateScalar_le_iff cSup hcSup β f g hf hg).mpr
  exact le_bot_iff.mp ((coordinateValue_mono cSup hcSup β (measurableSet_lt hg hf) hD.compl
    (fun z hz hzD => (not_lt_of_ge (hfg z hzD)) hz)).trans_eq hnull)

private theorem coordinate_eqOn {D : Set Z} (hD : MeasurableSet D) (hfull : β.value D hD = ⊤)
    {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g) (hfg : EqOn f g D) : F f hf = F g hg :=
  le_antisymm (coordinate_leOn cSup hcSup β hD hfull hf hg fun _ hz => (hfg hz).le)
    (coordinate_leOn cSup hcSup β hD hfull hg hf fun _ hz => (hfg hz).ge)

end Coordinates

theorem ratio_mul_of_domination {x a : ℝ} (h : |x| ≤ a) : a * (x / a) = x := by
  by_cases ha : a = 0
  · have hx : x = 0 := abs_eq_zero.mp (le_antisymm (ha ▸ h) (abs_nonneg _))
    simp [hx]
  · rw [mul_comm, div_mul_cancel₀ _ ha]

/-- The ratio has absolute value at most one and factors the vector before
and after the signed power, using the same joint Boolean coordinates. -/
theorem dominatedRatio (f a p q : S) (h : booleanScalarAbs cSup hcSup f ≤ a) :
    let z := booleanScalarDiv cSup hcSup f a
    booleanScalarAbs cSup hcSup z ≤ booleanScalarConst cSup hcSup 1 ∧
      booleanScalarMul cSup hcSup a z = f ∧
      booleanScalarMul cSup hcSup (booleanSignedExponentChange cSup hcSup a p q)
        (booleanSignedExponentChange cSup hcSup z p q) = booleanSignedExponentChange cSup hcSup f p q := by
  let u : Fin 4 → S := ![f, a, p, q]
  let β := intrinsicJointBorel cSup hcSup u
  have hcut (i : Fin 4) :
      (coordinateScalar β hcSup (Function.eval i) (measurable_pi_apply i)).toRational = u i :=
    IntrinsicRationalScalar.ext (intrinsicJointBorel_coordinateCut cSup hcSup u i)
  have hf : _ = f := hcut 0
  have ha : _ = a := hcut 1
  have hp : _ = p := hcut 2
  have hq : _ = q := hcut 3
  let D : Set (Fin 4 → ℝ) := {z | |z 0| ≤ z 1}
  have hD : MeasurableSet D := measurableSet_le (measurable_pi_apply (0 : Fin 4)).abs (measurable_pi_apply 1)
  have habs : (coordinateScalar β hcSup (fun z => |Function.eval (0 : Fin 4) z|)
      (measurable_pi_apply (0 : Fin 4)).abs).toRational ≤
      (coordinateScalar β hcSup (Function.eval 1) (measurable_pi_apply 1)).toRational := by
    calc
      _ = booleanScalarAbs cSup hcSup f :=
        (booleanScalarAbs_coordinate cSup hcSup β (Function.eval (0 : Fin 4))
          (measurable_pi_apply 0)).symm.trans (congrArg (booleanScalarAbs cSup hcSup) hf)
      _ ≤ a := h
      _ = _ := ha.symm
  have hnull := (coordinateScalar_le_iff cSup hcSup β _ _ _ _).mp habs
  have hfull : β.value D hD = ⊤ := by
    let E : Set (Fin 4 → ℝ) := {z | z 1 < |z 0|}
    have hE : MeasurableSet E := measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0).abs
    have he : D = Eᶜ := by
      ext z
      change |z 0| ≤ z 1 ↔ ¬z 1 < |z 0|
      exact not_lt.symm
    rw [show β.value D hD = β.value Eᶜ hE.compl from by congr 1, β.map_compl E hE, hnull, compl_bot]
  dsimp only
  rw [← hf, ← ha, ← hp, ← hq]
  rw [booleanScalarConst_coordinate cSup hcSup β 1]
  simp only [booleanScalarDiv_coordinate, booleanScalarAbs_coordinate,
    booleanSignedExponentChange_coordinate, booleanScalarMul_coordinate]
  refine ⟨coordinate_leOn cSup hcSup β hD hfull _ _ ?_, coordinate_eqOn cSup hcSup β hD hfull _ _ ?_,
    coordinate_eqOn cSup hcSup β hD hfull _ _ ?_⟩
  · intro z hz
    change |z 0 / z 1| ≤ 1
    have ha1 : 0 ≤ z 1 := (abs_nonneg _).trans hz
    rw [abs_div, abs_of_nonneg ha1]
    by_cases ha0 : z 1 = 0
    · simp [ha0]
    · exact (div_le_one (lt_of_le_of_ne ha1 (Ne.symm ha0))).mpr hz
  · intro z hz
    exact ratio_mul_of_domination hz
  · intro z hz
    let c := max 1 (z 2) / max 1 (z 3)
    have hc : 0 < c := div_pos (zero_lt_one.trans_le (le_max_left _ _))
      (zero_lt_one.trans_le (le_max_left _ _))
    have ha0 : 0 ≤ z 1 := (abs_nonneg _).trans hz
    change signedExponentPower c (z 1) * signedExponentPower c (z 0 / z 1) = signedExponentPower c (z 0)
    calc
      _ = (z 1) ^ c * signedExponentPower c (z 0 / z 1) := by
        rw [show signedExponentPower c (z 1) = (z 1) ^ c from by
          simp [signedExponentPower, not_lt_of_ge ha0, abs_of_nonneg ha0]]
      _ = signedExponentPower c (z 1 * (z 0 / z 1)) := (signedExponentPower_mul_nonneg hc ha0 _).symm
      _ = _ := congrArg (signedExponentPower c) (ratio_mul_of_domination hz)

namespace BooleanNakanoSpace

variable {cSup hcSup} {m : BooleanSigmaMeasureData C cSup} {p q : BooleanNakanoExponent cSup hcSup}
  {n : ℕ} (radii : Fin n → BallRadius) (f : ∀ i, ClosedBall (BooleanNakanoSpace m p) (radii i))

local notation "a" => tupleAnchor radii f
local notation "e" => booleanScalarSupport cSup hcSup (BooleanNakanoSpace.scalar a)
local notation "joins" => principalIdealCountableSup cSup hcSup e
local notation "joinsLUB" => principalIdealCountableSup_isLUB cSup hcSup e
local notation "restrict" => booleanScalarRestrict e
local instance : BooleanAlgebra (Iic e) := principalIdealBooleanAlgebra e

/-- The normalized coordinate divided by the anchor on its original support. -/
def tupleRatio (i : Fin n) : IntrinsicRationalScalar (Iic e) ⊥ ⊤ :=
  booleanScalarDiv joins joinsLUB (restrict (normalizedCoordinate radii f i).scalar) (restrict (a).scalar)

/-- The ratio is bounded by one and factors both normalized coordinates on the same support. -/
theorem tupleRatio_spec (i : Fin n) :
    let z := tupleRatio radii f i
    booleanScalarAbs joins joinsLUB z ≤ booleanScalarConst joins joinsLUB 1 ∧
      booleanScalarMul joins joinsLUB (restrict (a).scalar) z = restrict (normalizedCoordinate radii f i).scalar ∧
      booleanScalarMul joins joinsLUB (restrict (exponentChange p q a).scalar)
        (booleanSignedExponentChange joins joinsLUB z (restrict p.scalar) (restrict q.scalar)) =
          restrict (exponentChange p q (normalizedCoordinate radii f i)).scalar := by
  have h := booleanScalarRestrict_monotone e
    (scalar_le_iff.mpr (abs_normalizedCoordinate_le_tupleAnchor radii f i))
  rw [scalar_abs, booleanScalarRestrict_abs] at h
  simp only [tupleRatio, exponentChange_scalar, booleanScalarRestrict_signedExponentChange]
  exact dominatedRatio joins joinsLUB _ _ _ _ h

end BooleanNakanoSpace
end
end NakanoLattices
