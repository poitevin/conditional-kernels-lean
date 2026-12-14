import NakanoLattices.ConditionalLaws.ChangeAnchorDensity
import NakanoLattices.ConditionalLaws.Support
import NakanoLattices.Conditioning.ConditionalLawAlgebraTransport

/-! Restricting an anchored law to the original algebra below a smaller event. -/

namespace NakanoLattices

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joins" => fun f : ℕ → C => ⨆ n, f n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "liftScalar" => intrinsicScalarOrderIsoOfBooleanIso
local instance restrictedLawIdeal {D : Type*} [CompleteBooleanAlgebra D] (d : D) :
    CompleteBooleanAlgebra (Iic d) := principalIdealCompleteBooleanAlgebra d

/-- A relative algebra below `d` inside a relative algebra below `e`
has the same events as the original relative algebra below `d`. -/
def nestedRelativeOrderIso {d e : C} (hde : d ≤ e) : Iic (⟨d, hde⟩ : Iic e) ≃o Iic d where
  toFun c := ⟨c.1.1, c.2⟩
  invFun c := ⟨⟨c.1, c.2.trans hde⟩, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem nestedRelativeOrderIso_conditioningOnEvent {d e : C} (hde : d ≤ e)
    (H : BooleanSubalgebra (Iic e)) (hd : (⟨d, hde⟩ : Iic e) ∈ H) :
    (conditioningOnEvent (⟨d, hde⟩ : Iic e) H hd).map
        (booleanHomOfOrderIso (nestedRelativeOrderIso hde)) = restrictBooleanSubalgebra hde H := by
  apply le_antisymm
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨c.1, hc, Subtype.ext (inf_eq_right.mpr c.2)⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨⟨d, hde⟩ ⊓ c, inf_le_left⟩, H.inf_mem hd hc, rfl⟩

theorem nestedRelativeOrderIso_scalar {d e : C} (hde : d ≤ e) (f : Scalar) :
    liftScalar (nestedRelativeOrderIso hde) (booleanScalarRestrict (⟨d, hde⟩ : Iic e)
      (booleanScalarRestrict e f)) = booleanScalarRestrict d f := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicScalarOrderIsoOfBooleanIso_cut]
  apply Subtype.ext
  change d ⊓ (e ⊓ f.cut q) = d ⊓ f.cut q
  rw [← inf_assoc, inf_eq_left.mpr hde]

namespace BooleanNakanoSpace

variable {μ : BooleanSigmaMeasureData C (fun f : ℕ → C => ⨆ n, f n)}
  {p : BooleanNakanoExponent (fun f : ℕ → C => ⨆ n, f n) (fun _ => isLUB_iSup)}
  (a : BooleanNakanoSpace μ p) {d : C}

local notation "e" => booleanScalarSupport joins joinLUB a.scalar
local notation "ν" => conditionalScaleSupportMeasure a
local notation "hν" => conditionalScaleSupportMeasure_finite a
local notation "divS" => booleanScalarDiv joins joinLUB

set_option maxHeartbeats 800000 in
/-- The restriction of a law on the weighted support is the law of the
restricted ratios with the restricted anchor measure and conditioning algebra. -/
theorem anchorConditionalLaw_restrict (hde : d ≤ e) (H : BooleanSubalgebra (Iic e))
    (hH : IsCountableSupClosed (fun f : ℕ → Iic e => ⨆ n, f n) H) (hd : (⟨d, hde⟩ : Iic e) ∈ H)
    {ι : Type*} [Countable ι] (u : ι → BooleanNakanoSpace μ p)
    (L : (ι → ℝ) → ℝ) (hL : Measurable L) (M : ℝ≥0) (hM : ∀ z, |L z| ≤ (M : ℝ)) :
    liftScalar (nestedRelativeOrderIso hde) (booleanScalarRestrict (⟨d, hde⟩ : Iic e)
      (booleanConditionalLaw (fun i => supportRatio a (u i)) ν hν H hH L hL M hM)) =
      booleanConditionalLaw (fun i => booleanScalarRestrict d (divS (u i).scalar a.scalar))
        (anchorWeightOn a hde) (anchorWeightOn_finite a hde) (restrictBooleanSubalgebra hde H)
        (restrictBooleanSubalgebra_countablyClosed hde H hH) L hL M hM := by
  let c : Iic e := ⟨d, hde⟩
  let j := nestedRelativeOrderIso hde
  let H₀ := conditioningOnEvent c H hd
  let hH₀ := conditioningOnEvent_countablyClosed c H hH hd
  let ν₀ := booleanRestrictMeasure c ν
  let hν₀ := booleanRestrictMeasure_finite c ν hν
  let z := fun i => supportRatio a (u i)
  have hj (x : Iic c) : (anchorWeightOn a hde).mass (j x) = ν₀.mass x := rfl
  have ht := booleanConditionalLaw_transport ν₀ hν₀ H₀ hH₀ (anchorWeightOn a hde) j hj
    (fun i => booleanScalarRestrict c (z i)) L hL M hM
  have hz (i : ι) : liftScalar j (booleanScalarRestrict c (z i)) =
      booleanScalarRestrict d (divS (u i).scalar a.scalar) :=
    nestedRelativeOrderIso_scalar hde (divS (u i).scalar a.scalar)
  have htrace : H₀.map (booleanHomOfOrderIso j) = restrictBooleanSubalgebra hde H :=
    nestedRelativeOrderIso_conditioningOnEvent hde H hd
  rw [booleanConditionalLaw_restrict c ν hν H hH hd z L hL M hM]
  simpa only [hz, htrace] using ht.symm

/-- The law on a conditioning event is determined by the entire old law. -/
theorem sameAnchorConditionalLaw_restrict (hde : d ≤ e) (H : BooleanSubalgebra (Iic e))
    (hH : IsCountableSupClosed (fun f : ℕ → Iic e => ⨆ n, f n) H) (hd : (⟨d, hde⟩ : Iic e) ∈ H)
    {ι : Type*} [Countable ι] (u v : ι → BooleanNakanoSpace μ p)
    (h : SameBooleanConditionalLaw (fun i => supportRatio a (u i)) ν hν H hH
      (fun i => supportRatio a (v i))) :
    SameBooleanConditionalLaw (fun i => booleanScalarRestrict d (divS (u i).scalar a.scalar))
      (anchorWeightOn a hde) (anchorWeightOn_finite a hde) (restrictBooleanSubalgebra hde H)
      (restrictBooleanSubalgebra_countablyClosed hde H hH)
      (fun i => booleanScalarRestrict d (divS (v i).scalar a.scalar)) := by
  intro L hL M hM
  rw [← anchorConditionalLaw_restrict a hde H hH hd u L hL M hM,
    ← anchorConditionalLaw_restrict a hde H hH hd v L hL M hM, h L hL M hM]

end BooleanNakanoSpace
end
end NakanoLattices
