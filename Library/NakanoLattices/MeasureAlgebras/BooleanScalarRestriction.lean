import NakanoFoundations.PrincipalIdeal
import NakanoLattices.MeasureAlgebras.BooleanScalarTransport

/-! Restrict cuts and Boolean evaluations to a principal ideal. -/

namespace NakanoLattices

open MeasureTheory Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C]
  (cSup : (ℕ → C) → C) (hcSup : ∀ u, IsLUB (range u) (cSup u))

local notation "S" => IntrinsicRationalScalar C ⊥ ⊤

section Restriction

variable (e : C)

local instance : BooleanAlgebra (Iic e) := principalIdealBooleanAlgebra e

private def eventRestriction : BoundedLatticeHom C (Iic e) where
  toFun b := ⟨e ⊓ b, inf_le_left⟩
  map_sup' a b := Subtype.ext (inf_sup_left e a b)
  map_inf' a b := Subtype.ext (inf_inf_distrib_left e a b)
  map_top' := Subtype.ext (inf_top_eq e)
  map_bot' := Subtype.ext (inf_bot_eq e)

private theorem eventRestriction_leftOrdContinuous : LeftOrdContinuous (eventRestriction e) := by
  intro s a ha
  constructor
  · rintro _ ⟨b, hb, rfl⟩
    exact inf_le_inf_left e (ha.1 hb)
  · intro b hb
    change e ⊓ a ≤ b.1
    rw [inf_comm e a]
    apply (isCompl_compl : IsCompl e eᶜ).le_sup_right_iff_inf_left_le.mp
    apply ha.2
    intro d hd
    apply (isCompl_compl : IsCompl e eᶜ).le_sup_right_iff_inf_left_le.mpr
    rw [inf_comm d e]
    exact hb ⟨d, hd, rfl⟩

/-- Restriction of a scalar to the original relative algebra, by intersecting each cut. -/
def booleanScalarRestrict (f : S) : IntrinsicRationalScalar (Iic e) ⊥ ⊤ :=
  intrinsicScalarMap (eventRestriction e) (eventRestriction_leftOrdContinuous e) f

@[simp] theorem booleanScalarRestrict_cut (f : S) (t : ℚ) :
    ((booleanScalarRestrict e f).cut t : C) = e ⊓ f.cut t := rfl

theorem booleanScalarRestrict_monotone : Monotone (booleanScalarRestrict e) :=
  intrinsicScalarMap_monotone (eventRestriction e) (eventRestriction_leftOrdContinuous e)

local notation "joins" => principalIdealCountableSup cSup hcSup e
local notation "joinsLUB" => principalIdealCountableSup_isLUB cSup hcSup e

/-- Restrict every Borel event to the original relative algebra below `e`. -/
def booleanEvaluationRestrict {Z : Type*} [MeasurableSpace Z] (β : SigmaBooleanEvaluation Z C cSup) :
    SigmaBooleanEvaluation Z (Iic e) joins :=
  β.map joins hcSup joinsLUB (eventRestriction e) (eventRestriction_leftOrdContinuous e)

@[simp] theorem booleanEvaluationRestrict_value {Z : Type*} [MeasurableSpace Z]
    (β : SigmaBooleanEvaluation Z C cSup) {D : Set Z} (hD : MeasurableSet D) :
    ((booleanEvaluationRestrict cSup hcSup e β).value D hD : C) = e ⊓ β.value D hD := rfl

/-- Borel values of a restricted scalar are the intersections of its
original Borel values with the relative event. -/
theorem booleanScalarEvaluation_restrict_value (f : S)
    (dSup : (ℕ → Iic e) → Iic e) (hdSup : ∀ u, IsLUB (range u) (dSup u))
    {D : Set ℝ} (hD : MeasurableSet D) :
    ((booleanScalarEvaluation dSup hdSup (booleanScalarRestrict e f)).value D hD : C) =
      e ⊓ (booleanScalarEvaluation cSup hcSup f).value D hD := by
  let α := (booleanScalarEvaluation cSup hcSup f).map dSup hcSup hdSup
    (eventRestriction e) (eventRestriction_leftOrdContinuous e)
  have hr (q : ℚ) : (booleanScalarEvaluation dSup hdSup (booleanScalarRestrict e f)).value
      (Ioi (q : ℝ)) measurableSet_Ioi = α.value (Ioi (q : ℝ)) measurableSet_Ioi := by
    apply Subtype.ext
    rw [booleanScalarEvaluation_cut]
    change e ⊓ f.cut q = e ⊓ (booleanScalarEvaluation cSup hcSup f).value (Ioi (q : ℝ)) measurableSet_Ioi
    rw [booleanScalarEvaluation_cut]
  exact congrArg Subtype.val
    (SigmaBooleanEvaluation.value_eq_of_ratUpperCuts _ α hr hD)

theorem booleanScalarRestrict_jointBorelApply_of_isLUB {ι : Type*} [Countable ι] (f : ι → S)
    (H : (ι → ℝ) → ℝ) (hH : Measurable H) :
    booleanScalarRestrict e (intrinsicJointBorelApply cSup hcSup f H hH) =
      intrinsicJointBorelApply joins joinsLUB (fun i => booleanScalarRestrict e (f i)) H hH :=
  intrinsicScalarMap_jointBorelApply cSup joins hcSup joinsLUB (eventRestriction e)
    (eventRestriction_leftOrdContinuous e) f H hH

theorem booleanScalarRestrict_abs (f : S) :
    booleanScalarRestrict e (booleanScalarAbs cSup hcSup f) =
      booleanScalarAbs joins joinsLUB (booleanScalarRestrict e f) :=
  booleanScalarRestrict_jointBorelApply_of_isLUB cSup hcSup e (fun _ : Fin 1 => f) (fun z => |z 0|)
    (measurable_pi_apply (0 : Fin 1)).abs

end Restriction

end
end NakanoLattices
