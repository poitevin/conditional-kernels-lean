import NakanoLattices.Conditioning.BooleanL1Coordinates
import NakanoLattices.Conditioning.BooleanFixedAlgebra

/-! Measure-preserving Boolean actions lift to linear isometries of the original L¹. -/

namespace NakanoLattices

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

variable {C : Type*} [CompleteBooleanAlgebra C]

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "joinLUB" => fun _ => isLUB_iSup
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤
local notation "constS" => booleanScalarConst joinSeq joinLUB

section Transport

local notation "j[" e "]" => booleanHomOfOrderIso e
local notation "hj[" e "]" => booleanHomOfOrderIso_continuous e
local notation "J[" e "]" => intrinsicScalarMap j[e] hj[e]

private theorem l1ScalarMap_const (e : C ≃o C) (r : ℝ) : J[e] (constS r) = constS r := by
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [intrinsicScalarMap_cut, booleanScalarConst_cut]
  split <;> simp

private theorem l1Modular_map (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (f : Scalar) :
    booleanNakanoModular joinSeq joinLUB m (J[e] f) (constS 1) =
      booleanNakanoModular joinSeq joinLUB m f (constS 1) := by
  have h := intrinsicScalarMap_booleanNakanoModular joinSeq joinSeq joinLUB joinLUB
    j[e] hj[e] m m he f (constS 1)
  rwa [l1ScalarMap_const] at h

private def mapL1Vector (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (f : BooleanL1 m) : BooleanL1 m := by
  refine ⟨J[e] f.scalar, ?_⟩
  change booleanNakanoModular joinSeq joinLUB m (J[e] f.scalar) (constS 1) < ∞
  rw [l1Modular_map m e he]
  exact f.finite_modular

/-- Pull an original L¹ scalar along a measure-preserving Boolean automorphism. -/
def booleanL1Map (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) : BooleanL1 m →ₗᵢ[ℝ] BooleanL1 m := by
  refine { toFun := mapL1Vector m e he, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro f g
    apply BooleanNakanoSpace.ext
    change J[e] (booleanScalarAdd joinSeq joinLUB f.scalar g.scalar) =
      booleanScalarAdd joinSeq joinLUB (J[e] f.scalar) (J[e] g.scalar)
    exact intrinsicScalarMap_jointBorelApply_pair joinSeq joinSeq joinLUB joinLUB
      j[e] hj[e] f.scalar g.scalar _ _
  · intro r f
    apply BooleanNakanoSpace.ext
    change J[e] (booleanScalarSmul joinSeq joinLUB r f.scalar) = booleanScalarSmul joinSeq joinLUB r (J[e] f.scalar)
    have hr : Measurable (fun z : Fin 1 → ℝ => r * z 0) := by fun_prop
    exact intrinsicScalarMap_jointBorelApply joinSeq joinSeq joinLUB joinLUB
      j[e] hj[e] (fun _ : Fin 1 => f.scalar) (fun z => r * z 0) hr
  · intro f
    simp only [booleanL1_norm_eq, ← booleanL1_modular_eq]
    exact congrArg ENNReal.toReal (l1Modular_map m e he f.scalar)

@[simp] theorem booleanL1Map_scalar (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (f : BooleanL1 m) :
    (booleanL1Map m e he f).scalar = intrinsicScalarOrderIsoOfBooleanIso e f.scalar := rfl

@[simp] theorem booleanL1Map_cut (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (f : BooleanL1 m) (q : ℚ) :
    (booleanL1Map m e he f).scalar.cut q = e (f.scalar.cut q) :=
  intrinsicScalarOrderIsoOfBooleanIso_cut e f.scalar q

theorem booleanL1Map_bounded (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (f : BooleanL1 m) {M : ℝ≥0}
    (hf : BooleanScalarBoundedBy M f.scalar) :
    BooleanScalarBoundedBy M (booleanL1Map m e he f).scalar :=
  booleanScalarBoundedBy_transport e hf

theorem booleanL1Map_indicator (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (hm : m.mass ⊤ ≠ ∞) (a : C) :
    booleanL1Map m e he (booleanL1Indicator m hm a) = booleanL1Indicator m hm (e a) := by
  apply BooleanNakanoSpace.ext
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [booleanL1Map_cut, booleanL1Indicator_scalar, booleanScalarIndicator_cut]
  split_ifs <;> simp

theorem booleanL1Map_eventTest (m : BooleanSigmaMeasureData C joinSeq) (e : C ≃o C)
    (he : ∀ a, m.mass (e a) = m.mass a) (a : C) (f : BooleanL1 m) :
    booleanL1_eventTest m (e a) (booleanL1Map m e he f) = booleanL1_eventTest m a f := by
  simp only [booleanL1_eventTest_apply, booleanL1Map_scalar]
  exact booleanSignedEventIntegral_transport m m e he f.scalar a

end Transport

/-- An action on the original events by measure-preserving Boolean automorphisms. -/
structure BooleanMeasureAction (G B : Type*) [Group G] [CompleteBooleanAlgebra B]
    (m : BooleanSigmaMeasureData B (fun a : ℕ → B => ⨆ n, a n)) where
  event : G → B ≃o B
  event_one : ∀ a, event 1 a = a
  event_mul : ∀ g h a, event (g * h) a = event g (event h a)
  mass_event : ∀ g a, m.mass (event g a) = m.mass a

namespace BooleanMeasureAction

/-- The corresponding linear isometry on the original L¹. -/
def vector {G : Type*} [Group G] {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (g : G) : BooleanL1 m →ₗᵢ[ℝ] BooleanL1 m :=
  booleanL1Map m (act.event g) (act.mass_event g)

theorem vector_mul {G : Type*} [Group G] {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) (g h : G) (f : BooleanL1 m) :
    act.vector (g * h) f = act.vector g (act.vector h f) := by
  apply BooleanNakanoSpace.ext
  apply IntrinsicRationalScalar.ext
  intro q
  simp only [vector, booleanL1Map_cut, act.event_mul]

theorem vector_eventTest_of_fixed {G : Type*} [Group G] {m : BooleanSigmaMeasureData C joinSeq}
    (act : BooleanMeasureAction G C m) {a : C} (ha : a ∈ booleanFixedAlgebra act.event)
    (g : G) (f : BooleanL1 m) : booleanL1_eventTest m a (act.vector g f) = booleanL1_eventTest m a f := by
  have h := booleanL1Map_eventTest m (act.event g) (act.mass_event g) a f
  rw [show act.event g a = a from ha g] at h
  exact h

end BooleanMeasureAction

end
end NakanoLattices
