import NakanoFoundations.ScalarZeroExtension
import NakanoLattices.MeasureAlgebras.BooleanNakanoProjections
import NakanoLattices.MeasureAlgebras.BooleanScalarRestriction

/-! Restriction to an event followed by extension by zero is multiplication
by its indicator, as can be checked on every rational cut. -/

namespace NakanoLattices

open Set

variable {C : Type*} [BooleanAlgebra C] (e : C)

theorem booleanScalarRestrict_eq_intrinsicScalarRestrict (f : IntrinsicRationalScalar C ⊥ ⊤) :
    booleanScalarRestrict e f = intrinsicScalarRestrict e f :=
  IntrinsicRationalScalar.ext fun _ => Subtype.ext (inf_comm _ _)

theorem booleanScalarRestrict_zeroExtend (f : IntrinsicRationalScalar (Iic e) ⊥ ⊤) :
    booleanScalarRestrict e (intrinsicScalarZeroExtend e f) = f := by
  rw [booleanScalarRestrict_eq_intrinsicScalarRestrict, intrinsicScalarRestrict_zeroExtend]

theorem zeroExtend_booleanScalarRestrict {cSup : (ℕ → C) → C}
    {hcSup : ∀ u, IsLUB (range u) (cSup u)} (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarZeroExtend e (booleanScalarRestrict e f) =
      booleanScalarOnEvent (cSup := cSup) (hcSup := hcSup) e f := by
  apply IntrinsicRationalScalar.ext
  intro q
  rw [intrinsicScalarZeroExtend_cut, booleanScalarRestrict_cut, booleanScalarOnEvent_cut]

end NakanoLattices
