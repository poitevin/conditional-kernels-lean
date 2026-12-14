import NakanoFoundations.CutData
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.OrdContinuous

/-! Transport a scalar by applying a Boolean order isomorphism to each rational cut. -/

namespace NakanoLattices

noncomputable section

variable {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]

def booleanHomOfOrderIso (e : C ≃o D) : BoundedLatticeHom C D where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e

theorem booleanHomOfOrderIso_continuous (e : C ≃o D) :
    LeftOrdContinuous (booleanHomOfOrderIso e) := e.leftOrdContinuous

/-- The given isomorphism acts on cuts, with endpoints preserved automatically. -/
def intrinsicScalarOrderIsoOfBooleanIso (e : C ≃o D) :
    IntrinsicRationalScalar C ⊥ ⊤ ≃o IntrinsicRationalScalar D ⊥ ⊤ :=
  IntrinsicRationalScalar.orderIso e (map_bot e) (map_top e)

@[simp] theorem intrinsicScalarOrderIsoOfBooleanIso_cut (e : C ≃o D)
    (f : IntrinsicRationalScalar C ⊥ ⊤) (q : ℚ) :
    (intrinsicScalarOrderIsoOfBooleanIso e f).cut q = e (f.cut q) := rfl

end
end NakanoLattices
