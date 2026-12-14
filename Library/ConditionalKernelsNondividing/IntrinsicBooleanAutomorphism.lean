import NakanoFoundations.BooleanOrderIso
import ConditionalKernelsNondividing.IntrinsicBooleanRealCuts

/-! The paper uses the manuscript's action on rational cuts and extends it to real cuts. -/

namespace ConditionalKernelsNondividing

export NakanoLattices (booleanHomOfOrderIso booleanHomOfOrderIso_continuous
  intrinsicScalarOrderIsoOfBooleanIso intrinsicScalarOrderIsoOfBooleanIso_cut)

open Set

noncomputable section

variable {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]

/-- Compatibility with the general transport of rational scalars. -/
theorem intrinsicScalarOrderIsoOfBooleanIso_eq_existing (e : C ≃o D)
    (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarOrderIsoOfBooleanIso e f =
      IntrinsicRationalScalar.orderIso e (map_bot e) (map_top e) f :=
  rfl

theorem intrinsicScalarOrderIsoOfBooleanIso_leftOrdContinuous (e : C ≃o D) :
    LeftOrdContinuous (intrinsicScalarOrderIsoOfBooleanIso e) :=
  (intrinsicScalarOrderIsoOfBooleanIso e).leftOrdContinuous

theorem intrinsicScalarOrderIsoOfBooleanIso_rightOrdContinuous (e : C ≃o D) :
    RightOrdContinuous (intrinsicScalarOrderIsoOfBooleanIso e) :=
  (intrinsicScalarOrderIsoOfBooleanIso e).rightOrdContinuous

namespace IntrinsicRealScalar

variable {B : Type*} [PartialOrder B] {zero one : B}

/-- Exactly the manuscript's order: inclusion of every rational cut. -/
instance : LE (IntrinsicRealScalar B zero one) := ⟨fun f g => ∀ q : ℚ, f.cut q ≤ g.cut q⟩

instance : PartialOrder (IntrinsicRealScalar B zero one) where
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh q := (hfg q).trans (hgh q)
  le_antisymm _ _ hfg hgf := ext_rat fun q => le_antisymm (hfg q) (hgf q)

end IntrinsicRealScalar

/-- The literal FULL REAL scalar definition also carries the automatic
order-continuous lift of the GIVEN Boolean isomorphism. -/
def intrinsicRealScalarOrderIsoOfBooleanIso (e : C ≃o D) :
    IntrinsicRealScalar C ⊥ ⊤ ≃o IntrinsicRealScalar D ⊥ ⊤ where
  toFun := intrinsicRealScalarMap (booleanHomOfOrderIso e) (booleanHomOfOrderIso_continuous e)
  invFun := intrinsicRealScalarMap (booleanHomOfOrderIso e.symm) (booleanHomOfOrderIso_continuous e.symm)
  left_inv f := IntrinsicRealScalar.ext_rat fun q => e.symm_apply_apply (f.cut q)
  right_inv f := IntrinsicRealScalar.ext_rat fun q => e.apply_symm_apply (f.cut q)
  map_rel_iff' := by
    intro f g
    change (∀ q : ℚ, e (f.cut q) ≤ e (g.cut q)) ↔ ∀ q : ℚ, f.cut q ≤ g.cut q
    simp only [e.le_iff_le]

theorem intrinsicRealScalarOrderIsoOfBooleanIso_toRational (e : C ≃o D)
    (f : IntrinsicRealScalar C ⊥ ⊤) :
    (intrinsicRealScalarOrderIsoOfBooleanIso e f).toRational =
      intrinsicScalarOrderIsoOfBooleanIso e f.toRational :=
  IntrinsicRationalScalar.ext fun _ => rfl

theorem intrinsicRealScalarOrderIsoOfBooleanIso_leftOrdContinuous (e : C ≃o D) :
    LeftOrdContinuous (intrinsicRealScalarOrderIsoOfBooleanIso e) :=
  (intrinsicRealScalarOrderIsoOfBooleanIso e).leftOrdContinuous

theorem intrinsicRealScalarOrderIsoOfBooleanIso_rightOrdContinuous (e : C ≃o D) :
    RightOrdContinuous (intrinsicRealScalarOrderIsoOfBooleanIso e) :=
  (intrinsicRealScalarOrderIsoOfBooleanIso e).rightOrdContinuous

end
end ConditionalKernelsNondividing
