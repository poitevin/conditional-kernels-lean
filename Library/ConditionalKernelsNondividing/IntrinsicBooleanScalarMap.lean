import NakanoFoundations.CutOperations
import ConditionalKernelsNondividing.IntrinsicRationalScalars
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.Set
import Mathlib.Order.OrdContinuous

/-! Scalar maps for arbitrary top-preserving order-continuous Boolean
HOMOMORPHISMS. The map is constructed on intrinsic cuts; no measure-space
representation, injectivity, inverse or scalar map is supplied. -/

namespace ConditionalKernelsNondividing

open Set

noncomputable section

variable {C D E : Type*} [BooleanAlgebra C] [BooleanAlgebra D] [BooleanAlgebra E]

export NakanoLattices (booleanHom_rightOrdContinuous intrinsicScalarMap intrinsicScalarMap_cut
  intrinsicScalarMap_unique intrinsicScalarMap_monotone)

/-- Composition is literal on intrinsic cuts, without choices of
measurable representatives or realization spaces. -/
theorem intrinsicScalarMap_comp (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (k : BoundedLatticeHom D E) (hk : LeftOrdContinuous k)
    (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarMap (k.comp j) (hk.comp hj) f =
      intrinsicScalarMap k hk (intrinsicScalarMap j hj f) :=
  IntrinsicRationalScalar.ext fun _ => rfl

theorem intrinsicScalarMap_id (f : IntrinsicRationalScalar C ⊥ ⊤) :
    intrinsicScalarMap (BoundedLatticeHom.id C) (LeftOrdContinuous.id C) f = f :=
  IntrinsicRationalScalar.ext fun _ => rfl

/-- A left inverse at the EVENT level gives a left inverse at the
scalar level; bijectivity is not required for the construction itself. -/
theorem intrinsicScalarMap_leftInverse
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (k : BoundedLatticeHom D C) (hk : LeftOrdContinuous k)
    (hleft : Function.LeftInverse k j) :
    Function.LeftInverse (intrinsicScalarMap k hk) (intrinsicScalarMap j hj) := by
  intro f
  exact IntrinsicRationalScalar.ext fun r => hleft (f.cut r)

/-- Inverse EVENT morphisms construct inverse scalar maps and an
actual scalar order isomorphism. No scalar inverse is assumed. -/
def intrinsicScalarMapOrderIso
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (k : BoundedLatticeHom D C) (hk : LeftOrdContinuous k)
    (hleft : Function.LeftInverse k j) (hright : Function.RightInverse k j) :
    IntrinsicRationalScalar C ⊥ ⊤ ≃o IntrinsicRationalScalar D ⊥ ⊤ where
  toFun := intrinsicScalarMap j hj
  invFun := intrinsicScalarMap k hk
  left_inv := intrinsicScalarMap_leftInverse j hj k hk hleft
  right_inv := intrinsicScalarMap_leftInverse k hk j hj hright
  map_rel_iff' := by
    intro f g
    change (intrinsicScalarMap j hj f ≤ intrinsicScalarMap j hj g) ↔ f ≤ g
    constructor
    · intro h
      have hb := intrinsicScalarMap_monotone k hk h
      rw [intrinsicScalarMap_leftInverse j hj k hk hleft f,
        intrinsicScalarMap_leftInverse j hj k hk hleft g] at hb
      exact hb
    · intro h
      exact intrinsicScalarMap_monotone j hj h

/-- Order continuity of the constructed scalar automorphism: EVERY
existing supremum is preserved, with no scalar-lattice completeness or
family-cardinality assumption. -/
theorem intrinsicScalarMap_preserves_isLUB
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (k : BoundedLatticeHom D C) (hk : LeftOrdContinuous k)
    (hleft : Function.LeftInverse k j) (hright : Function.RightInverse k j)
    {s : Set (IntrinsicRationalScalar C ⊥ ⊤)} {f : IntrinsicRationalScalar C ⊥ ⊤}
    (hs : IsLUB s f) :
    IsLUB (intrinsicScalarMap j hj '' s) (intrinsicScalarMap j hj f) :=
  (intrinsicScalarMapOrderIso j hj k hk hleft hright).isLUB_image'.mpr hs

theorem intrinsicScalarMap_preserves_isGLB
    (j : BoundedLatticeHom C D) (hj : LeftOrdContinuous j)
    (k : BoundedLatticeHom D C) (hk : LeftOrdContinuous k)
    (hleft : Function.LeftInverse k j) (hright : Function.RightInverse k j)
    {s : Set (IntrinsicRationalScalar C ⊥ ⊤)} {f : IntrinsicRationalScalar C ⊥ ⊤}
    (hs : IsGLB s f) :
    IsGLB (intrinsicScalarMap j hj '' s) (intrinsicScalarMap j hj f) :=
  (intrinsicScalarMapOrderIso j hj k hk hleft hright).isGLB_image'.mpr hs

end
end ConditionalKernelsNondividing
