import NakanoFoundations.ScalarZeroExtension
import ConditionalKernelsNondividing.IntrinsicRationalScalars
import ConditionalKernelsNondividing.BooleanSubalgebraStructures

/-! The order embedding associated with the manuscript's extension by zero. -/

namespace ConditionalKernelsNondividing

export NakanoLattices (intrinsicScalarZeroExtendCut intrinsicScalarZeroExtend
  intrinsicScalarZeroExtend_cut intrinsicScalarZeroExtend_cut_inf
  intrinsicScalarZeroExtend_cut_inf_compl intrinsicScalarRestrict intrinsicScalarRestrict_cut
  intrinsicScalarRestrict_zeroExtend intrinsicScalarZeroExtend_restrict_cut
  intrinsicScalarZeroExtend_restrict_eq_iff)

open Set

noncomputable section

variable {C : Type*} [BooleanAlgebra C] (a : C)

theorem intrinsicScalarZeroExtend_negative_cut
    (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) (r : ℚ) (hr : r < 0) :
    (intrinsicScalarZeroExtend a f).cut r = (f.cut r).1 ⊔ aᶜ := by
  simp only [intrinsicScalarZeroExtend_cut, if_pos hr]

theorem intrinsicScalarZeroExtend_nonnegative_cut
    (f : IntrinsicRationalScalar (Iic a) ⊥ ⊤) (r : ℚ) (hr : 0 ≤ r) :
    (intrinsicScalarZeroExtend a f).cut r = (f.cut r).1 := by
  simp only [intrinsicScalarZeroExtend_cut, if_neg (not_lt_of_ge hr), sup_bot_eq]

/-- Zero extension is an order embedding on the SAME original cut carriers. -/
def intrinsicScalarZeroExtendOrderEmbedding :
    IntrinsicRationalScalar (Iic a) ⊥ ⊤ ↪o IntrinsicRationalScalar C ⊥ ⊤ where
  toFun := intrinsicScalarZeroExtend a
  inj' := by
    intro f g h
    apply IntrinsicRationalScalar.ext
    intro r
    apply Subtype.ext
    have he := congrArg (fun k : IntrinsicRationalScalar C ⊥ ⊤ => k.cut r ⊓ a) h
    simpa only [intrinsicScalarZeroExtend_cut_inf] using he
  map_rel_iff' := by
    intro f g
    constructor
    · intro h r
      change intrinsicScalarZeroExtend a f ≤ intrinsicScalarZeroExtend a g at h
      have he := inf_le_inf_right a (h r)
      change (f.cut r).1 ≤ (g.cut r).1
      simpa only [intrinsicScalarZeroExtend_cut_inf] using he
    · intro h r
      change (f.cut r).1 ⊔ _ ≤ (g.cut r).1 ⊔ _
      exact sup_le_sup (show (f.cut r).1 ≤ (g.cut r).1 from h r) le_rfl

end
end ConditionalKernelsNondividing
