import NakanoLattices.Conditioning.ConditionalExpectationTransport
import NakanoLattices.Conditioning.ConditionalExpectationRules

/-! The original fixed-event algebra and its cut scalars. -/

namespace NakanoLattices

open scoped ENNReal NNReal

noncomputable section

variable {C G : Type*} [CompleteBooleanAlgebra C] (act : G → C ≃o C)

local notation "joinSeq" => fun a : ℕ → C => ⨆ n, a n
local notation "Scalar" => IntrinsicRationalScalar C ⊥ ⊤

/-- The original events fixed by every acting automorphism. -/
def booleanFixedAlgebra : BooleanSubalgebra C where
  carrier := {a | ∀ g, act g a = a}
  infClosed' := by
    intro a ha b hb g
    rw [(act g).map_inf, ha g, hb g]
  supClosed' := by
    intro a ha b hb g
    rw [(act g).map_sup, ha g, hb g]
  compl_mem' := by
    intro a ha g
    rw [show act g aᶜ = (act g a)ᶜ from map_compl' (booleanHomOfOrderIso (act g)) a, ha g]
  bot_mem' := fun g => (act g).map_bot

/-- Countable joins are computed in the original event algebra. -/
theorem booleanFixedAlgebra_countableSupClosed :
    IsCountableSupClosed joinSeq (booleanFixedAlgebra act) := by
  intro a ha g
  rw [(act g).leftOrdContinuous.map_iSup]
  exact iSup_congr (fun n => ha n g)

/-- Fixedness of an original scalar is exactly fixedness of each rational cut. -/
theorem booleanFixedAlgebra_scalar_iff (f : Scalar) :
    (∀ r, f.cut r ∈ booleanFixedAlgebra act) ↔
      ∀ g, intrinsicScalarOrderIsoOfBooleanIso (act g) f = f := by
  constructor
  · intro h g
    apply IntrinsicRationalScalar.ext
    intro r
    exact (intrinsicScalarOrderIsoOfBooleanIso_cut (act g) f r).trans (h r g)
  · intro h r g
    rw [← intrinsicScalarOrderIsoOfBooleanIso_cut, h g]

/-- Conditioning on fixed events gives a fixed scalar. -/
theorem booleanConditionalExpectation_fixedAlgebra
    (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (f : Scalar)
    (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) (g : G) :
    intrinsicScalarOrderIsoOfBooleanIso (act g)
      (booleanConditionalExpectation m hm (booleanFixedAlgebra act)
        (booleanFixedAlgebra_countableSupClosed act) f M hf) =
    booleanConditionalExpectation m hm (booleanFixedAlgebra act)
      (booleanFixedAlgebra_countableSupClosed act) f M hf :=
  (booleanFixedAlgebra_scalar_iff act _).mp
    (booleanConditionalExpectation_spec m hm (booleanFixedAlgebra act)
      (booleanFixedAlgebra_countableSupClosed act) f M hf).2.1 g

/-- The fixed scalars are exactly those fixed by conditioning on the fixed
events. -/
theorem booleanConditionalExpectation_fixedAlgebra_eq_iff
    (m : BooleanSigmaMeasureData C joinSeq) (hm : m.mass ⊤ ≠ ∞) (f : Scalar)
    (M : ℝ≥0) (hf : BooleanScalarBoundedBy M f) :
    booleanConditionalExpectation m hm (booleanFixedAlgebra act)
        (booleanFixedAlgebra_countableSupClosed act) f M hf = f ↔
      (∀ g, intrinsicScalarOrderIsoOfBooleanIso (act g) f = f) :=
  ⟨fun h g => h ▸ booleanConditionalExpectation_fixedAlgebra act m hm f M hf g,
    fun h => booleanConditionalExpectation_fix m hm (booleanFixedAlgebra act)
      (booleanFixedAlgebra_countableSupClosed act) f M hf
      ((booleanFixedAlgebra_scalar_iff act f).mpr h)⟩

end
end NakanoLattices
