import NakanoLattices.MetricImaginaries.BinaryProductCells

/-! The two symmetries of Proposition 11.9. The selector false flips
the first bit. The selector true interchanges the two bits. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable (K : CompactNakanoRange)

def permute (b : Bool) (x : Sample K) : Sample K :=
  if b then ((x.1.1, x.2.1), (x.1.2, x.2.2))
  else ((x.1.1, !x.1.2), x.2)

theorem involutive (b : Bool) : Function.Involutive (permute K b) := by
  intro x
  cases b <;> simp [permute]

theorem preserves_exponent (b : Bool) : p K ∘ permute K b = p K := by
  cases b <;> rfl

theorem flip_preserving : MeasurePreserving (permute K false) (μ K) (μ K) := by
  have hbit : MeasurePreserving Bool.not bit bit := by
    refine ⟨measurable_of_countable _, ?_⟩
    rw [bit, fairBitMeasure_map]
    simp [fairBitMeasure, add_comm]
  exact ((MeasurePreserving.id (ρ K)).prod hbit).prod (MeasurePreserving.id (bit.prod volume))

/-- Regroup the factors so the swap is the usual symmetry of bit × bit. -/
theorem swap_preserving : MeasurePreserving (permute K true) (μ K) (μ K) := by
  let m := (volume : Measure unitInterval)
  have h₁ := measurePreserving_prodAssoc (ρ K) bit (bit.prod m)
  have h₂ := measurePreserving_prodAssoc bit bit m
  have hswap : MeasurePreserving Prod.swap (bit.prod bit) (bit.prod bit) :=
    Measure.measurePreserving_swap
  have h₃ := h₂.comp ((hswap.prod (MeasurePreserving.id m)).comp (h₂.symm _))
  exact (h₁.symm _).comp (((MeasurePreserving.id (ρ K)).prod h₃).comp h₁)

theorem preserving (b : Bool) : MeasurePreserving (permute K b) (μ K) (μ K) := by
  cases b
  · exact flip_preserving K
  · exact swap_preserving K

def symmetry (b : Bool) : Sample K ≃ᵐ Sample K where
  toEquiv := (involutive K b).toPerm
  measurable_toFun := (preserving K b).measurable
  measurable_invFun := (preserving K b).measurable

theorem flip_preimage (i : Bool) :
    permute K false ⁻¹' bitSet K false i = bitSet K false (!i) := by
  ext x
  change ((!x.1.2) = i) ↔ x.1.2 = !i
  cases x.1.2 <;> cases i <;> decide

theorem swap_preimage (i : Bool) :
    permute K true ⁻¹' bitSet K false i = bitSet K true i := rfl

end
end NakanoLattices.MetricImaginaries.BinaryProduct
