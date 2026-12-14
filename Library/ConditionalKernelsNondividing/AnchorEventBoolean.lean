import ConditionalKernelsNondividing.AnchorEventEmbedding
import Mathlib.Order.Hom.CompleteLattice

/-! The actual anchored event embedding is a Boolean map and preserves
both arbitrary joins and arbitrary meets. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

local instance anchorEventBooleanSourceFinite (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

local instance anchorEventBooleanTargetFinite (b : q.Space ν) :
    IsFiniteMeasure (anchorMeasure ν q b.1) := isFiniteMeasure_anchorMeasure b.property

theorem anchorComponentValue_injective (a : p.Space μ) (ha : 0 ≤ a) :
    Function.Injective (anchorComponentValue a) := by
  intro e f h
  exact le_antisymm ((anchorComponentValue_le_iff a ha e f).mp h.le)
    ((anchorComponentValue_le_iff a ha f e).mp h.ge)

@[simp] theorem anchorComponentValue_inf (a : p.Space μ) (ha : 0 ≤ a)
    (e f : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorComponentValue a (e ⊓ f) = anchorComponentValue a e ⊓ anchorComponentValue a f := by
  rw [← MeasureAlgebra.ofSet_representative _ e, ← MeasureAlgebra.ofSet_representative _ f]
  simp only [← MeasureAlgebra.ofSet_inter, anchorComponentValue_ofSet]
  exact indicatorPart_inter_eq_inf a ha (MeasureAlgebra.representative _ e).2
    (MeasureAlgebra.representative _ f).2

@[simp] theorem anchorComponentValue_top (a : p.Space μ) :
    anchorComponentValue a ⊤ = a := by
  rw [← MeasureAlgebra.ofSet_univ, anchorComponentValue_ofSet]
  apply Subtype.ext
  apply AEEqFun.ext
  simpa only [indicator_univ] using aeIndicator_coeFn univ MeasurableSet.univ a.1

@[simp] theorem anchorComponentValue_bot (a : p.Space μ) :
    anchorComponentValue a ⊥ = 0 := by
  rw [← MeasureAlgebra.ofSet_empty, anchorComponentValue_ofSet, indicatorPart_empty_eq_zero]

variable (J : LatticeLinearIsometry (p.Space μ) (q.Space ν)) (a : p.Space μ) (ha : 0 ≤ a)

include ha

@[simp] theorem anchorEventMap_inf (e f : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorEventMap J a (e ⊓ f) = anchorEventMap J a e ⊓ anchorEventMap J a f := by
  apply anchorComponentValue_injective (J a) (nakanoIsometry_map_nonneg ha)
  rw [anchorComponentValue_anchorEventMap J a ha, anchorComponentValue_inf a ha,
    J.map_inf, anchorComponentValue_inf (J a) (nakanoIsometry_map_nonneg ha),
    anchorComponentValue_anchorEventMap J a ha, anchorComponentValue_anchorEventMap J a ha]

@[simp] theorem anchorEventMap_top : anchorEventMap J a ⊤ = ⊤ := by
  apply anchorComponentValue_injective (J a) (nakanoIsometry_map_nonneg ha)
  rw [anchorComponentValue_anchorEventMap J a ha, anchorComponentValue_top, anchorComponentValue_top]

@[simp] theorem anchorEventMap_bot : anchorEventMap J a ⊥ = ⊥ := by
  apply anchorComponentValue_injective (J a) (nakanoIsometry_map_nonneg ha)
  rw [anchorComponentValue_anchorEventMap J a ha, anchorComponentValue_bot,
    J.map_zero, anchorComponentValue_bot]

@[simp] theorem anchorEventMap_sup (e f : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorEventMap J a (e ⊔ f) = anchorEventMap J a e ⊔ anchorEventMap J a f := by
  simpa only [iSup_bool_eq, Bool.cond_true, Bool.cond_false] using
    anchorEventMap_iSup J a ha (fun b : Bool => cond b e f)

@[simp] theorem anchorEventMap_compl (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorEventMap J a eᶜ = (anchorEventMap J a e)ᶜ := by
  apply eq_compl_iff_isCompl.mpr
  constructor
  · apply disjoint_iff.mpr
    rw [← anchorEventMap_inf J a ha, compl_inf_self, anchorEventMap_bot J a ha]
  · apply codisjoint_iff.mpr
    rw [← anchorEventMap_sup J a ha, compl_sup_eq_top, anchorEventMap_top J a ha]

/-- Arbitrary meets are preserved as actual event classes as well. -/
theorem anchorEventMap_iInf {ι : Type*} (e : ι → MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorEventMap J a (⨅ i, e i) = ⨅ i, anchorEventMap J a (e i) := by
  calc
    _ = anchorEventMap J a (⨆ i, (e i)ᶜ)ᶜ := by simp only [compl_iSup, compl_compl]
    _ = (⨆ i, anchorEventMap J a (e i)ᶜ)ᶜ := by
      rw [anchorEventMap_compl J a ha, anchorEventMap_iSup J a ha]
    _ = ⨅ i, anchorEventMap J a (e i) := by
      simp only [anchorEventMap_compl J a ha, compl_iSup, compl_compl]

/-- The actual anchored Boolean embedding, bundled as a complete lattice
homomorphism. Its injectivity and measure preservation are the established
OrderEmbedding and mass identities for the SAME underlying map. -/
def anchorEventCompleteLatticeHom :
    CompleteLatticeHom (MeasureAlgebra (anchorMeasure μ p a.1))
      (MeasureAlgebra (anchorMeasure ν q (J a).1)) where
  toFun := anchorEventMap J a
  map_sSup' S := by
    rw [sSup_eq_iSup' S, sSup_image']
    exact anchorEventMap_iSup J a ha (fun i : S => i.1)
  map_sInf' S := by
    rw [sInf_eq_iInf' S, sInf_image']
    exact anchorEventMap_iInf J a ha (fun i : S => i.1)

end

end ConditionalKernelsNondividing
