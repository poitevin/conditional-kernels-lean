import ConditionalKernelsNondividing.AnchorComponentAlgebra

/-! The actual finite weighted anchor events are exactly the ORIGINAL
ambient event classes below the anchor support. No ambient finiteness,
localization, or Boolean-completeness assumption is needed. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

def anchorAmbientSupport (a : p.Space μ) : MeasureAlgebra μ :=
  MeasureAlgebra.ofSet μ {x | 0 < a.1 x}
    (measurableSet_lt measurable_const a.1.measurable)

/-- Embed a weighted event by the actual original-measure positive
support of its native anchor component. -/
def anchorAmbientEventClass (a : p.Space μ)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) : MeasureAlgebra μ :=
  MeasureAlgebra.ofSet μ {x | 0 < (anchorComponentValue a e).1 x}
    (measurableSet_lt measurable_const (anchorComponentValue a e).1.measurable)

theorem anchorComponentValue_weightedSupport (a : p.Space μ) (ha : 0 ≤ a)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    MeasureAlgebra.ofSet (anchorMeasure μ p a.1)
      {x | 0 < (anchorComponentValue a e).1 x}
      (measurableSet_lt measurable_const (anchorComponentValue a e).1.measurable) = e :=
  (anchorComponentOrderIso a ha).symm_apply_apply e

theorem anchorAmbientEventClass_le_iff (a : p.Space μ) (ha : 0 ≤ a)
    (e f : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorAmbientEventClass a e ≤ anchorAmbientEventClass a f ↔ e ≤ f := by
  constructor
  · intro h
    have hμ := (MeasureAlgebra.ofSet_le_iff μ
      (measurableSet_lt measurable_const (anchorComponentValue a e).1.measurable)
      (measurableSet_lt measurable_const (anchorComponentValue a f).1.measurable)).mp h
    have hw := (withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_le hμ
    rw [← anchorComponentValue_weightedSupport a ha e,
      ← anchorComponentValue_weightedSupport a ha f]
    exact (MeasureAlgebra.ofSet_le_iff _ _ _).mpr hw
  · intro h
    apply (MeasureAlgebra.ofSet_le_iff μ _ _).mpr
    have hcomp := (anchorComponentValue_le_iff a ha e f).mpr h
    filter_upwards [AEEqFun.coeFn_le.mpr (show (anchorComponentValue a e).1 ≤
      (anchorComponentValue a f).1 from hcomp)] with x hx
    exact fun hpos => hpos.trans_le hx

theorem anchorAmbientEventClass_le_support (a : p.Space μ) (ha : 0 ≤ a)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorAmbientEventClass a e ≤ anchorAmbientSupport a := by
  apply (MeasureAlgebra.ofSet_le_iff μ _ _).mpr
  filter_upwards [AEEqFun.coeFn_le.mpr (show (anchorComponentValue a e).1 ≤ a.1 from
    (anchorComponentValue_mem a ha e).2.1)] with x hx
  exact fun hpos => hpos.trans_le hx

theorem anchorAmbientEventClass_ofSet (a : p.Space μ) (s : Set Ω)
    (hs : MeasurableSet s) :
    anchorAmbientEventClass a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s hs) =
      MeasureAlgebra.ofSet μ (s ∩ {x | 0 < a.1 x})
        (hs.inter (measurableSet_lt measurable_const a.1.measurable)) := by
  have hc : ∀ᵐ x ∂μ,
      (anchorComponentValue a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s hs)).1 x =
        s.indicator (a.1 : Ω → ℝ) x := by
    rw [anchorComponentValue_ofSet]
    exact aeIndicator_coeFn s hs a.1
  apply (MeasureAlgebra.ofSet_eq_iff μ _ _).mpr
  filter_upwards [hc] with x hx
  apply propext
  change 0 < (anchorComponentValue a (MeasureAlgebra.ofSet _ s hs)).1 x ↔
    x ∈ s ∧ 0 < a.1 x
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

def anchorAmbientEventOrderEmbedding (a : p.Space μ) (ha : 0 ≤ a) :
    MeasureAlgebra (anchorMeasure μ p a.1) ↪o MeasureAlgebra μ :=
  OrderEmbedding.ofMapLEIff (anchorAmbientEventClass a)
    (anchorAmbientEventClass_le_iff a ha)

/-- Every ORIGINAL ambient event below the anchor support is the
positive support of an actual weighted event component. -/
theorem anchorAmbientEventClass_surjective_band (a : p.Space μ) (ha : 0 ≤ a) :
    Function.Surjective (fun e : MeasureAlgebra (anchorMeasure μ p a.1) =>
      (⟨anchorAmbientEventClass a e, anchorAmbientEventClass_le_support a ha e⟩ :
        Set.Iic (anchorAmbientSupport a))) := by
  intro f
  let s := MeasureAlgebra.representative μ f.1
  refine ⟨MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s.1 s.2, ?_⟩
  apply Subtype.ext
  change anchorAmbientEventClass a
    (MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s.1 s.2) = f.1
  rw [anchorAmbientEventClass_ofSet, ← MeasureAlgebra.ofSet_representative μ f.1]
  apply (MeasureAlgebra.ofSet_eq_iff μ _ s.2).mpr
  have hf : s.1 ≤ᵐ[μ] {x | 0 < a.1 x} := by
    apply (MeasureAlgebra.ofSet_le_iff μ s.2
      (measurableSet_lt measurable_const a.1.measurable)).mp
    rw [MeasureAlgebra.ofSet_representative]
    exact f.2
  filter_upwards [hf] with x hx
  exact propext ⟨And.left, fun h => ⟨h, hx h⟩⟩

def anchorAmbientBandOrderIso (a : p.Space μ) (ha : 0 ≤ a) :
    MeasureAlgebra (anchorMeasure μ p a.1) ≃o Set.Iic (anchorAmbientSupport a) where
  toEquiv := Equiv.ofBijective
    (fun e => ⟨anchorAmbientEventClass a e, anchorAmbientEventClass_le_support a ha e⟩)
    ⟨fun _ _ h => (anchorAmbientEventOrderEmbedding a ha).injective (congrArg Subtype.val h),
      anchorAmbientEventClass_surjective_band a ha⟩
  map_rel_iff' := fun {e f} => anchorAmbientEventClass_le_iff a ha e f

end
end ConditionalKernelsNondividing
