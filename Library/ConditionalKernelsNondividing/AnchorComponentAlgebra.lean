import ConditionalKernelsNondividing.FiniteMeasureAlgebra
import ConditionalKernelsNondividing.AnchorComponentTransport

/-! The finite anchor-weighted event algebra is order-isomorphic to the
actual intrinsic positive components of the anchor. No finiteness of the
ambient measure is assumed. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Actual intrinsic components, with the order inherited from the lattice. -/
abbrev AnchorComponents (a : p.Space μ) :=
  {c : p.Space μ // 0 ≤ c ∧ c ≤ a ∧ c ⊓ (a - c) = 0}

/-- Indicator components reflect the weighted event order. This avoids
any extra completeness assumption on the ambient measure. -/
theorem indicatorPart_le_iff_ae_anchorMeasure (a : p.Space μ) (ha : 0 ≤ a)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Exponent.Space.indicatorPart p a s hs ≤ Exponent.Space.indicatorPart p a t ht ↔
      s ≤ᵐ[anchorMeasure μ p a.1] t := by
  rw [← inf_eq_left, ← indicatorPart_inter_eq_inf a ha hs ht,
    indicatorPart_eq_iff_ae_anchorMeasure a (hs.inter ht) hs]
  constructor
  · intro h
    filter_upwards [h] with ω hω hsω
    exact ((Iff.of_eq hω).mpr hsω).2
  · intro h
    filter_upwards [h] with ω hω
    exact propext ⟨And.left, fun hsω => ⟨hsω, hω hsω⟩⟩

/-- Interpret an actual class in the finite anchor-weighted measure algebra
as a native lattice vector. -/
def anchorComponentValue (a : p.Space μ)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) : p.Space μ :=
  Exponent.Space.indicatorPart p a
    (MeasureAlgebra.representative (anchorMeasure μ p a.1) e).1
    (MeasureAlgebra.representative (anchorMeasure μ p a.1) e).2

@[simp] theorem anchorComponentValue_ofSet (a : p.Space μ) (s : Set Ω)
    (hs : MeasurableSet s) :
    anchorComponentValue a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s hs) =
      Exponent.Space.indicatorPart p a s hs := by
  apply (indicatorPart_eq_iff_ae_anchorMeasure a _ hs).mpr
  exact (MeasureAlgebra.ofSet_eq_iff (anchorMeasure μ p a.1) _ hs).mp
    (MeasureAlgebra.ofSet_representative (anchorMeasure μ p a.1) _)

theorem anchorComponentValue_mem (a : p.Space μ) (ha : 0 ≤ a)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    0 ≤ anchorComponentValue a e ∧ anchorComponentValue a e ≤ a ∧
      anchorComponentValue a e ⊓ (a - anchorComponentValue a e) = 0 := by
  let s := MeasureAlgebra.representative (anchorMeasure μ p a.1) e
  refine ⟨Exponent.Space.indicatorPart_nonneg p ha s.1 s.2,
    Exponent.Space.indicatorPart_le p ha s.1 s.2, ?_⟩
  have hcomp : a - Exponent.Space.indicatorPart p a s.1 s.2 =
      Exponent.Space.indicatorPart p a s.1ᶜ s.2.compl :=
    sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using
      (Exponent.Space.indicatorPart_add_compl p a s.1 s.2).symm)
  change Exponent.Space.indicatorPart p a s.1 s.2 ⊓
    (a - Exponent.Space.indicatorPart p a s.1 s.2) = 0
  rw [hcomp]
  simpa only [abs_of_nonneg ha] using
    Exponent.Space.indicatorPart_abs_inf_compl_eq_zero p a s.1 s.2

theorem anchorComponentValue_le_iff (a : p.Space μ) (ha : 0 ≤ a)
    (e f : MeasureAlgebra (anchorMeasure μ p a.1)) :
    anchorComponentValue a e ≤ anchorComponentValue a f ↔ e ≤ f := by
  rw [anchorComponentValue, anchorComponentValue,
    indicatorPart_le_iff_ae_anchorMeasure a ha]
  exact (MeasureAlgebra.ofSet_le_iff (anchorMeasure μ p a.1)
    (MeasureAlgebra.representative _ e).2 (MeasureAlgebra.representative _ f).2).symm.trans
      (by rw [MeasureAlgebra.ofSet_representative, MeasureAlgebra.ofSet_representative])

/-- The complete finite weighted event algebra is the intrinsic component
algebra. The inverse sends a component to its positive-support event. -/
def anchorComponentOrderIso (a : p.Space μ) (ha : 0 ≤ a) :
    MeasureAlgebra (anchorMeasure μ p a.1) ≃o AnchorComponents a where
  toFun e := ⟨anchorComponentValue a e, anchorComponentValue_mem a ha e⟩
  invFun c := MeasureAlgebra.ofSet (anchorMeasure μ p a.1) {ω | 0 < c.1.1 ω}
    (measurableSet_lt measurable_const c.1.1.measurable)
  left_inv e := by
    let s := MeasureAlgebra.representative (anchorMeasure μ p a.1) e
    have hc := anchorComponentValue_mem a ha e
    calc
      _ = MeasureAlgebra.ofSet (anchorMeasure μ p a.1) s.1 s.2 := by
        apply (MeasureAlgebra.ofSet_eq_iff (anchorMeasure μ p a.1) _ s.2).mpr
        apply (indicatorPart_eq_iff_ae_anchorMeasure a _ s.2).mp
        exact indicatorPart_posSupport_eq_of_component hc.1 hc.2.1 hc.2.2
      _ = e := MeasureAlgebra.ofSet_representative _ e
  right_inv c := by
    apply Subtype.ext
    change anchorComponentValue a (MeasureAlgebra.ofSet (anchorMeasure μ p a.1)
      {ω | 0 < c.1.1 ω} _) = c.1
    rw [anchorComponentValue_ofSet]
    exact indicatorPart_posSupport_eq_of_component c.2.1 c.2.2.1 c.2.2.2
  map_rel_iff' := by
    intro e f
    exact anchorComponentValue_le_iff a ha e f

/-- The abstract finite mass is EXACTLY the modular of the represented
native component, with no normalization or change of ambient measure. -/
theorem mass_anchorComponent_eq_modular (a : p.Space μ)
    (e : MeasureAlgebra (anchorMeasure μ p a.1)) :
    MeasureAlgebra.mass (anchorMeasure μ p a.1) e =
      p.modular μ (anchorComponentValue a e).1 := by
  rw [anchorComponentValue, Exponent.Space.coe_indicatorPart, p.modular_indicatorPart]
  rfl

/-- Intrinsic components are complete for their ACTUAL native order.
The complete event algebra supplies every supremum, including the empty one. -/
theorem exists_isLUB_anchorComponents (a : p.Space μ) (ha : 0 ≤ a)
    (S : Set (AnchorComponents a)) : ∃ c, IsLUB S c := by
  letI : IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property
  let e := anchorComponentOrderIso a ha
  refine ⟨e (sSup (e.symm '' S)), ?_, ?_⟩
  · intro c hc
    have h : e.symm c ≤ sSup (e.symm '' S) := le_sSup ⟨c, hc, rfl⟩
    simpa only [e.apply_symm_apply] using e.monotone h
  · intro c hc
    apply (e.symm.le_iff_le).mp
    rw [e.symm_apply_apply]
    apply sSup_le
    rintro _ ⟨d, hd, rfl⟩
    exact e.symm.monotone (hc hd)

end

end ConditionalKernelsNondividing
