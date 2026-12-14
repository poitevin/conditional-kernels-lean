import ConditionalKernelsNondividing.StrictLocalizationEvents

/-! The ACTUAL original event order of a strictly localizable measure
is ONTO the product of its finite-section event orders. Every compatible
section family is glued measurably using the given presentation. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Axioms2.StrictLocalization μ)

def strictLocalizationEventSection (i : D.Index) (e : MeasureAlgebra μ) :
    MeasureAlgebra (μ.restrict (D.piece i)) :=
  MeasureAlgebra.ofSet (μ.restrict (D.piece i)) (MeasureAlgebra.representative μ e).1
    (MeasureAlgebra.representative μ e).2

theorem strictLocalizationEventSection_ofSet (i : D.Index) (s : Set Ω) (hs : MeasurableSet s) :
    strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ s hs) =
      MeasureAlgebra.ofSet (μ.restrict (D.piece i)) s hs := by
  apply (MeasureAlgebra.ofSet_eq_iff _ _ hs).mpr
  apply ae_restrict_of_ae
  exact (MeasureAlgebra.ofSet_eq_iff μ _ hs).mp
    (MeasureAlgebra.ofSet_representative μ (MeasureAlgebra.ofSet μ s hs))

theorem strictLocalizationEventSection_le_iff (e f : MeasureAlgebra μ) :
    (∀ i, strictLocalizationEventSection D i e ≤ strictLocalizationEventSection D i f) ↔ e ≤ f := by
  have hglobal : e ≤ f ↔
      (MeasureAlgebra.representative μ e).1 ≤ᵐ[μ] (MeasureAlgebra.representative μ f).1 := by
    simpa only [MeasureAlgebra.ofSet_representative] using
      (MeasureAlgebra.ofSet_le_iff μ (MeasureAlgebra.representative μ e).2
        (MeasureAlgebra.representative μ f).2)
  rw [hglobal, strictLocalization_ae_le_iff D _ _
    (MeasureAlgebra.representative μ e).2 (MeasureAlgebra.representative μ f).2]
  rfl

theorem strictLocalizationEventSection_injective :
    Function.Injective (fun e : MeasureAlgebra μ => fun i => strictLocalizationEventSection D i e) := by
  intro e f hef
  apply le_antisymm
  · exact (strictLocalizationEventSection_le_iff D e f).mp fun i => (congrFun hef i).le
  · exact (strictLocalizationEventSection_le_iff D f e).mp fun i => (congrFun hef i).ge

theorem strictLocalizationEventSection_surjective :
    Function.Surjective (fun e : MeasureAlgebra μ => fun i => strictLocalizationEventSection D i e) := by
  intro f
  let s (i : D.Index) := MeasureAlgebra.representative (μ.restrict (D.piece i)) (f i)
  let U := strictLocalizationGlue D (fun i => (s i).1)
  have hU : MeasurableSet U := measurableSet_strictLocalizationGlue D _ (fun i => (s i).2)
  refine ⟨MeasureAlgebra.ofSet μ U hU, funext fun i => ?_⟩
  change strictLocalizationEventSection D i (MeasureAlgebra.ofSet μ U hU) = f i
  rw [strictLocalizationEventSection_ofSet]
  exact ((MeasureAlgebra.ofSet_eq_iff (μ.restrict (D.piece i)) hU (s i).2).mpr
    (strictLocalizationGlue_ae_piece D (fun i => (s i).1) i)).trans
      (MeasureAlgebra.ofSet_representative (μ.restrict (D.piece i)) (f i))

/-- The actual original event order, not an independently postulated
complete Boolean algebra or a supplied event representation. -/
def strictLocalizationEventOrderIso :
    MeasureAlgebra μ ≃o (∀ i : D.Index, MeasureAlgebra (μ.restrict (D.piece i))) where
  toEquiv := Equiv.ofBijective (fun e i => strictLocalizationEventSection D i e)
    ⟨strictLocalizationEventSection_injective D, strictLocalizationEventSection_surjective D⟩
  map_rel_iff' := strictLocalizationEventSection_le_iff D _ _

end
end ConditionalKernelsNondividing
