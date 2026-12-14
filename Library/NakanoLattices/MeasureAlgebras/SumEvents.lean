import Axioms2.SigmaMeasure
import ConditionalKernelsNondividing.FiniteMeasureAlgebra

/-! The event algebra of a disjoint sum is the product of the given event algebras. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing MeasureTheory Set

noncomputable section

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i))

private def eventSection (a : MeasureAlgebra (SigmaMeasure.measure μ)) (i : ι) :
    MeasureAlgebra (μ i) :=
  MeasureAlgebra.ofSet (μ i)
    (Sigma.mk i ⁻¹' (MeasureAlgebra.representative _ a).1)
    (SigmaMeasure.measurableSet_iff.mp (MeasureAlgebra.representative _ a).2 i)

private theorem ae_sectionLE {s t : Set (Sigma Ω)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (s ≤ᵐ[SigmaMeasure.measure μ] t) ↔
      ∀ i, (Sigma.mk i ⁻¹' s : Set (Ω i)) ≤ᵐ[μ i] Sigma.mk i ⁻¹' t := by
  have h : MeasurableSet {x | x ∈ s → x ∈ t} := by
    have he : {x | x ∈ s → x ∈ t} = sᶜ ∪ t := by
      ext x
      simp [imp_iff_not_or]
    rw [he]
    exact hs.compl.union ht
  exact SigmaMeasure.ae_iff μ h

private theorem eventSection_le_iff {a b : MeasureAlgebra (SigmaMeasure.measure μ)} :
    (∀ i, eventSection μ a i ≤ eventSection μ b i) ↔ a ≤ b := by
  let s := MeasureAlgebra.representative (SigmaMeasure.measure μ) a
  let t := MeasureAlgebra.representative (SigmaMeasure.measure μ) b
  calc
    (∀ i, eventSection μ a i ≤ eventSection μ b i) ↔ s.1 ≤ᵐ[SigmaMeasure.measure μ] t.1 := by
      simp only [eventSection, MeasureAlgebra.ofSet_le_iff]
      exact (ae_sectionLE μ s.2 t.2).symm
    _ ↔ a ≤ b := by
      rw [← MeasureAlgebra.ofSet_le_iff _ s.2 t.2, MeasureAlgebra.ofSet_representative,
        MeasureAlgebra.ofSet_representative]

private theorem eventSection_ofSet {s : Set (Sigma Ω)} (hs : MeasurableSet s) (i : ι) :
    eventSection μ (MeasureAlgebra.ofSet (SigmaMeasure.measure μ) s hs) i =
      MeasureAlgebra.ofSet (μ i) (Sigma.mk i ⁻¹' s) (SigmaMeasure.measurableSet_iff.mp hs i) := by
  let a := MeasureAlgebra.ofSet (SigmaMeasure.measure μ) s hs
  let t := MeasureAlgebra.representative (SigmaMeasure.measure μ) a
  have he := (MeasureAlgebra.ofSet_eq_iff _ t.2 hs).mp (MeasureAlgebra.ofSet_representative _ a)
  change MeasureAlgebra.ofSet (μ i) _ _ = _
  apply (MeasureAlgebra.ofSet_eq_iff _ _ _).mpr
  exact Filter.EventuallyLE.antisymm ((ae_sectionLE μ t.2 hs).mp he.le i)
    ((ae_sectionLE μ hs t.2).mp he.symm.le i)

/-- The order isomorphism takes the class of each event to its section classes. -/
def sumEventOrderIso : MeasureAlgebra (SigmaMeasure.measure μ) ≃o (∀ i, MeasureAlgebra (μ i)) where
  toEquiv := Equiv.ofBijective (eventSection μ) ⟨by
    intro a b hab
    exact le_antisymm ((eventSection_le_iff μ).mp (fun i => le_of_eq (congrFun hab i)))
      ((eventSection_le_iff μ).mp (fun i => le_of_eq (congrFun hab.symm i))), by
    intro b
    let s : Set (Sigma Ω) := {x | x.2 ∈ (MeasureAlgebra.representative (μ x.1) (b x.1)).1}
    have hs : MeasurableSet s := SigmaMeasure.measurableSet_iff.mpr fun i =>
      (MeasureAlgebra.representative (μ i) (b i)).2
    refine ⟨MeasureAlgebra.ofSet _ s hs, funext fun i => ?_⟩
    rw [eventSection_ofSet μ hs i]
    exact MeasureAlgebra.ofSet_representative (μ i) (b i)⟩
  map_rel_iff' := eventSection_le_iff μ

theorem sumEventOrderIso_ofSet {s : Set (Sigma Ω)} (hs : MeasurableSet s) (i : ι) :
    sumEventOrderIso μ (MeasureAlgebra.ofSet (SigmaMeasure.measure μ) s hs) i =
      MeasureAlgebra.ofSet (μ i) (Sigma.mk i ⁻¹' s) (SigmaMeasure.measurableSet_iff.mp hs i) :=
  eventSection_ofSet μ hs i

theorem sumEventOrderIso_mass (a : MeasureAlgebra (SigmaMeasure.measure μ)) :
    MeasureAlgebra.mass _ a = ∑' i, MeasureAlgebra.mass (μ i) (sumEventOrderIso μ a i) := by
  let s := MeasureAlgebra.representative (SigmaMeasure.measure μ) a
  change SigmaMeasure.measure μ s.1 = ∑' i, MeasureAlgebra.mass (μ i) (eventSection μ a i)
  simp only [eventSection, MeasureAlgebra.mass_ofSet]
  exact SigmaMeasure.measure_apply μ s.2

end

end NakanoLattices
