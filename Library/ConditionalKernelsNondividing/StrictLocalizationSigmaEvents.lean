import ConditionalKernelsNondividing.StrictLocalizationBooleanAlgebra
import ConditionalKernelsNondividing.BooleanScalarEquiv
import ConditionalKernelsNondividing.IntrinsicBooleanAutomorphism

/-! Exact countable event unions in the original strictly localizable
measure algebra, and the sigma map of an actual original event OrderIso.
No finite ambient measure or supplied sigma-transport certificate. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

theorem strictLocalizationBoolean_ofSet_iUnion
    (D : Axioms2.StrictLocalization μ) {ι : Type*} [Countable ι]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    letI := strictLocalizationCompleteBooleanAlgebra D
    MeasureAlgebra.ofSet μ (⋃ i, s i) (MeasurableSet.iUnion hs) =
      ⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i) := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  apply le_antisymm
  · rw [← MeasureAlgebra.ofSet_representative μ (⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i)),
      MeasureAlgebra.ofSet_le_iff]
    have hi : ∀ i, s i ≤ᵐ[μ]
        (MeasureAlgebra.representative μ (⨆ i, MeasureAlgebra.ofSet μ (s i) (hs i))).1 := by
      intro i
      apply (MeasureAlgebra.ofSet_le_iff μ (hs i) (MeasureAlgebra.representative μ _).2).mp
      rw [MeasureAlgebra.ofSet_representative]
      exact le_iSup (fun j => MeasureAlgebra.ofSet μ (s j) (hs j)) i
    filter_upwards [ae_all_iff.mpr hi] with x hx
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hx i hi
  · apply iSup_le
    intro i
    exact (MeasureAlgebra.ofSet_le_iff μ (hs i) (MeasurableSet.iUnion hs)).mpr
      (Eventually.of_forall fun _ h => mem_iUnion.mpr ⟨i, h⟩)

def strictLocalizationSigmaEventMorphism
    (D : Axioms2.StrictLocalization μ) (E : Axioms2.StrictLocalization ν)
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) : SigmaEventMorphism μ ν := by
  letI := strictLocalizationCompleteBooleanAlgebra D
  letI := strictLocalizationCompleteBooleanAlgebra E
  exact
    { toFun := e
      map_empty := by
        rw [strictLocalizationBoolean_ofSet_empty D, e.map_bot,
          strictLocalizationBoolean_ofSet_empty E]
      map_compl := fun s hs t ht h =>
        (congrArg e (strictLocalizationBoolean_ofSet_compl D s hs)).trans
          ((map_compl' e _).trans
            ((congrArg Compl.compl h).trans
              (strictLocalizationBoolean_ofSet_compl E t ht).symm))
      map_iUnion := fun s hs t ht h =>
        (congrArg e (strictLocalizationBoolean_ofSet_iUnion D s hs)).trans
          ((e.map_iSup (fun i => MeasureAlgebra.ofSet μ (s i) (hs i))).trans
            ((congrArg (fun f : ℕ → MeasureAlgebra ν => ⨆ i, f i) (funext h)).trans
              (strictLocalizationBoolean_ofSet_iUnion E t ht).symm)) }

@[simp] theorem strictLocalizationSigmaEventMorphism_apply
    (D : Axioms2.StrictLocalization μ) (E : Axioms2.StrictLocalization ν)
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) (a : MeasureAlgebra μ) :
    strictLocalizationSigmaEventMorphism D E e a = e a := rfl

/-- Both directions are constructed from the actual event map; the
scalar inverse is not additional input. -/
def strictLocalizationScalarOrderIsoOfEventIso
    (D : Axioms2.StrictLocalization μ) (E : Axioms2.StrictLocalization ν)
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) : (Ω →ₘ[μ] ℝ) ≃o (Y →ₘ[ν] ℝ) :=
  (strictLocalizationSigmaEventMorphism D E e).scalarOrderIso
    (strictLocalizationSigmaEventMorphism E D e.symm)
    e.symm_apply_apply e.apply_symm_apply

end
end ConditionalKernelsNondividing
