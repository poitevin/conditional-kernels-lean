import NakanoFoundations.CutData
import ConditionalKernelsNondividing.BooleanScalarTransport

/-! Reconstruct a genuine measurable finite-valued scalar from a countable
family of measurable rational cuts satisfying the cut axioms almost everywhere. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set

noncomputable section

export NakanoLattices (RationalUpperCutSystem)

namespace RationalUpperCutSystem
export NakanoLattices.RationalUpperCutSystem (mk nonempty proper downward rounded exists_real)
end RationalUpperCutSystem

/-- Measurable rational cuts satisfying the elementary cut axioms on
one conull set have an ACTUAL measurable real-valued scalar realization.
The measure need not be finite or complete. -/
theorem exists_scalar_of_ae_rationalCutSystem
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (cuts : ℚ → Set Y) (hcuts : ∀ r, MeasurableSet (cuts r))
    (hgood : ∀ᵐ y ∂ν, RationalUpperCutSystem (fun r => y ∈ cuts r)) :
    ∃ G : Y →ₘ[ν] ℝ, ∀ r : ℚ,
      MeasureAlgebra.ofSet ν ((G : Y → ℝ) ⁻¹' Ioi (r : ℝ))
        (G.measurable measurableSet_Ioi) =
      MeasureAlgebra.ofSet ν (cuts r) (hcuts r) := by
  classical
  have hbad : ν {y | ¬ RationalUpperCutSystem (fun r => y ∈ cuts r)} = 0 :=
    ae_iff.mp hgood
  obtain ⟨N, hN, hmN, hνN⟩ := exists_measurable_superset_of_null hbad
  let E : Set Y := Nᶜ
  have hmE : MeasurableSet E := hmN.compl
  have hEgood : ∀ y ∈ E, RationalUpperCutSystem (fun r => y ∈ cuts r) := by
    intro y hy
    by_contra h
    exact hy (hN h)
  have hEae : ∀ᵐ y ∂ν, y ∈ E := by
    rw [ae_iff]
    simpa only [E, mem_compl_iff, not_not, setOf_mem_eq] using hνN
  let g : Y → ℝ := fun y => if hy : y ∈ E then
    (hEgood y hy).exists_real.choose else 0
  have hcut : ∀ (r : ℚ) (y : Y), y ∈ E → ((r : ℝ) < g y ↔ y ∈ cuts r) := by
    intro r y hy
    simp only [g, dif_pos hy]
    exact ((hEgood y hy).exists_real.choose_spec r).symm
  have hpreimage : ∀ r : ℚ, MeasurableSet (g ⁻¹' Ioi (r : ℝ)) := by
    intro r
    have heq : g ⁻¹' Ioi (r : ℝ) =
        (E ∩ cuts r) ∪ (if (r : ℝ) < 0 then Eᶜ else ∅) := by
      ext y
      by_cases hy : y ∈ E
      · split_ifs <;> simp [hy, hcut r y hy]
      · split_ifs <;> simp_all [g]
    rw [heq]
    apply (hmE.inter (hcuts r)).union
    split_ifs
    · exact hmE.compl
    · exact MeasurableSet.empty
  have hmeas : Measurable g := by
    change @Measurable Y ℝ _ (borel ℝ) g
    rw [Real.borel_eq_generateFrom_Ioi_rat]
    apply measurable_generateFrom
    intro t ht
    obtain ⟨r, hr⟩ := mem_iUnion.mp ht
    have heq : t = Ioi (r : ℝ) := mem_singleton_iff.mp hr
    subst t
    exact hpreimage r
  refine ⟨AEEqFun.mk g hmeas.aestronglyMeasurable, fun r => ?_⟩
  apply (MeasureAlgebra.ofSet_eq_iff ν _ _).mpr
  filter_upwards [AEEqFun.coeFn_mk g hmeas.aestronglyMeasurable, hEae] with y hg hy
  apply propext
  change (r : ℝ) < (AEEqFun.mk g hmeas.aestronglyMeasurable : Y →ₘ[ν] ℝ) y ↔ y ∈ cuts r
  rw [hg]
  exact hcut r y hy

end
end ConditionalKernelsNondividing
