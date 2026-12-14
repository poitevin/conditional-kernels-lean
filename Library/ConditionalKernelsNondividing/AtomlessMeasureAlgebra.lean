import ConditionalKernelsNondividing.FiniteMeasureAlgebra
import Nakano.Analysis.Atomless

/-! Actual splitting of every nonzero class in an atomless finite measure
algebra, and exact change of equal measure presentations. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

theorem measureAlgebra_empty_le (e : MeasureAlgebra μ) :
    MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty ≤ e := by
  have h := (MeasureAlgebra.ofSet_le_iff μ MeasurableSet.empty
    (MeasureAlgebra.representative μ e).2).mpr (Eventually.of_forall fun _ h => False.elim h)
  exact h.trans_eq (MeasureAlgebra.ofSet_representative μ e)

def measureAlgebraOrderIsoOfEq (h : μ = ν) : MeasureAlgebra μ ≃o MeasureAlgebra ν := by
  subst ν
  exact OrderIso.refl _

theorem measureAlgebraOrderIsoOfEq_ofSet (h : μ = ν) {E : Set Ω} (hE : MeasurableSet E) :
    measureAlgebraOrderIsoOfEq h (MeasureAlgebra.ofSet μ E hE) = MeasureAlgebra.ofSet ν E hE := by
  subst ν
  rfl

theorem measureAlgebraOrderIsoOfEq_trans_ofSet
    {β : Type*} [PartialOrder β] (h : μ = ν) (R : MeasureAlgebra ν ≃o β)
    {E : Set Ω} (hE : MeasurableSet E) :
    ((measureAlgebraOrderIsoOfEq h).trans R) (MeasureAlgebra.ofSet μ E hE) =
      R (MeasureAlgebra.ofSet ν E hE) :=
  congrArg R (measureAlgebraOrderIsoOfEq_ofSet h hE)

/-- Atomlessness is an actual strictly intermediate event CLASS, with
respect to the original almost-everywhere inclusion order. -/
theorem measureAlgebra_exists_between [IsFiniteMeasure μ] (hμ : IsAtomlessMeasure μ)
    (e : MeasureAlgebra μ) (he : e ≠ ⊥) :
    ∃ f : MeasureAlgebra μ, ⊥ < f ∧ f < e := by
  let s := MeasureAlgebra.representative μ e
  have hspos : 0 < μ.real s.1 :=
    ENNReal.toReal_pos ((MeasureAlgebra.mass_eq_zero_iff μ e).not.mpr he)
      (MeasureAlgebra.mass_ne_top μ e)
  obtain ⟨t, ht, hts, htpos, htlt⟩ := hμ s.2 hspos (measure_ne_top _ _)
  let f := MeasureAlgebra.ofSet μ t ht
  have hf : f ≠ ⊥ := by
    intro hz
    have hmass := congrArg (fun x => (MeasureAlgebra.mass μ x).toReal) hz
    simp only [f, MeasureAlgebra.mass_ofSet, MeasureAlgebra.mass_bot, ENNReal.toReal_zero] at hmass
    exact (ne_of_gt htpos) hmass
  refine ⟨f, bot_lt_iff_ne_bot.mpr hf, ?_⟩
  have hle : f ≤ e := by
    rw [← MeasureAlgebra.ofSet_representative μ e]
    exact (MeasureAlgebra.ofSet_le_iff μ ht s.2).mpr (Eventually.of_forall fun _ hx => hts hx)
  apply lt_of_le_not_ge hle
  intro hge
  have hr := ENNReal.toReal_mono (MeasureAlgebra.mass_ne_top μ f) (MeasureAlgebra.mass_mono μ hge)
  change (MeasureAlgebra.mass μ e).toReal ≤ (MeasureAlgebra.mass μ (MeasureAlgebra.ofSet μ t ht)).toReal at hr
  rw [MeasureAlgebra.mass_ofSet] at hr
  change μ.real s.1 ≤ μ.real t at hr
  exact (not_le_of_gt htlt) hr

end
end ConditionalKernelsNondividing
