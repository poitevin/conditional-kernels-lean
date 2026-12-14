import ConditionalKernelsNondividing.BooleanScalarLift

/-! The constructed scalar lift sends actual scalar event indicators
to the indicators of their actual Boolean images, on arbitrary measures. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set

noncomputable section

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Y}

theorem aeIndicator_one_coe (s : Set Ω) (hs : MeasurableSet s) :
    (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] s.indicator (fun _ => 1) := by
  filter_upwards [aeIndicator_coeFn s hs (1 : Ω →ₘ[μ] ℝ),
    AEEqFun.coeFn_one (α := Ω) (β := ℝ) (μ := μ)] with x hx hone
  rw [hx]
  by_cases hxs : x ∈ s
  · simpa only [indicator_of_mem hxs] using hone
  · simp only [indicator_of_notMem hxs]

theorem aeIndicator_one_upperEvent (s : Set Ω) (hs : MeasurableSet s) (r : ℝ) :
    MeasureAlgebra.ofSet μ
      ((aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ⁻¹' Ioi r)
      ((aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)).measurable measurableSet_Ioi) =
      if r < 0 then MeasureAlgebra.ofSet μ univ MeasurableSet.univ
      else if r < 1 then MeasureAlgebra.ofSet μ s hs
      else MeasureAlgebra.ofSet μ ∅ MeasurableSet.empty := by
  by_cases hr0 : r < 0
  · rw [if_pos hr0]
    apply (MeasureAlgebra.ofSet_eq_iff μ _ MeasurableSet.univ).mpr
    filter_upwards [aeIndicator_one_coe s hs] with x hx
    apply propext
    change r < aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) x ↔ True
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [hxs, hr0, hr0.trans zero_lt_one]
  · rw [if_neg hr0]
    by_cases hr1 : r < 1
    · rw [if_pos hr1]
      apply (MeasureAlgebra.ofSet_eq_iff μ _ hs).mpr
      filter_upwards [aeIndicator_one_coe s hs] with x hx
      apply propext
      change r < aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) x ↔ x ∈ s
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs, hr0, hr1]
    · rw [if_neg hr1]
      apply (MeasureAlgebra.ofSet_eq_iff μ _ MeasurableSet.empty).mpr
      filter_upwards [aeIndicator_one_coe s hs] with x hx
      apply propext
      change r < aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) x ↔ False
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs, hr0, hr1]

theorem SigmaEventMorphism.scalarLift_indicatorOne (j : SigmaEventMorphism μ ν)
    (s : Set Ω) (hs : MeasurableSet s) (t : Set Y) (ht : MeasurableSet t)
    (hst : j (MeasureAlgebra.ofSet μ s hs) = MeasureAlgebra.ofSet ν t ht) :
    j.scalarLift (aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)) = aeIndicator t ht (1 : Y →ₘ[ν] ℝ) := by
  apply scalar_eq_of_rat_upper_events_eq
  intro r
  calc
    _ = j (MeasureAlgebra.ofSet μ
        ((aeIndicator s hs (1 : Ω →ₘ[μ] ℝ) : Ω → ℝ) ⁻¹' Ioi (r : ℝ))
        ((aeIndicator s hs (1 : Ω →ₘ[μ] ℝ)).measurable measurableSet_Ioi)) :=
      (j.scalarLift_transportsRatUpperCuts _ r).symm
    _ = _ := by
      rw [aeIndicator_one_upperEvent, aeIndicator_one_upperEvent]
      split_ifs
      · exact j.map_univ
      · exact hst
      · exact j.map_empty

end
end ConditionalKernelsNondividing
