import NakanoFoundations.RationalProjections

/-! Rational projections of measures and almost-everywhere equality of kernels. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory

export NakanoLattices (rationalLinearForm measurable_rationalLinearForm
  finiteMeasure_eq_of_rationalProjection_Iic)

/-- Equality of all rational one-dimensional projections implies equality of the joint laws. -/
theorem measure_eq_of_forall_rationalLinearForm_map_eq {n : ℕ} {η ξ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (h : ∀ q : Fin n → ℚ, η.map (rationalLinearForm q) = ξ.map (rationalLinearForm q)) :
    η = ξ := by
  apply finiteMeasure_eq_of_rationalProjection_Iic
  intro q r
  rw [h q]

/-- Countability lets the rational projections recover two joint kernels on a common conull set. -/
theorem ae_eq_of_forall_rationalLinearForm_map_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : @Measure Ω mΩ} {n : ℕ} {K L : Ω → Measure (Fin n → ℝ)}
    [∀ ω, IsFiniteMeasure (K ω)] [∀ ω, IsFiniteMeasure (L ω)]
    (h : ∀ q : Fin n → ℚ,
      (fun ω => (K ω).map (rationalLinearForm q)) =ᵐ[ν]
        fun ω => (L ω).map (rationalLinearForm q)) :
    K =ᵐ[ν] L := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact measure_eq_of_forall_rationalLinearForm_map_eq hω

end ConditionalKernelsNondividing
