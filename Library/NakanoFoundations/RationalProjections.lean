import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Rational linear forms determine a finite Borel measure on the value space of a tuple.
This is the lemma on rational projections in Chapter 6. -/

namespace NakanoLattices

open MeasureTheory Set

/-- The scalar linear form with the given rational coefficients. -/
def rationalLinearForm {n : ℕ} (q : Fin n → ℚ) (z : Fin n → ℝ) : ℝ :=
  ∑ i, (q i : ℝ) * z i

theorem measurable_rationalLinearForm {n : ℕ} (q : Fin n → ℚ) :
    Measurable (rationalLinearForm q) := by
  unfold rationalLinearForm
  fun_prop

/-- The rational lower half-spaces determine a finite Borel measure.
The zero direction recovers the total mass, including mass zero. -/
theorem finiteMeasure_eq_of_rationalProjection_Iic
    {n : ℕ} {η ξ : Measure (Fin n → ℝ)} [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (h : ∀ (q : Fin n → ℚ) (r : ℚ),
      (η.map (rationalLinearForm q)) (Iic (r : ℝ)) =
        (ξ.map (rationalLinearForm q)) (Iic (r : ℝ))) : η = ξ := by
  have hzero : rationalLinearForm (0 : Fin n → ℚ) ⁻¹' Iic (0 : ℝ) = univ := by
    ext z
    simp [rationalLinearForm]
  have hmass : η univ = ξ univ := by
    have ht := h 0 0
    simpa only [Measure.map_apply (measurable_rationalLinearForm 0) measurableSet_Iic,
      Rat.cast_zero, hzero] using ht
  have hproj (q : Fin n → ℚ) :
      η.map (rationalLinearForm q) = ξ.map (rationalLinearForm q) := by
    apply ext_of_generate_finite (⋃ r : ℚ, {Iic (r : ℝ)})
      Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
    · intro s hs
      obtain ⟨r, hr⟩ := mem_iUnion.mp hs
      rw [mem_singleton_iff.mp hr]
      exact h q r
    · simpa only [Measure.map_apply (measurable_rationalLinearForm q) MeasurableSet.univ,
        preimage_univ] using hmass
  -- The characteristic functions agree on the dense set of rational directions.
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let d := fun q : Fin n → ℚ => e (fun i => (q i : ℝ))
  have hd : DenseRange d := by
    have hrat : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.surjective.denseRange.comp hrat
      (PiLp.continuous_toLp 2 _)
  have hchar (ν : Measure (Fin n → ℝ)) (q : Fin n → ℚ) :
      charFun (ν.map e) (d q) = charFun (ν.map (rationalLinearForm q)) 1 := by
    have hinner (z : Fin n → ℝ) : inner ℝ (e z) (d q) = rationalLinearForm q z := by
      rw [PiLp.inner_apply]
      rfl
    rw [charFun_apply, integral_map_equiv, charFun_apply_real,
      integral_map (measurable_rationalLinearForm q).aemeasurable (by fun_prop)]
    simp [hinner]
  have hcont (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν] :
      Continuous (charFun (ν.map e)) := by
    rw [funext (charFun_eq_fourierIntegral (μ := ν.map e))]
    exact (VectorFourier.fourierIntegral_continuous (μ := ν.map e)
      (L := innerₗ (EuclideanSpace ℝ (Fin n))) Real.continuous_probChar continuous_inner
      (integrable_const (1 : ℂ))).comp continuous_neg
  apply e.map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  apply hd.equalizer (hcont η) (hcont ξ)
  funext q
  change charFun (η.map e) (d q) = charFun (ξ.map e) (d q)
  rw [hchar, hchar, hproj q]

end NakanoLattices
