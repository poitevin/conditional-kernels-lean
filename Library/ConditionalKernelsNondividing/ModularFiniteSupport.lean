import ConditionalKernelsNondividing.ModularScalingBackground

/-! The exact original finite-level-cut estimate and sigma-finiteness of
each native vector support, without sigma-finiteness of the ambient
measure or the band of an arbitrary parameter family. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Exponent Ω}
  (K : WeightedDefect.ExponentInterval)
  (hpK : ∀ᵐ x ∂μ, p x ∈ Icc K.lower K.upper)

theorem modular_cut_denominator_pos {ε : ℝ} (hε : 0 < ε) :
    0 < min (ENNReal.ofReal ε ^ K.lower) (ENNReal.ofReal ε ^ K.upper) :=
  lt_min (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hε)
    (zero_le_one.trans K.one_le_lower))
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hε)
      (zero_le_one.trans (K.one_le_lower.trans K.lower_le_upper)))

include hpK in
/-- The LITERAL source two-endpoint denominator, for every positive
threshold, not only thresholds at most one. -/
theorem measure_strictCut_le_modular_div (f : p.Space μ) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε < |f.1 x|} ≤ p.modular μ f.1 /
      min (ENNReal.ofReal ε ^ K.lower) (ENNReal.ofReal ε ^ K.upper) := by
  let D := min (ENNReal.ofReal ε ^ K.lower) (ENNReal.ofReal ε ^ K.upper)
  let E := {x | ε < |f.1 x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const f.1.measurable.abs
  have hprod : D * μ E ≤ p.modular μ f.1 := by
    calc
      _ = ∫⁻ _x in E, D ∂μ := by simp only [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in E, variablePower p f.1 x ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hpK, ae_restrict_mem hE] with x hx htail
        have hεx : ε ≤ |f.1 x| := le_of_lt htail
        have hlow : D ≤ ENNReal.ofReal ε ^ p x := by
          by_cases hε1 : 1 ≤ ε
          · exact (min_le_left _ _).trans (ENNReal.rpow_le_rpow_of_exponent_le
              (ENNReal.one_le_ofReal.mpr hε1) hx.1)
          · exact (min_le_right _ _).trans (ENNReal.rpow_le_rpow_of_exponent_ge
              (ENNReal.ofReal_le_one.mpr (le_of_not_ge hε1)) hx.2)
        exact hlow.trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hεx) (p.nonneg x))
      _ ≤ p.modular μ f.1 := lintegral_mono' Measure.restrict_le_self le_rfl
  exact (ENNReal.le_div_iff_mul_le
    (Or.inl (modular_cut_denominator_pos K hε).ne') (Or.inr f.property.ne)).mpr
      (by simpa only [mul_comm] using hprod)

include hpK in
theorem measure_strictCut_lt_top (f : p.Space μ) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε < |f.1 x|} < ∞ :=
  (measure_strictCut_le_modular_div K hpK f hε).trans_lt
    (ENNReal.div_lt_top f.property.ne (modular_cut_denominator_pos K hε).ne')

include hpK in
/-- An ACTUAL sigma-finite restriction to the SAME original vector's
support. No such claim is made about a whole parameter-generated band. -/
theorem sigmaFinite_restrict_nativeVector_support (f : p.Space μ) :
    SigmaFinite (μ.restrict {x | f.1 x ≠ 0}) := by
  let support := {x | f.1 x ≠ 0}
  let zeroSet := {x | f.1 x = 0}
  let E (n : ℕ) := {x | (1 : ℝ) / (n + 1) < |f.1 x|}
  have hzero : MeasurableSet zeroSet := f.1.measurable (measurableSet_singleton 0)
  have hz : μ.restrict support zeroSet = 0 := by
    rw [Measure.restrict_apply hzero]
    have hempty : zeroSet ∩ support = ∅ := by ext x; simp [zeroSet, support]
    rw [hempty, measure_empty]
  refine ⟨⟨⟨(fun n => E n ∪ zeroSet), (fun _ => mem_univ _), ?_, ?_⟩⟩⟩
  · intro n
    calc
      μ.restrict support (E n ∪ zeroSet) ≤ μ.restrict support (E n) + μ.restrict support zeroSet :=
        measure_union_le _ _
      _ = μ.restrict support (E n) := by rw [hz, add_zero]
      _ ≤ μ (E n) := Measure.restrict_le_self _
      _ < ∞ := measure_strictCut_lt_top K hpK f (by positivity)
  · apply eq_univ_of_forall
    intro x
    by_cases hx : f.1 x = 0
    · exact mem_iUnion.mpr ⟨0, Or.inr hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      exact mem_iUnion.mpr ⟨n, Or.inl hn⟩

end
end ConditionalKernelsNondividing
