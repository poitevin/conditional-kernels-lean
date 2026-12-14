import ConditionalKernelsNondividing.RealConditionalQuantiles

/-! Rational specializations of the real-level analytic quantiles.
Only these countable levels are used to recover a whole kernel on one conull set. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-- Rational probabilities strictly between zero and one. -/
abbrev QuantileLevel := ↥(Ioo (0 : ℚ) 1)

/-- The real level underlying a rational code level. -/
def QuantileLevel.toReal (t : QuantileLevel) : RealLevel.QuantileLevel :=
  ⟨(t.val : ℝ), by exact_mod_cast t.2.1, by exact_mod_cast t.2.2⟩

noncomputable def lowerQuantile (t : QuantileLevel) (η : Measure ℝ) : ℝ :=
  RealLevel.lowerQuantile t.toReal η

theorem lowerQuantile_toReal (t : QuantileLevel) (η : Measure ℝ) :
    RealLevel.lowerQuantile t.toReal η = lowerQuantile t η := rfl

theorem lowerQuantile_le_iff_cdf (t : QuantileLevel) (η : Measure ℝ) (x : ℝ) :
    lowerQuantile t η ≤ x ↔ (t.val : ℝ) ≤ cdf η x :=
  RealLevel.lowerQuantile_le_iff_cdf t.toReal η x

theorem lowerQuantile_le_iff (t : QuantileLevel) (η : Measure ℝ) [IsProbabilityMeasure η] (x : ℝ) :
    lowerQuantile t η ≤ x ↔ ENNReal.ofReal (t.val : ℝ) ≤ η (Iic x) :=
  RealLevel.lowerQuantile_le_iff t.toReal η x

theorem measurable_lowerQuantile_kernel {Ω : Type*} [MeasurableSpace Ω]
    (t : QuantileLevel) (K : Kernel Ω ℝ) [IsMarkovKernel K] :
    Measurable (fun ω => lowerQuantile t (K ω)) :=
  RealLevel.measurable_lowerQuantile_kernel t.toReal K

/-- The rational quantiles generate the measurable information in a scalar probability law. -/
theorem measurable_measure_of_forall_lowerQuantile {Ω : Type*} [MeasurableSpace Ω]
    (laws : Ω → Measure ℝ) [∀ ω, IsProbabilityMeasure (laws ω)]
    (h : ∀ t : QuantileLevel, Measurable (fun ω => lowerQuantile t (laws ω))) :
    Measurable laws := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
  rintro _ ⟨x, rfl⟩
  have hcdf : Measurable (fun ω => cdf (laws ω) x) := by
    apply measurable_of_Ioi
    intro r
    by_cases hr : r < 0
    · have huniv : (fun ω => cdf (laws ω) x) ⁻¹' Ioi r = univ :=
        eq_univ_of_forall fun ω => hr.trans_le (cdf_nonneg (laws ω) x)
      rw [huniv]
      exact MeasurableSet.univ
    · let T := {t : QuantileLevel | r < (t.val : ℝ)}
      have hcut : (fun ω => cdf (laws ω) x) ⁻¹' Ioi r =
          ⋃ t ∈ T, (fun ω => lowerQuantile t (laws ω)) ⁻¹' Iic x := by
        ext ω
        change r < cdf (laws ω) x ↔ _
        rw [mem_iUnion₂]
        constructor
        · intro hw
          obtain ⟨q, hq, hqx⟩ := exists_rat_btwn hw
          have hq0 : 0 < (q : ℝ) := (le_of_not_gt hr).trans_lt hq
          have hq1 : (q : ℝ) < 1 := hqx.trans_le (cdf_le_one (laws ω) x)
          let t : QuantileLevel := ⟨q, by exact_mod_cast hq0, by exact_mod_cast hq1⟩
          exact ⟨t, hq, (lowerQuantile_le_iff_cdf t (laws ω) x).2 hqx.le⟩
        · rintro ⟨t, ht, htx⟩
          exact (show r < (t.val : ℝ) from ht).trans_le
            ((lowerQuantile_le_iff_cdf t (laws ω) x).1 htx)
      rw [hcut]
      exact MeasurableSet.biUnion (to_countable T) fun t _ => h t measurableSet_Iic
  have heq : (fun ω => laws ω (Iic x)) = ENNReal.ofReal ∘ fun ω => cdf (laws ω) x :=
    funext fun ω => (ofReal_cdf (laws ω) x).symm
  rw [heq]
  exact ENNReal.measurable_ofReal.comp hcdf

theorem lowerQuantile_map_mul (t : QuantileLevel) (η : Measure ℝ) [IsProbabilityMeasure η]
    {c : ℝ} (hc : 0 < c) :
    lowerQuantile t (η.map (fun z => c * z)) = c * lowerQuantile t η :=
  RealLevel.lowerQuantile_map_mul t.toReal η hc

@[simp] theorem lowerQuantile_dirac_zero (t : QuantileLevel) :
    lowerQuantile t (Measure.dirac (0 : ℝ)) = 0 :=
  RealLevel.lowerQuantile_dirac_zero t.toReal

private theorem cdf_le_of_forall_lowerQuantile_eq {η ξ : Measure ℝ}
    (h : ∀ t : QuantileLevel, lowerQuantile t η = lowerQuantile t ξ) (x : ℝ) : cdf η x ≤ cdf ξ x := by
  by_contra! hgt
  obtain ⟨r, hrξ, hrη⟩ := exists_rat_btwn hgt
  have hr0 : 0 < (r : ℝ) := (cdf_nonneg ξ x).trans_lt hrξ
  have hr1 : (r : ℝ) < 1 := hrη.trans_le (cdf_le_one η x)
  let t : QuantileLevel := ⟨r, by exact_mod_cast hr0, by exact_mod_cast hr1⟩
  have hq := (lowerQuantile_le_iff_cdf t η x).mpr hrη.le
  rw [h t] at hq
  exact hrξ.not_ge ((lowerQuantile_le_iff_cdf t ξ x).mp hq)

/-- All rational lower quantiles together determine the scalar law. -/
theorem measure_eq_of_forall_lowerQuantile_eq (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (h : ∀ t : QuantileLevel, lowerQuantile t η = lowerQuantile t ξ) : η = ξ := by
  apply Measure.eq_of_cdf η ξ
  ext x
  exact le_antisymm (cdf_le_of_forall_lowerQuantile_eq h x)
    (cdf_le_of_forall_lowerQuantile_eq (fun t => (h t).symm) x)

/-- Countability of the rational levels gives one null set for the whole law. -/
theorem kernel_ae_eq_of_forall_lowerQuantile_ae_eq {Ω : Type*} {mΩ m₁ m₂ : MeasurableSpace Ω}
    {ν : @Measure Ω mΩ} (K : @Kernel Ω ℝ m₁ _) (L : @Kernel Ω ℝ m₂ _)
    [IsMarkovKernel K] [IsMarkovKernel L]
    (h : ∀ t : QuantileLevel,
      (fun ω => lowerQuantile t (K ω)) =ᵐ[ν] fun ω => lowerQuantile t (L ω)) :
    K =ᵐ[ν] L := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact measure_eq_of_forall_lowerQuantile_eq (K ω) (L ω) hω

/-- The rational tail mass is definitionally the real-level tail mass. -/
noncomputable def QuantileLevel.tailMass (t : QuantileLevel) : ℝ≥0∞ :=
  t.toReal.tailMass

theorem QuantileLevel.tailMass_pos (t : QuantileLevel) : 0 < t.tailMass :=
  RealLevel.QuantileLevel.tailMass_pos t.toReal

theorem QuantileLevel.tailMass_ne_top (t : QuantileLevel) : t.tailMass ≠ ∞ :=
  RealLevel.QuantileLevel.tailMass_ne_top t.toReal

theorem lowerQuantile_moment_le (t : QuantileLevel) (η : Measure ℝ) [IsProbabilityMeasure η]
    (q : ℝ) (hq : 0 ≤ q) :
    ENNReal.ofReal |lowerQuantile t η| ^ q ≤ t.tailMass⁻¹ * ∫⁻ z, ENNReal.ofReal |z| ^ q ∂η :=
  RealLevel.lowerQuantile_moment_le t.toReal η q hq

end ConditionalKernelsNondividing
