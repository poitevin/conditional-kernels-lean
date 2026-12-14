import ConditionalKernelsNondividing.ConditionalSlices

/-! Transport of the anchored ratio cuts of conditional slices. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis ProbabilityTheory Set
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {ι : Type*} (c : ι → p.Space μ)

local instance sliceTransportSourceRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance sliceTransportTargetRealBanachLattice : RealBanachLattice (q.Space ν) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance finiteAnchorWeightForSliceTransport {X : Type*} [MeasurableSpace X]
    {r : Exponent X} {ρ : Measure X} (a : r.Space ρ) : IsFiniteMeasure (anchorMeasure ρ r a.1) :=
  isFiniteMeasure_anchorMeasure a.property

namespace RealLevel

private theorem exists_scalarKernel_coefficient_transport
    (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (a u : p.Space μ) (ha : 0 ≤ a) (x : ℝ) :
    ∃ v : p.Space μ,
      ((fun ω => v.1 ω / a.1 ω) =ᵐ[anchorMeasure μ p a.1]
        fun ω => (anchoredScalarKernel c a u ω (Iic x)).toReal) ∧
      ((fun y => (J v).1 y / (J a).1 y) =ᵐ[anchorMeasure ν q (J a).1]
        fun y => (anchoredScalarKernel (J ∘ c) (J a) (J u) y (Iic x)).toReal) := by
  let U (_ : Fin 1) : p.Space μ := u
  let eval (z : Fin 1 → ℝ) : ℝ := z 0
  have heval : Measurable eval := measurable_pi_apply _
  obtain ⟨v, _, _, hv, hJv⟩ := exists_conditionalKernel_coefficient_transport J a ha hmod c U
    (heval measurableSet_Iic : MeasurableSet (eval ⁻¹' Iic x))
  have hsrc := conditionalKernel_comp_measurable_ae (ν := anchorMeasure μ p a.1)
    (sliceConditioning_le_ambient c a) (measurable_anchoredRatios a U).aemeasurable heval
  have hdst := conditionalKernel_comp_measurable_ae (ν := anchorMeasure ν q (J a).1)
    (sliceConditioning_le_ambient (J ∘ c) (J a))
    (measurable_anchoredRatios (J a) (J ∘ U)).aemeasurable heval
  refine ⟨v, hv.trans ?_, hJv.trans ?_⟩
  · filter_upwards [hsrc] with ω hω
    change anchoredScalarKernel c a u ω = _ at hω
    rw [hω, Measure.map_apply heval measurableSet_Iic]
    rfl
  · filter_upwards [hdst] with y hy
    change anchoredScalarKernel (J ∘ c) (J a) (J u) y = _ at hy
    rw [hy, Measure.map_apply heval measurableSet_Iic]
    rfl

private theorem anchorRatioCut_slice_eq_of_coefficient (t : QuantileLevel)
    (a u v : p.Space μ) (ha : 0 ≤ a) (x : ℝ)
    (hv : (fun ω => v.1 ω / a.1 ω) =ᵐ[anchorMeasure μ p a.1]
      fun ω => (anchoredScalarKernel c a u ω (Iic x)).toReal) :
    anchorRatioCut a (anchoredConditionalSlice c t a u ha) x =
      anchorRatioCut a (-v) (-(t.val : ℝ)) := by
  unfold anchorRatioCut
  apply (indicatorPart_eq_iff_ae_anchorMeasure a _ _).mpr
  have hneg := (withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_eq (AEEqFun.coeFn_neg v.1)
  filter_upwards [ae_anchoredConditionalSlice_ratio c t a u ha, hv, hneg] with ω hslice hcoef hnegω
  change ((-v).1 : Ω → ℝ) ω = -v.1 ω at hnegω
  change (x < (anchoredConditionalSlice c t a u ha).1 ω / a.1 ω) =
    (-(t.val : ℝ) < (-v).1 ω / a.1 ω)
  apply propext
  rw [hslice, hnegω, neg_div, neg_lt_neg_iff, hcoef, ← measureReal_def, ← cdf_eq_real]
  exact not_le.symm.trans ((not_congr (lowerQuantile_le_iff_cdf t _ x)).trans not_le)

/-- A modular-preserving lattice isometry transports the anchored slice to
the slice computed over the image parameters and image anchor. -/
theorem map_anchoredConditionalSlice (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    J (anchoredConditionalSlice c t a u ha) =
      anchoredConditionalSlice (J ∘ c) t (J a) (J u) (nakanoIsometry_map_nonneg ha) := by
  have hJa : 0 ≤ J a := nakanoIsometry_map_nonneg ha
  apply eq_of_anchorRatioCuts_eq (map_mem_principalBand J ha (anchoredConditionalSlice_mem_principalBand c t a u ha))
    (anchoredConditionalSlice_mem_principalBand (J ∘ c) t (J a) (J u) hJa)
  intro x
  obtain ⟨v, hv, hJv⟩ := exists_scalarKernel_coefficient_transport c J hmod a u ha (x : ℝ)
  rw [← map_anchorRatioCut J _ _ _ ha,
    anchorRatioCut_slice_eq_of_coefficient c t a u v ha _ hv,
    anchorRatioCut_slice_eq_of_coefficient (J ∘ c) t (J a) (J u) (J v) hJa _ hJv,
    map_anchorRatioCut J _ _ _ ha, J.map_neg]

/-- Transport of the parameter band and a covering anchor gives transport of the slice. -/
theorem map_conditionalSlice (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1) (t : QuantileLevel) (f : p.Space μ) :
    J (conditionalSlice c t f) = conditionalSlice (J ∘ c) t (J f) := by
  obtain ⟨a, haS, ha, hcover⟩ := exists_coveringAnchor_parameterBandPart c f
  have hJpart := map_parameterBandPart_generated_image J (range c) f
  rw [← range_comp] at hJpart
  have haImage : J a ∈ ClosedBanachSublattice.generated (range (J ∘ c)) := by
    rw [range_comp]
    exact map_mem_generated_image J haS
  have hcoverImage : parameterBandPart
      (ClosedBanachSublattice.generated (range (J ∘ c)) : Set (q.Space ν)) (J f) ∈ principalBand (J a) :=
    hJpart ▸ map_mem_principalBand J ha hcover
  rw [conditionalSlice_eq_anchoredConditionalSlice c t a f ha haS hcover,
    map_anchoredConditionalSlice c J hmod t a _ ha, hJpart,
    conditionalSlice_eq_anchoredConditionalSlice (J ∘ c) t (J a) (J f)
      (nakanoIsometry_map_nonneg ha) haImage hcoverImage]

private theorem sliceConditioning_mono_of_range_subset {κ : Type*} (d : κ → p.Space μ)
    (h : range c ⊆ range d) (a : p.Space μ) : sliceConditioning c a ≤ sliceConditioning d a := by
  apply anchorConditioning_le_iff.mpr
  refine ⟨measurableSet_anchorSupport _ _ _, measurable_anchorExponent _ _ _, ?_⟩
  intro i
  obtain ⟨j, hj⟩ := h (mem_range_self i)
  simpa only [hj] using measurable_anchorRatio a.1 p (fun j ω => (d j).1 ω) j

/-- The slice depends on the parameter vectors, with any choice of names. -/
theorem conditionalSlice_eq_of_range_eq {κ : Type*} (d : κ → p.Space μ)
    (h : range c = range d) (t : QuantileLevel) (f : p.Space μ) :
    conditionalSlice c t f = conditionalSlice d t f := by
  obtain ⟨a, haS, ha, hcover⟩ := exists_coveringAnchor_parameterBandPart c f
  have haD := haS
  have hcoverD := hcover
  rw [h] at haD hcoverD
  have hcond := le_antisymm (sliceConditioning_mono_of_range_subset c d h.le a)
    (sliceConditioning_mono_of_range_subset d c h.ge a)
  rw [conditionalSlice_eq_anchoredConditionalSlice c t a f ha haS hcover,
    conditionalSlice_eq_anchoredConditionalSlice d t a f ha haD hcoverD]
  have hK := anchoredConditionalSlice_eq_of_conditioningWithNullSets_eq c d t a
    (parameterBandPart (ClosedBanachSublattice.generated (range c) : Set (p.Space μ)) f) ha
    (congrArg (fun m => conditioningWithNullSets m (anchorMeasure μ p a.1)) hcond)
  simpa only [h] using hK

end RealLevel

/-- Rational API specializations of the real-level results. -/
theorem map_anchoredConditionalSlice (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1)
    (t : QuantileLevel) (a u : p.Space μ) (ha : 0 ≤ a) :
    J (anchoredConditionalSlice c t a u ha) =
      anchoredConditionalSlice (J ∘ c) t (J a) (J u) (nakanoIsometry_map_nonneg ha) := by
  exact RealLevel.map_anchoredConditionalSlice (c := c) (J := J) (hmod := hmod) (t := t.toReal) (a := a) (u := u) (ha := ha)

theorem map_conditionalSlice (J : LatticeLinearIsometry (p.Space μ) (q.Space ν))
    (hmod : ∀ f, q.modular ν (J f).1 = p.modular μ f.1) (t : QuantileLevel) (f : p.Space μ) :
    J (conditionalSlice c t f) = conditionalSlice (J ∘ c) t (J f) := by
  exact RealLevel.map_conditionalSlice (c := c) (J := J) (hmod := hmod) (t := t.toReal) (f := f)

theorem conditionalSlice_eq_of_range_eq {κ : Type*} (d : κ → p.Space μ)
    (h : range c = range d) (t : QuantileLevel) (f : p.Space μ) :
    conditionalSlice c t f = conditionalSlice d t f := by
  exact RealLevel.conditionalSlice_eq_of_range_eq (c := c) (κ := κ) (d := d) (h := h) (t := t.toReal) (f := f)

end ConditionalKernelsNondividing
