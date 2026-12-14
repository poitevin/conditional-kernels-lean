import ConditionalKernelsNondividing.ConditionalSlices
import ConditionalKernelsNondividing.RationalProjections

/-! Relating rational linear slices to the joint supported kernel. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis ProbabilityTheory Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {n : ℕ}

local instance sliceProjectionsBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance sliceProjectionsFiniteAnchorMeasure (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

/-- A rational linear combination of a tuple of Nakano vectors. -/
def rationalLinearCombination (q : Fin n → ℚ) (w : Fin n → p.Space μ) : p.Space μ :=
  ∑ i, (q i : ℝ) • w i

@[simp]
theorem rationalLinearCombination_single (w : Fin n → p.Space μ) (i : Fin n) :
    rationalLinearCombination (Pi.single i 1) w = w i := by
  unfold rationalLinearCombination
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem parameterBandPart_rationalLinearCombination (S : Set (p.Space μ))
    (q : Fin n → ℚ) (w : Fin n → p.Space μ) :
    parameterBandPart S (rationalLinearCombination q w) =
      rationalLinearCombination q (fun i => parameterBandPart S (w i)) := by
  change parameterBandProjection S (∑ i, (q i : ℝ) • w i) = _
  simp only [map_sum, map_smul, rationalLinearCombination, parameterBandProjection, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- A rational linear combination of vectors agrees with the pointwise linear form. -/
theorem ae_rationalLinearCombination (q : Fin n → ℚ) (w : Fin n → p.Space μ) :
    ((rationalLinearCombination q w).1 : Ω → ℝ) =ᵐ[μ]
      fun ω => rationalLinearForm q (fun i => (w i).1 ω) := by
  have h (s : Finset (Fin n)) :
      (((∑ i ∈ s, (q i : ℝ) • w i : p.Space μ)).1 : Ω → ℝ) =ᵐ[μ]
        fun ω => ∑ i ∈ s, (q i : ℝ) * (w i).1 ω := by
    induction s using Finset.induction_on with
    | empty => simpa using (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [AEEqFun.coeFn_add ((q i : ℝ) • w i).1
        (∑ j ∈ s, (q j : ℝ) • w j : p.Space μ).1,
        AEEqFun.coeFn_smul (q i : ℝ) (w i).1, ih] with ω hadd hsmul hsum
      change (((q i : ℝ) • w i).1 + (∑ j ∈ s, (q j : ℝ) • w j : p.Space μ).1) ω = _
      rw [hadd, Pi.add_apply, show ((q i : ℝ) • w i).1 = (q i : ℝ) • (w i).1 from rfl,
        hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_insert hi]
  exact h Finset.univ

private theorem rationalLinearCombination_mem_principalBand (q : Fin n → ℚ)
    (w : Fin n → p.Space μ) (a : p.Space μ) (hw : ∀ i, w i ∈ principalBand a) :
    rationalLinearCombination q w ∈ principalBand a := by
  apply mem_principalBand_iff_ae_vanishes.mpr
  filter_upwards [ae_rationalLinearCombination q w,
    ae_all_iff.mpr (fun i => mem_principalBand_iff_ae_vanishes.mp (hw i))] with ω hsum hwω ha
  simp [hsum, rationalLinearForm, fun i => hwω i ha]

variable {ι : Type*}

set_option quotPrecheck false in
local notation "S(" b ")" => (ClosedBanachSublattice.generated (range b) : Set (p.Space μ))

/-- On an anchor covering the supported tuple, the projected kernel computes the slice. -/
theorem ae_conditionalSlice_eq_anchor_mul_lowerQuantile_map (b : ι → p.Space μ)
    (a : p.Space μ) (ha : 0 ≤ a) (haB : a ∈ S(b)) (w : Fin n → p.Space μ)
    (hcover : ∀ i, parameterBandPart S(b) (w i) ∈ principalBand a)
    (q : Fin n → ℚ) (t : QuantileLevel) :
    let F := fun ω i => (parameterBandPart S(b) (w i)).1 ω / a.1 ω
    ((conditionalSlice b t (rationalLinearCombination q w)).1 : Ω → ℝ)
      =ᵐ[μ] fun ω =>
        a.1 ω * lowerQuantile t ((conditionalKernel (sliceConditioning b a)
          (anchorMeasure μ p a.1) F ω).map (rationalLinearForm q)) := by
  intro F
  let u := fun i => parameterBandPart S(b) (w i)
  let ν := anchorMeasure μ p a.1
  let g := rationalLinearCombination q u
  let f := rationalLinearCombination q w
  have hf : parameterBandPart S(b) f = g :=
    parameterBandPart_rationalLinearCombination S(b) q w
  have hg := rationalLinearCombination_mem_principalBand q u a hcover
  have hF : Measurable F := measurable_pi_iff.mpr fun i => (u i).1.measurable.div a.1.measurable
  have hobs : (fun ω => g.1 ω / a.1 ω) =ᵐ[ν] rationalLinearForm q ∘ F := by
    filter_upwards [(withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_eq
      (ae_rationalLinearCombination q u)] with ω hω
    change g.1 ω / a.1 ω = ∑ i, (q i : ℝ) * ((u i).1 ω / a.1 ω)
    change g.1 ω = rationalLinearForm q (fun i => (u i).1 ω) at hω
    rw [hω, rationalLinearForm, Finset.sum_div]
    simp only [mul_div_assoc]
  have hK : anchoredScalarKernel b a g =ᵐ[ν] fun ω =>
      (conditionalKernel (sliceConditioning b a) ν F ω).map (rationalLinearForm q) := by
    change conditionalKernel (sliceConditioning b a) ν (fun ω => g.1 ω / a.1 ω) =ᵐ[ν] _
    rw [conditionalKernel_congr_ae hobs]
    exact conditionalKernel_comp_measurable_ae (sliceConditioning_le_ambient b a)
      hF.aemeasurable (measurable_rationalLinearForm q)
  change ((conditionalSlice b t f).1 : Ω → ℝ) =ᵐ[μ] _
  rw [conditionalSlice_eq_anchoredConditionalSlice b t a f ha haB (hf.symm ▸ hg), hf]
  exact ae_anchoredConditionalSlice_of_ae_eq_kernel b t a g ha hK

/-- Dividing the slice by a covering anchor recovers the projected quantile on the anchor weight. -/
theorem ae_conditionalSlice_ratio_eq_lowerQuantile_map (b : ι → p.Space μ)
    (a : p.Space μ) (ha : 0 ≤ a) (haB : a ∈ S(b)) (w : Fin n → p.Space μ)
    (hcover : ∀ i, parameterBandPart S(b) (w i) ∈ principalBand a)
    (q : Fin n → ℚ) (t : QuantileLevel) :
    let F := fun ω i => (parameterBandPart S(b) (w i)).1 ω / a.1 ω
    (fun ω => (conditionalSlice b t (rationalLinearCombination q w)).1 ω / a.1 ω)
      =ᵐ[anchorMeasure μ p a.1] fun ω =>
        lowerQuantile t ((conditionalKernel (sliceConditioning b a)
          (anchorMeasure μ p a.1) F ω).map (rationalLinearForm q)) := by
  intro F
  filter_upwards [(withDensity_absolutelyContinuous μ (variablePower p a.1)).ae_eq
    (ae_conditionalSlice_eq_anchor_mul_lowerQuantile_map b a ha haB w hcover q t),
    ae_anchorWeight_pos a ha] with ω hω hpos
  rw [hω, mul_div_cancel_left₀ _ hpos.ne']

end

end ConditionalKernelsNondividing
