import Axioms2.BandL1
import Axioms2.CompleteMeasureL1
import Axioms2.OrderContinuityModel

/-! Finite Banach function space coordinates for the principal band. -/

namespace Axioms2

open GurarijBanachLattice MeasureTheory Filter
open scoped ENNReal

noncomputable section

universe v

/-- A lattice isomorphism onto a solid subspace of L¹ over a complete finite
measure space, carrying the specified generator to the constant one.
The range carries the norm transported from the source lattice. -/
structure BandRepresentation (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] (u : E) where
  carrier : Type v
  measurable : MeasurableSpace carrier
  measure : @Measure carrier measurable
  finite : IsFiniteMeasure measure
  complete : measure.IsComplete
  map : letI := measurable; LatticeLinearMap E (Lp ℝ 1 measure)
  injective : Function.Injective map
  solid : ∀ (x : E) (f : Lp ℝ 1 measure), |f| ≤ |map x| → f ∈ Set.range map
  map_unit : (map u : carrier → ℝ) =ᵐ[measure] fun _ => 1

/-- The coordinate isomorphism onto the solid linear range. -/
def BandRepresentation.equivRange {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] {u : E} (R : BandRepresentation E u) : E ≃ₗ[ℝ] R.map.toLinearMap.range :=
  LinearEquiv.ofInjective R.map.toLinearMap R.injective

/-- With the norm transported to the range by the inverse isomorphism, the
coordinate map preserves the original norm. -/
def BandRepresentation.transportedNorm {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] {u : E} (R : BandRepresentation E u) (f : R.map.toLinearMap.range) : ℝ :=
  ‖R.equivRange.symm f‖

@[simp]
theorem BandRepresentation.transportedNorm_equivRange
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] {u : E}
    (R : BandRepresentation E u) (x : E) : R.transportedNorm (R.equivRange x) = ‖x‖ := by
  simp [BandRepresentation.transportedNorm]

section Indicators

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  {u : E} (R : BandRepresentation E u) {s : Set R.carrier}

/-- The L¹ indicator attached to a measurable set in the representation. -/
def BandRepresentation.indicatorLp (hs : @MeasurableSet _ R.measurable s) :
    letI := R.measurable; Lp ℝ 1 R.measure := by
  letI := R.measurable
  letI := R.finite
  exact indicatorConstLp 1 hs (measure_ne_top R.measure s) (1 : ℝ)

/-- Solidity and the normalized generator put every measurable indicator in
the coordinate range. -/
theorem BandRepresentation.indicatorLp_mem_range (hs : @MeasurableSet _ R.measurable s) :
    R.indicatorLp hs ∈ Set.range R.map := by
  letI := R.measurable
  letI := R.finite
  let f := R.indicatorLp hs
  apply R.solid u
  apply (Lp.coeFn_le |f| |R.map u|).mp
  have hf : f =ᵐ[R.measure] s.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hf, R.map_unit, Lp.coeFn_abs f, Lp.coeFn_abs (R.map u)]
    with t ht hu hfa hua
  change (|f| : Lp ℝ 1 R.measure) t ≤ (|R.map u| : Lp ℝ 1 R.measure) t
  rw [hfa, hua, ht, hu]
  by_cases hst : t ∈ s <;> simp [hst]

/-- The unique vector represented by the indicator of a measurable set. -/
def BandRepresentation.indicator (hs : @MeasurableSet _ R.measurable s) : E :=
  (R.indicatorLp_mem_range hs).choose

@[simp]
theorem BandRepresentation.map_indicator (hs : @MeasurableSet _ R.measurable s) :
    R.map (R.indicator hs) = R.indicatorLp hs :=
  (R.indicatorLp_mem_range hs).choose_spec

theorem BandRepresentation.indicator_eq_zero_iff (hs : @MeasurableSet _ R.measurable s) :
    R.indicator hs = 0 ↔ R.measure s = 0 := by
  letI := R.measurable
  letI := R.finite
  have hn : ‖R.indicatorLp hs‖ = R.measure.real s := by
    unfold BandRepresentation.indicatorLp
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    norm_num
  have hnull : R.indicatorLp hs = 0 ↔ R.measure s = 0 := by
    rw [← norm_eq_zero, hn, measureReal_def, ENNReal.toReal_eq_zero_iff]
    simp [measure_ne_top]
  rw [← hnull, ← R.map_indicator hs, ← R.map.map_zero]
  exact R.injective.eq_iff.symm

end Indicators

section WeakUnit

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E]

/-- Construct complete finite L¹ coordinates for an order-continuous Banach
lattice whose weak unit generates the whole space as a band. -/
def bandRepresentationOfWeakUnit (h : DisjointSequencesAreNormNull E)
    {u : E} (hu : 0 ≤ u) (hband : ∀ x : E, x ∈ principalBand u) :
    BandRepresentation E u := by
  classical
  let data := exists_faithful_principalBand_functional h hu
  let φ := data.choose
  have hφ : IsPositiveContinuousLinearFunctional φ := data.choose_spec.1
  have hfaith := data.choose_spec.2
  letI : MeasurableSpace (BandSpectrum u hu) := borel _
  letI : BorelSpace (BandSpectrum u hu) := ⟨rfl⟩
  let μ := bandControlMeasure u hu φ hφ
  let J := bandL1LatticeMap hu φ hφ h hband
  let C : LatticeLinearMap (Lp ℝ 1 μ) (Lp ℝ 1 μ.completion) :=
    ⟨(completeMeasureL1 μ).toLinearMap, completeMeasureL1_abs μ⟩
  have hCin : Function.Injective C := (completeMeasureL1 μ).injective
  refine
    { carrier := NullMeasurableSpace (BandSpectrum u hu) μ
      measurable := inferInstance
      measure := μ.completion
      finite := inferInstance
      complete := inferInstance
      map := C.comp J
      injective := hCin.comp (bandL1_injective hu φ hφ h hband hfaith)
      solid := ?_
      map_unit := ?_ }
  · intro x f hf
    obtain ⟨g, hgf⟩ := completeMeasureL1_surjective μ f
    change C g = f at hgf
    have hle : C |g| ≤ C |J x| := by
      simpa only [C.map_latticeAbs, hgf, LatticeLinearMap.comp_apply] using hf
    have hgle : |g| ≤ |J x| := by
      apply sup_eq_right.mp
      apply hCin
      rw [C.map_sup, sup_eq_right.mpr hle]
    obtain ⟨y, hy⟩ := bandL1_solid_range hu φ hφ h hband hfaith hgle
    exact ⟨y, (congrArg C hy).trans hgf⟩
  · have hone : (C.comp J) u = Lp.const 1 μ.completion (1 : ℝ) := by
      change completeMeasureL1 μ (bandL1 u hu φ hφ u) = _
      rw [bandL1_unit hu φ hφ h hband]
      exact completeMeasureL1_const μ 1
    rw [hone]
    exact Lp.coeFn_const 1 μ.completion 1

end WeakUnit

section Principal

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ConditionallyCompleteLattice E] [RealBanachLattice E]
  (u : E) (hu : 0 ≤ u)

/-- The generator as an element of its closed principal band. -/
def principalBandUnit : (principalBandSublattice u hu).Space :=
  ⟨u, by
    change u ∈ (principalBandSublattice u hu : Set E)
    rw [principalBandSublattice_coe hu]
    exact generator_mem_principalBand u⟩

/-- Principal-band coordinates as in `lem:direct-band-coordinates`. -/
def principalBandRepresentation (h : DisjointSequencesAreNormNull E) :
    BandRepresentation (principalBandSublattice u hu).Space (principalBandUnit u hu) := by
  let S := principalBandSublattice u hu
  letI := S.spaceRealBanachLattice
  let v := principalBandUnit u hu
  have hv : 0 ≤ v := hu
  have hall (x : S.Space) : x ∈ principalBand v := by
    apply mem_principalBand_iff.mpr
    intro z hz
    have hzb : z.val ∈ principalBand u := by
      rw [← principalBandSublattice_coe hu]
      exact z.property
    have hzd : LatticeDisjoint z.val u := congrArg Subtype.val hz
    have hz0 : z = 0 := Subtype.ext (eq_zero_of_mem_principalBand_of_disjoint hzb hzd)
    subst z
    exact LatticeDisjoint.zero_right x
  exact bandRepresentationOfWeakUnit (principalBand_disjointSequences_normNull h hu) hv hall

end Principal

open Nakano.ContinuousLogic in
/-- Complete finite function coordinates for a principal band in a model of
the compiled Nakano theory. -/
def modelPrincipalBandRepresentation {parameters : LanguageParameters}
    {interval : WeightedDefect.ExponentInterval}
    {M : ContinuousLogic.Structure.{0, 0, 0, v} (nakanoSignature parameters)}
    (hM : ContinuousLogic.Theory.Models (reconstructionTheory parameters interval) M.toPrestructure)
    [∀ n, CompleteSpace (M.Carrier n)]
    (u : (modelReduct hM).CompletedSeparatedDirectedPoint) (hu : 0 ≤ u) :=
  letI := modelConditionallyCompleteLattice hM
  letI : RealBanachLattice (modelReduct hM).CompletedSeparatedDirectedPoint :=
    { toCompleteSpace := inferInstance
      toIsOrderedAddMonoid := inferInstance
      toIsOrderedModule := inferInstance
      toHasSolidNorm := inferInstance }
  principalBandRepresentation u hu (model_disjointSequences_normNull hM)

end
end Axioms2
