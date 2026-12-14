import ConditionalKernelsNondividing.ConditioningRepresentatives
import ConditionalKernelsNondividing.ProjectiveClosurePreservation
import ConditionalKernelsNondividing.ProjectiveDefinableMultiples
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A single nonnegative parameter and its weighted exponent distribution. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance positiveGeneratorBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The exponent on the interval is its real coordinate. -/
def intervalCoordinateExponent (K : WeightedDefect.ExponentInterval) :
    Exponent ↥(Icc K.lower K.upper) where
  lower := K.lower
  upper := K.upper
  one_le_lower := K.one_le_lower
  lower_le_upper := K.lower_le_upper
  toFun := Subtype.val
  measurable_toFun := measurable_subtype_coe
  lower_le t := t.2.1
  le_upper t := t.2.2

/-- The exponent map with codomain restricted to the chosen interval. -/
def exponentCoordinate (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) : Ω → ↥(Icc K.lower K.upper) :=
  fun ω => ⟨p ω, hpK.1.trans (p.lower_le ω), (p.le_upper ω).trans hpK.2⟩

theorem measurable_exponentCoordinate (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) : Measurable (exponentCoordinate K p hpK) :=
  p.measurable_toFun.subtype_mk

/-- Push the anchor weight forward by its exponent. -/
def anchorExponentDistribution (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) (a : p.Space μ) : Measure ↥(Icc K.lower K.upper) :=
  (anchorMeasure μ p a.1).map (exponentCoordinate K p hpK)

theorem anchorExponentDistribution_univ (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) (a : p.Space μ) :
    anchorExponentDistribution K p hpK a univ = p.modular μ a.1 := by
  rw [anchorExponentDistribution, Measure.map_apply (measurable_exponentCoordinate K p hpK) MeasurableSet.univ,
    preimage_univ]
  exact anchorMeasure_univ_eq_modular μ p a.1

instance anchorExponentDistributionFinite (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) (a : p.Space μ) : IsFiniteMeasure (anchorExponentDistribution K p hpK a) :=
  ⟨by rw [anchorExponentDistribution_univ]; exact a.property⟩

/-- The weighted exponent distribution computes the modular of an exponent-dependent anchor multiple. -/
theorem modular_exponentProduct (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) (a : p.Space μ) {h : ↥(Icc K.lower K.upper) → ℝ} (hh : Measurable h) :
    Nakano.Analysis.modular μ p (fun ω => a.1 ω * h (exponentCoordinate K p hpK ω)) =
      Nakano.Analysis.modular (anchorExponentDistribution K p hpK a) (intervalCoordinateExponent K) h := by
  let π := exponentCoordinate K p hpK
  let q := intervalCoordinateExponent K
  have hπ := measurable_exponentCoordinate K p hpK
  change Nakano.Analysis.modular μ p ((a.1 : Ω → ℝ) * (h ∘ π)) = _
  rw [modular_mul_anchor a (hh.comp hπ)]
  exact (lintegral_map (variablePower_measurable q.measurable_toFun hh q.one_le) hπ).symm

/-- Any exponent factor representing a Nakano vector has that vector's finite modular. -/
theorem modular_exponentFactor_eq (K : WeightedDefect.ExponentInterval) (p : Exponent Ω)
    (hpK : K.Contains p) (a f : p.Space μ) {h : ↥(Icc K.lower K.upper) → ℝ} (hh : Measurable h)
    (hf : (f.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * h (exponentCoordinate K p hpK ω)) :
    Nakano.Analysis.modular (anchorExponentDistribution K p hpK a) (intervalCoordinateExponent K) h =
      p.modular μ f.1 := by
  rw [← modular_exponentProduct K p hpK a hh]
  exact (modular_congr_ae (ae_eq_rfl : (p : Ω → ℝ) =ᵐ[μ] p) hf).symm

/-- On the anchor weight the self-ratios and the support event are constant,
so the conditioning algebra is generated modulo null sets by the exponent. -/
theorem conditioningWithNullSets_anchorConditioning_self_eq_exponent {ι : Type*}
    (a : p.Space μ) (ha : 0 ≤ a) (b : ι → Ω → ℝ) (hb : ∀ i, b i = (a.1 : Ω → ℝ)) :
    conditioningWithNullSets (anchorConditioning a.1 p b) (anchorMeasure μ p a.1) =
      conditioningWithNullSets ((borel ℝ).comap (p : Ω → ℝ)) (anchorMeasure μ p a.1) := by
  let ν := anchorMeasure μ p a.1
  let e : Set Ω := {ω | 0 < a.1 ω}
  have hpos := ae_anchorWeight_pos a ha
  have hsupport : e =ᵐ[ν] (univ : Set Ω) :=
    hpos.mono fun ω hω => propext (iff_true_intro hω)
  have hExp : e.indicator (p : Ω → ℝ) =ᵐ[ν] p :=
    hpos.mono fun ω hω => indicator_of_mem (show ω ∈ e from hω) _
  have hratio (i : ι) : (fun ω => b i ω / a.1 ω) =ᵐ[ν] fun _ => (1 : ℝ) := by
    rw [hb i]
    exact hpos.mono fun _ hω => div_self hω.ne'
  apply le_antisymm <;> apply conditioningWithNullSets_le_of_le
  · exact anchorConditioning_le_iff.mpr ⟨⟨univ, MeasurableSet.univ, hsupport⟩,
      measurable_conditioningWithNullSets_of_ae_eq (comap_measurable (p : Ω → ℝ)) hExp,
      fun i => measurable_conditioningWithNullSets_of_ae_eq measurable_const (hratio i)⟩
  · exact (measurable_iff_comap_le).mp
      (measurable_conditioningWithNullSets_of_ae_eq (measurable_anchorExponent a.1 p b) hExp.symm)

/-- The singleton family names the anchor in the ball in which it is given. -/
def singletonVectorParameters {r : BallRadius} (a : ClosedBall (p.Space μ) r)
    (s : BallRadius) : Set (ClosedBall (p.Space μ) s) :=
  {x | (⟨s, x⟩ : Σ k, ClosedBall (p.Space μ) k) = ⟨r, a⟩}

set_option quotPrecheck false in
local notation "vectors(" A ")" => (fun i : Σ r, A r => i.2.1.1)

private theorem range_singletonVectorParameters {r : BallRadius} (a : ClosedBall (p.Space μ) r) :
    range vectors(singletonVectorParameters a) = {a.1} := by
  ext x
  constructor
  · rintro ⟨⟨s, y, hy⟩, rfl⟩
    exact mem_singleton_iff.mpr (congrArg (fun i : Σ k, ClosedBall (p.Space μ) k => i.2.1) hy)
  · intro hx
    have he : x = a.1 := mem_singleton_iff.mp hx
    subst x
    exact ⟨⟨r, a, rfl⟩, rfl⟩

private theorem conditioningWithNullSets_singletonVectorParameters_eq_exponent
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) :
    let b := vectors(singletonVectorParameters a)
    conditioningWithNullSets (anchorConditioning a.1.1 p (fun i ω => (b i).1 ω))
      (anchorMeasure μ p a.1.1) =
      conditioningWithNullSets ((borel ℝ).comap (p : Ω → ℝ)) (anchorMeasure μ p a.1.1) := by
  intro b
  apply conditioningWithNullSets_anchorConditioning_self_eq_exponent a.1 ha
  intro i
  have h : b i = a.1 := by
    have hi : b i ∈ range vectors(singletonVectorParameters a) := mem_range_self i
    rwa [range_singletonVectorParameters, mem_singleton_iff] at hi
  exact congrArg (fun f : p.Space μ => (f.1 : Ω → ℝ)) h

variable {parameters : LanguageParameters} (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp

private theorem countable_liftedSingletonVectorNames {r : BallRadius} (a : ClosedBall (p.Space μ) r) :
    Countable (Σ s, LiftedSubsetNames Model (singletonVectorParameters a) s) := by
  let send : Unit → Σ s, LiftedSubsetNames Model (singletonVectorParameters a) s :=
    fun _ => ⟨r, ULift.up ⟨a, rfl⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨s, ⟨⟨x, hx⟩⟩⟩
    change (⟨s, x⟩ : Σ k, ClosedBall (p.Space μ) k) = ⟨r, a⟩ at hx
    cases hx
    exact ⟨(), rfl⟩
  exact hsurj.countable

set_option maxHeartbeats 1200000 in
/-- Over a single nonnegative parameter, the definable vectors are exactly
its multiples by measurable functions of the exponent. -/
theorem mem_definableClosure_singletonVector_iff_exponentProduct
    {K : WeightedDefect.ExponentInterval} (localization : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hpK : K.Contains p)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Model).toPrestructure κ)
    (hhom : IsStronglyHomogeneous Model κ) (hcountable : Cardinal.aleph0 < κ)
    {r s : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1)
    (f : ClosedBall (p.Space μ) s) :
    f ∈ definableClosure Model (singletonVectorParameters a) s ↔
      ∃ h : ↥(Icc K.lower K.upper) → ℝ, Measurable h ∧
        ((f.1.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1.1 ω * h (exponentCoordinate K p hpK ω)) := by
  let A := singletonVectorParameters a
  let b := vectors(A)
  let π := exponentCoordinate K p hpK
  let ν := anchorMeasure μ p a.1.1
  have hconditioning := conditioningWithNullSets_singletonVectorParameters_eq_exponent a ha
  change conditioningWithNullSets (anchorConditioning a.1.1 p (fun i ω => (b i).1 ω)) ν =
    conditioningWithNullSets ((borel ℝ).comap (p : Ω → ℝ)) ν at hconditioning
  constructor
  · intro hf
    have hband := mem_parameterBand_of_mem_definableClosure_of_strictLocalization
      hp localization hμ hpK hessential hqe A hf
    change f.1 ∈ latticeDisjointComplement (latticeDisjointComplement
      (ClosedBanachSublattice.generated (range vectors(singletonVectorParameters a)) : Set (p.Space μ))) at hband
    rw [latticeDisjointComplement_generated, range_singletonVectorParameters] at hband
    have hratio := measurable_ratio_of_mem_definableClosure_conditioningWithNullSets
      hp localization hμ hpK hessential hqe A a.1 ha hf
    change Measurable[conditioningWithNullSets (anchorConditioning a.1.1 p (fun i ω => (b i).1 ω)) ν]
      (fun ω => f.1.1 ω / a.1.1 ω) at hratio
    rw [hconditioning] at hratio
    obtain ⟨g, hg, hge⟩ := exists_measurable_eq_ae_of_conditioningWithNullSets hratio
    obtain ⟨h, hh, hcomp⟩ := hg.exists_eq_measurable_comp
    let k : ↥(Icc K.lower K.upper) → ℝ := h ∘ Subtype.val
    refine ⟨k, hh.comp measurable_subtype_coe, ?_⟩
    have hr : (fun ω => f.1.1 ω / a.1.1 ω) =ᵐ[ν] fun ω => k (π ω) := by
      rw [hcomp] at hge
      exact hge.symm
    have hweighted := (ae_withDensity_iff
      (variablePower_measurable p.measurable_toFun a.1.1.measurable p.one_le)).mp hr
    have hv := mem_principalBand_iff_ae_vanishes.mp (show f.1 ∈ principalBand a.1 from hband)
    filter_upwards [hweighted, hv] with ω hω hvω
    change f.1.1 ω = a.1.1 ω * k (π ω)
    by_cases hzero : a.1.1 ω = 0
    · rw [hvω hzero, hzero, zero_mul]
    · have hpos : 0 < variablePower p a.1.1 ω :=
        ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hzero)) (p.nonneg ω)
      simpa only [mul_comm] using (div_eq_iff hzero).mp (hω hpos.ne')
  · rintro ⟨h, hh, hprod⟩
    have hband : f.1 ∈ principalBand a.1 := mem_principalBand_iff_ae_vanishes.mpr (by
      filter_upwards [hprod] with ω hω hz
      rw [hω, hz, zero_mul])
    have hπ : Measurable[(borel ℝ).comap (p : Ω → ℝ)] π :=
      (comap_measurable (p : Ω → ℝ)).subtype_mk
    have hmeas : Measurable[conditioningWithNullSets (anchorConditioning a.1.1 p (fun i ω => (b i).1 ω)) ν]
        (h ∘ π) := by
      rw [hconditioning]
      exact (hh.comp hπ).mono (le_conditioningWithNullSets _ _) le_rfl
    obtain ⟨g, hg, hge⟩ := exists_measurable_eq_ae_of_conditioningWithNullSets hmeas
    have hr : (h ∘ π) =ᵐ[ν] fun ω => f.1.1 ω / a.1.1 ω := by
      have hAC := withDensity_absolutelyContinuous μ (variablePower p a.1.1)
      filter_upwards [hAC.ae_eq hprod, ae_anchorWeight_pos a.1 ha] with ω hω hpos
      change h (π ω) = f.1.1 ω / a.1.1 ω
      rw [hω, mul_div_cancel_left₀ _ hpos.ne']
    have hlim := (mem_closure_boundedAnchorMultiples_iff
      (anchorConditioning_le_ambient a.1.1.measurable p.measurable_toFun (fun i => (b i).1.measurable))
      (ae_nonneg_of_nakano_nonneg ha)).mpr ⟨hband, g, hg, hge.trans hr⟩
    have haA : a.1 ∈ ClosedBanachSublattice.generated (range b) :=
      ClosedBanachSublattice.subset_generated _ ⟨⟨r, a, rfl⟩, rfl⟩
    have hsmall := (Cardinal.mk_le_aleph0_iff.mpr (countable_liftedSingletonVectorNames hp a)).trans_lt hcountable
    apply mem_definableClosure_of_mem_closure_projectiveSpan hp hsat hhom hcountable.le A hsmall
    refine closure_mono ?_ hlim
    exact fun y hy => Submodule.subset_span (show y ∈ boundedProjectiveMultiples b from ⟨a.1, ha, haA, hy⟩)

end

end ConditionalKernelsNondividing
