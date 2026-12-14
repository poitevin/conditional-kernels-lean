import ConditionalKernelsNondividing.PositiveGenerator

/-! The lattice isometry from the exponent distribution onto a singleton's definable vectors. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

set_option quotPrecheck false in
local notation "ν(" a ")" => anchorMeasure μ p (a : p.Space μ).1
local notation "Weighted(" a ")" => p.Space ν(a)

private def anchorRatioBandEquiv (a : p.Space μ) :
    (anchorComplementLinear a).ker ≃ₗ[ℝ] Weighted(a) :=
  LinearEquiv.ofBijective ((anchorRatioLinear a).domRestrict (anchorComplementLinear a).ker) (by
    constructor
    · intro f g hfg
      apply Subtype.ext
      have hf := (anchorComplementLinear_eq_zero_iff a f.1).mp f.2
      have hg := (anchorComplementLinear_eq_zero_iff a g.1).mp g.2
      exact (existsUnique_mem_principalBand_anchorRatio_eq a (anchorRatioLinear a f.1)).unique
        ⟨hf, rfl⟩ ⟨hg, hfg.symm⟩
    · intro g
      obtain ⟨f, hf, hfg⟩ := exists_mem_principalBand_anchorRatio_eq a g
      exact ⟨⟨f, (anchorComplementLinear_eq_zero_iff a f).mpr hf⟩, hfg⟩)

private def anchorMultiplicationLinear (a : p.Space μ) : Weighted(a) →ₗ[ℝ] p.Space μ :=
  (anchorComplementLinear a).ker.subtype.comp (anchorRatioBandEquiv a).symm.toLinearMap

private theorem anchorMultiplicationLinear_mem (a : p.Space μ) (g : Weighted(a)) :
    anchorMultiplicationLinear a g ∈ principalBand a :=
  (anchorComplementLinear_eq_zero_iff a _).mp ((anchorRatioBandEquiv a).symm g).2

private theorem anchorRatio_anchorMultiplicationLinear (a : p.Space μ) (g : Weighted(a)) :
    anchorRatioLinear a (anchorMultiplicationLinear a g) = g :=
  (anchorRatioBandEquiv a).apply_symm_apply g

/-- Multiplication by a nonnegative anchor is the isometric inverse of
normalization on its principal band. -/
def anchorMultiplicationIsometry (a : p.Space μ) (ha : 0 ≤ a) :
    LatticeLinearIsometry (Weighted(a)) (p.Space μ) where
  toLinearIsometry :=
    { toLinearMap := anchorMultiplicationLinear a
      norm_map' := fun g => by
        have h := norm_anchorRatioLinear_of_mem_principalBand a (anchorMultiplicationLinear a g)
          (anchorMultiplicationLinear_mem a g)
        rw [anchorRatio_anchorMultiplicationLinear] at h
        exact h.symm }
  map_latticeAbs' g := by
    change anchorMultiplicationLinear a |g| = |anchorMultiplicationLinear a g|
    have hband : |anchorMultiplicationLinear a g| ∈ principalBand a :=
      principalBand_solid (by rw [abs_abs]) (anchorMultiplicationLinear_mem a g)
    have hratio : anchorRatioLinear a |anchorMultiplicationLinear a g| = |g| := by
      rw [anchorRatioLinear_abs a _ ha, anchorRatio_anchorMultiplicationLinear]
    exact (existsUnique_mem_principalBand_anchorRatio_eq a |g|).unique
      ⟨anchorMultiplicationLinear_mem a |g|, anchorRatio_anchorMultiplicationLinear a |g|⟩
      ⟨hband, hratio⟩

/-- Multiplication by the anchor preserves the modular from its weighted space. -/
theorem modular_anchorMultiplicationIsometry (a : p.Space μ) (ha : 0 ≤ a) (g : Weighted(a)) :
    p.modular μ (anchorMultiplicationIsometry a ha g).1 = p.modular ν(a) g.1 := by
  have h := modular_anchorRatioLinear_of_mem_principalBand a (anchorMultiplicationLinear a g)
    (anchorMultiplicationLinear_mem a g)
  rw [anchorRatio_anchorMultiplicationLinear] at h
  exact h.symm

/-- Anchor multiplication lands in the original principal band. -/
theorem anchorMultiplicationIsometry_mem (a : p.Space μ) (ha : 0 ≤ a) (g : Weighted(a)) :
    anchorMultiplicationIsometry a ha g ∈ principalBand a :=
  anchorMultiplicationLinear_mem a g

/-- Normalizing an anchor-multiplied weighted vector recovers that vector. -/
theorem anchorRatio_anchorMultiplicationIsometry (a : p.Space μ) (ha : 0 ≤ a)
    (g : Weighted(a)) :
    anchorRatioLinear a (anchorMultiplicationIsometry a ha g) = g :=
  anchorRatio_anchorMultiplicationLinear a g

/-- On the principal band, multiplication also inverts normalization. -/
theorem anchorMultiplication_anchorRatio_of_mem (a : p.Space μ) (ha : 0 ≤ a)
    (f : p.Space μ) (hf : f ∈ principalBand a) :
    anchorMultiplicationIsometry a ha (anchorRatioLinear a f) = f :=
  (existsUnique_mem_principalBand_anchorRatio_eq a (anchorRatioLinear a f)).unique
    ⟨anchorMultiplicationIsometry_mem a ha _, anchorRatio_anchorMultiplicationIsometry a ha _⟩
    ⟨hf, rfl⟩

private theorem ae_eq_anchorProduct_of_ratio_eq
    (a f : p.Space μ) (hf : f ∈ principalBand a) {g : Ω → ℝ}
    (h : (fun ω => f.1 ω / a.1 ω) =ᵐ[ν(a)] g) :
    (f.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * g ω := by
  have hweighted := (ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mp h
  filter_upwards [hweighted, mem_principalBand_iff_ae_vanishes.mp hf] with ω hω hv
  by_cases hz : a.1 ω = 0
  · rw [hv hz, hz, zero_mul]
  · have hpos := ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)) (p.nonneg ω)
    simpa only [mul_comm] using (div_eq_iff hz).mp (hω hpos.ne')

variable (K : WeightedDefect.ExponentInterval) (hpK : K.Contains p)

local notation "qₖ" => intervalCoordinateExponent K
local notation "πₚ" => exponentCoordinate K p hpK
local notation "λ(" a ")" => anchorExponentDistribution K p hpK a
set_option quotPrecheck false in
local notation "DistributionSpace(" a ")" => (qₖ).Space λ(a)

/-- The exponent map is measure preserving for the anchor weight and its pushforward. -/
theorem exponentCoordinate_measurePreserving (a : p.Space μ) :
    MeasurePreserving πₚ ν(a) λ(a) :=
  ⟨measurable_exponentCoordinate K p hpK, rfl⟩

/-- Pullback from the exponent distribution followed by multiplication by the anchor. -/
def exponentGeneratorIsometry (a : p.Space μ) (ha : 0 ≤ a) :
    LatticeLinearIsometry (DistributionSpace(a)) (p.Space μ) :=
  (anchorMultiplicationIsometry a ha).comp
    (pullbackNakano (p := qₖ) (q := p)
      (exponentCoordinate_measurePreserving K hpK a) (Eventually.of_forall fun _ => rfl))

/-- The isometry acts on functions by multiplication by the anchor after exponent pullback. -/
theorem ae_exponentGeneratorIsometry (a : p.Space μ) (ha : 0 ≤ a) (g : DistributionSpace(a)) :
    ((exponentGeneratorIsometry K hpK a ha g).1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1 ω * g.1 (πₚ ω) := by
  let hπ := exponentCoordinate_measurePreserving K hpK a
  let pulled := pullbackNakano (p := qₖ) (q := p) hπ (Eventually.of_forall fun _ => rfl) g
  let f := exponentGeneratorIsometry K hpK a ha g
  have hf : f ∈ principalBand a := anchorMultiplicationLinear_mem a pulled
  have hratio : anchorRatioLinear a f = pulled := anchorRatio_anchorMultiplicationLinear a pulled
  apply ae_eq_anchorProduct_of_ratio_eq a f hf
  have he := (ae_anchorRatioLinear a f).symm
  rw [hratio] at he
  exact he.trans (ae_pullbackNakano (p := qₖ) (q := p) hπ (Eventually.of_forall fun _ => rfl) g)

theorem modular_exponentGeneratorIsometry (a : p.Space μ) (ha : 0 ≤ a) (g : DistributionSpace(a)) :
    p.modular μ (exponentGeneratorIsometry K hpK a ha g).1 = (qₖ).modular λ(a) g.1 :=
  (modular_anchorMultiplicationIsometry a ha _).trans
    (modular_pullbackNakano (p := qₖ) (q := p) (exponentCoordinate_measurePreserving K hpK a)
      (Eventually.of_forall fun _ => rfl) g)

variable {parameters : LanguageParameters} (hp : parameters.Compatible p)

local notation "Model" => standardNakanoStructure parameters p μ hp

set_option maxHeartbeats 1000000 in
/-- The range of the modular-preserving lattice isometry is exactly the
definable closure of the named anchor, in every ball sort. -/
theorem mem_definableClosure_singletonVector_iff_mem_exponentGeneratorRange
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    {κ : Cardinal.{v}} (hsat : IsSaturated (Model).toPrestructure κ)
    (hhom : IsStronglyHomogeneous Model κ) (hcountable : Cardinal.aleph0 < κ)
    {r s : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) (f : ClosedBall (p.Space μ) s) :
    f ∈ definableClosure Model (singletonVectorParameters a) s ↔
      f.1 ∈ range (exponentGeneratorIsometry K hpK a.1 ha) := by
  let J := exponentGeneratorIsometry K hpK a.1 ha
  let hπ := exponentCoordinate_measurePreserving K hpK a.1
  have hfactor := mem_definableClosure_singletonVector_iff_exponentProduct hp
    localization hμ hpK hessential hqe hsat hhom hcountable a ha f
  constructor
  · intro hf
    obtain ⟨g, hg, hfg⟩ := hfactor.mp hf
    let z : DistributionSpace(a.1) := ⟨AEEqFun.mk g hg.aestronglyMeasurable, by
      change (qₖ).modular λ(a.1) (AEEqFun.mk g hg.aestronglyMeasurable) < ∞
      rw [(qₖ).modular_mk, modular_exponentFactor_eq K p hpK a.1 f.1 hg hfg]
      exact f.1.property⟩
    refine ⟨z, Subtype.ext (AEEqFun.ext ?_)⟩
    have hgz : (fun ω => z.1 (πₚ ω)) =ᵐ[ν(a.1)] fun ω => g (πₚ ω) :=
      (AEEqFun.coeFn_mk g hg.aestronglyMeasurable).comp_tendsto hπ.quasiMeasurePreserving.tendsto_ae
    have hweighted := (ae_withDensity_iff
      (variablePower_measurable p.measurable_toFun a.1.1.measurable p.one_le)).mp hgz
    filter_upwards [ae_exponentGeneratorIsometry K hpK a.1 ha z, hfg, hweighted] with ω hJ hfω hω
    change (J z).1 ω = f.1.1 ω
    rw [hJ, hfω]
    by_cases hz : a.1.1 ω = 0
    · simp [hz]
    · have hpos := ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)) (p.nonneg ω)
      rw [hω hpos.ne']
  · rintro ⟨g, hg⟩
    have he : (f.1.1 : Ω → ℝ) =ᵐ[μ] fun ω => a.1.1 ω * g.1 (πₚ ω) := by
      rw [← hg]
      exact ae_exponentGeneratorIsometry K hpK a.1 ha g
    exact hfactor.mpr ⟨g.1, g.1.measurable, he⟩

end

end ConditionalKernelsNondividing
