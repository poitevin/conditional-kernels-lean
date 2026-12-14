import ConditionalKernelsNondividing.ExponentFactorTransport
import ConditionalKernelsNondividing.SaturatedNakanoPresentation
import ConditionalKernelsNondividing.ScheduledPositiveGenerator
import ConditionalKernelsNondividing.IsomorphismHomogeneity

/-! Exponent-only multiples are definable in the original source model.
A homogeneous canonical extension supplies sufficiency, the measurable
coefficient transports along its embedding, and elementarity reflects back. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

/-- Every scheduled model has an elementary canonical Nakano extension
that is saturated and strongly homogeneous at the requested uncountable cardinal. -/
theorem exists_elementaryEmbedding_into_homogeneous_nakano
    {parameters : LanguageParameters} {K : WeightedDefect.ExponentInterval}
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature parameters))
    (hM : Theory.Models (Axioms2.theory parameters K) M)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (κ : Cardinal.{v}) (hκ : Cardinal.aleph0 < κ) :
    ∃ (Y : Type v) (mY : MeasurableSpace Y) (ν : @Measure Y mY) (q : @Exponent Y mY),
      letI := mY
      ∃ _D : Axioms2.StrictLocalization.{v, v} ν, ∃ hq : parameters.Compatible q,
        IsAtomlessMeasure ν ∧ K.Contains q ∧ q.HasEssentialRange ν (Icc K.lower K.upper) ∧
        ∃ _e : ElementaryEmbedding M (standardNakanoStructure parameters q ν hq).toPrestructure,
          IsSaturated (standardNakanoStructure parameters q ν hq).toPrestructure κ ∧
          IsStronglyHomogeneous (standardNakanoStructure parameters q ν hq) κ := by
  let theory := Axioms2.theory parameters K
  let complete := M.completion
  let initial := M.completionElementaryEmbedding
  have hcomplete : Theory.Models theory complete.toPrestructure := (initial.models_iff theory).mp hM
  let U := HomogeneousChainConstruction.universalDomain complete theory hcomplete κ hκ.le
  let inclusion := HomogeneousChainConstruction.universalDomainEmbedding complete theory hcomplete κ hκ.le
  letI : ∀ r, CompleteSpace (U.model.Carrier r) :=
    U.saturated.completeSpace_carrier (Cardinal.aleph0_lt_iff_aleph_one_le.mp hκ)
  obtain ⟨Y, mY, ν, q, D, hq, hatom, hi, he, ⟨iso⟩⟩ :=
    (Axioms2.models_iff_hasAtomlessNakanoPresentation hbound U.model).mp U.models
  letI := mY
  exact ⟨Y, mY, ν, q, D, hq, hatom, hi, he,
    (ElementaryEmbedding.ofIsomorphism iso).comp (inclusion.comp initial),
    U.saturated.of_isomorphism iso, U.stronglyHomogeneous.of_isomorphism iso⟩

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} (hp : parameters.Compatible p)

local notation "M" => standardNakanoStructure parameters p μ hp

/-- A measurable exponent-only multiple of a nonnegative named vector is
definable in any canonical source model of the scheduled theory. No source
completeness, saturation, homogeneity or supplied QE/stability is assumed. -/
theorem mem_definableClosure_of_exponentProduct_of_source_model
    (K : WeightedDefect.ExponentInterval) (hpK : K.Contains p)
    (hM : Theory.Models (Axioms2.theory parameters K) (M).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    {r s : BallRadius} (a : (M).Carrier r) (ha : 0 ≤ a.1) (f : (M).Carrier s)
    (h : ↥(Icc K.lower K.upper) → ℝ) (hh : Measurable h)
    (hf : (f.1.1 : Ω → ℝ) =ᵐ[μ]
      fun x => a.1.1 x * h (exponentCoordinate K p hpK x)) :
    f ∈ definableClosure M (singletonVectorParameters a) s := by
  let κ : Cardinal.{v} := Order.succ Cardinal.aleph0
  have hκ : Cardinal.aleph0 < κ := Order.lt_succ _
  obtain ⟨Y, mY, ν, q, D, hq, hatom, hqK, hess, e, hsat, hhom⟩ :=
    exists_elementaryEmbedding_into_homogeneous_nakano (M).toPrestructure hM hbound κ hκ
  letI := mY
  let J := latticeIsometryOfStandardNakanoEmbedding
    (p := p) (q := q) (μ := μ) (ν := ν) e.toEmbedding
  have hmod : ∀ g, q.modular ν (J g).1 = p.modular μ g.1 :=
    modular_latticeIsometryOfStandardNakanoEmbedding e.toEmbedding
  have hJa : J a.1 = (e r a).1 := latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding r a
  have hJf : J f.1 = (e s f).1 := latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding s f
  have hnonneg : 0 ≤ (e r a).1 := hJa ▸ nakanoIsometry_map_nonneg (J := J) ha
  have hfactor := ae_intervalExponentFactor_of_modularEmbedding J hmod K hpK hqK a.1 f.1 ha h hh hf
  rw [hJa, hJf] at hfactor
  have htarget := (mem_definableClosure_singletonVector_iff_exponentProduct_of_scheduled
    (p := q) (μ := ν) K hq hbound D hatom hqK hess hsat hhom hκ (e r a) hnonneg (e s f)).mpr
      ⟨h, hh, hfactor⟩
  have himage : e.parameterImage (singletonVectorParameters a) =
      singletonVectorParameters (e r a) := by
    funext t
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      cases hy
      rfl
    · intro hx
      cases hx
      exact ⟨a, rfl, rfl⟩
  apply e.mem_definableClosure_of_map_mem (singletonVectorParameters a) s f
  rw [himage]
  exact htarget

end

end ConditionalKernelsNondividing
