import ConditionalKernelsNondividing.PositiveGeneratorIsometry
import Mathlib.MeasureTheory.Measure.Support

/-! Elementary submodels arising from a single nonnegative generator. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe u v w x y

section EmbeddingRange

variable {L : Signature.{u, v, w}}
  {M : Structure.{u, v, w, x} L} {N : Structure.{u, v, w, y} L}

private def embeddingRangeSubstructure (e : Embedding M.toPrestructure N.toPrestructure) :
    Substructure N.toPrestructure where
  carrier := fun s => range (e s)
  carrier_nonempty := fun s => ⟨e s (Classical.choice (M.carrierNonempty s)), mem_range_self _⟩
  function_mem := by
    intro k domain codomain symbol args
    choose a ha using fun i => (args i).2
    refine ⟨M.functionInterpretation symbol a, ?_⟩
    change e codomain (M.functionInterpretation symbol a) =
      N.functionInterpretation symbol (fun i => (args i).1)
    rw [e.map_function]
    exact congrArg (N.functionInterpretation symbol) (funext ha)

private def embeddingRangeIsomorphism (e : Embedding M.toPrestructure N.toPrestructure) :
    Isomorphism M.toPrestructure (embeddingRangeSubstructure e).toPrestructure where
  toEmbedding :=
    { toFun := fun s x => ⟨e s x, mem_range_self x⟩
      isometry := fun s x y => e.isometry s x y
      map_function := fun symbol a => Subtype.ext (e.map_function symbol a)
      map_predicate := fun symbol a => e.map_predicate symbol a }
  bijective := fun s => by
    constructor
    · intro x y hxy
      apply M.eq_of_nndist_eq_zero
      have hmap : e s x = e s y := congrArg Subtype.val hxy
      have h := (e.isometry s).nndist_eq x y
      rw [hmap, nndist_self] at h
      exact h.symm
    · rintro ⟨y, ⟨x, rfl⟩⟩
      exact ⟨x, rfl⟩

end EmbeddingRange

variable {Ω : Type v} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters}
  (K : WeightedDefect.ExponentInterval) (hpK : K.Contains p)

/-- The identity exponent has full essential range exactly when its measure
has full support in the interval topology. -/
theorem intervalCoordinateExponent_hasEssentialRange_iff_support_eq_univ
    (ρ : Measure ↥(Icc K.lower K.upper)) :
    (intervalCoordinateExponent K).HasEssentialRange ρ (Icc K.lower K.upper) ↔
      ρ.support = univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h t
    exact Metric.nhds_basis_ball.mem_measureSupport.mpr (fun ε hε => h t.1 t.2 ε hε)
  · intro h t ht ε hε
    exact (Metric.nhds_basis_ball.mem_measureSupport.mp (h ⟨t, ht⟩)) ε hε

variable (hp : parameters.Compatible p)
  (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))

local notation "Model" => standardNakanoStructure parameters p μ hp
local notation "M₀" => Structure.toPrestructure Model
local notation "qₖ" => intervalCoordinateExponent K
local notation "λ(" a ")" => anchorExponentDistribution K p hpK a
local notation "DistributionModel(" a ")" =>
  standardNakanoStructure parameters qₖ λ(a) hbound

/-- The embedding of the weighted exponent model induced by the generator's isometry. -/
def exponentGeneratorEmbedding (a : p.Space μ) (ha : 0 ≤ a) :
    Embedding (Structure.toPrestructure DistributionModel(a)) M₀ :=
  standardNakanoEmbedding (p := qₖ) (q := p) hbound hp
    (exponentGeneratorIsometry K hpK a ha) (modular_exponentGeneratorIsometry K hpK a ha)

/-- The induced substructure on the range of the exponent model. -/
def exponentGeneratorSubstructure (a : p.Space μ) (ha : 0 ≤ a) : Substructure M₀ :=
  embeddingRangeSubstructure (exponentGeneratorEmbedding K hpK hp hbound a ha)

/-- In a model with uniform quantifier elimination, the range is elementary
exactly when the weighted exponent presentation models the same theory. -/
theorem exponentGeneratorSubstructure_isElementary_iff_models
    (hM : Theory.Models (Axioms2.theory parameters K) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    (a : p.Space μ) (ha : 0 ≤ a) :
    (exponentGeneratorSubstructure K hpK hp hbound a ha).IsElementary ↔
      Theory.Models (Axioms2.theory parameters K) (Structure.toPrestructure DistributionModel(a)) := by
  let R := exponentGeneratorSubstructure K hpK hp hbound a ha
  let e := embeddingRangeIsomorphism (exponentGeneratorEmbedding K hpK hp hbound a ha)
  have hmodels : Theory.Models (Axioms2.theory parameters K) (Structure.toPrestructure DistributionModel(a)) ↔
      Theory.Models (Axioms2.theory parameters K) R.toPrestructure :=
    (ElementaryEmbedding.ofIsomorphism e).models_iff _
  constructor
  · intro hR
    exact hmodels.mpr (((R.elementaryEmbedding hR).models_iff _).mpr hM)
  · intro hD
    exact hqe.isElementary (hmodels.mp hD) hM R.inclusion

/-- An atomless weighted exponent distribution with full support produces
an elementary submodel of the given model. -/
theorem exponentGeneratorSubstructure_isElementary_of_atomless_fullSupport
    (hM : Theory.Models (Axioms2.theory parameters K) M₀)
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    (a : p.Space μ) (ha : 0 ≤ a) (hatomless : IsAtomlessMeasure λ(a))
    (hfull : (λ(a)).support = univ) :
    (exponentGeneratorSubstructure K hpK hp hbound a ha).IsElementary := by
  apply (exponentGeneratorSubstructure_isElementary_iff_models K hpK hp hbound hM hqe a ha).mpr
  exact Axioms2.finite_standard_models parameters K qₖ λ(a) hatomless hbound ⟨le_rfl, le_rfl⟩
    ((intervalCoordinateExponent_hasEssentialRange_iff_support_eq_univ K _).mpr hfull)

/-- Under the definability hypotheses the induced substructure has, sort
by sort, the carrier of the original anchor's definable closure. -/
theorem exponentGeneratorSubstructure_carrier_eq_definableClosure
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) (s : BallRadius) :
    (exponentGeneratorSubstructure K hpK hp hbound a.1 ha).carrier s =
      definableClosure Model (singletonVectorParameters a) s := by
  let J := exponentGeneratorIsometry K hpK a.1 ha
  let emb := exponentGeneratorEmbedding K hpK hp hbound a.1 ha
  ext x
  change x ∈ range (emb s) ↔ x ∈ definableClosure Model (singletonVectorParameters a) s
  have hf := mem_definableClosure_singletonVector_iff_mem_exponentGeneratorRange K hpK hp
    localization hμ hessential hqe hsat hhom hcountable a ha x
  constructor
  · rintro ⟨y, rfl⟩
    exact hf.mpr ⟨y.1, rfl⟩
  · intro h
    obtain ⟨y, hy⟩ := hf.mp h
    have hnorm : ‖y‖ ≤ (s : ℕ) := by
      change J y = x.1 at hy
      rw [← J.norm_map, hy]
      exact x.2
    exact ⟨⟨y, hnorm⟩, Subtype.ext hy⟩

/-- The elementary range candidate contains its generator in the original ball sort. -/
theorem mem_exponentGeneratorSubstructure
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1) :
    a ∈ (exponentGeneratorSubstructure K hpK hp hbound a.1 ha).carrier r := by
  rw [exponentGeneratorSubstructure_carrier_eq_definableClosure K hpK hp hbound localization hμ
    hessential hqe hsat hhom hcountable a ha]
  exact subset_definableClosure Model (singletonVectorParameters a) r rfl

/-- Every complete elementary submodel containing the generator also
contains the exponent-model range, under the singleton definability hypotheses. -/
theorem exponentGeneratorSubstructure_included_of_mem_elementarySubmodel
    (localization : Axioms2.StrictLocalization μ) (hμ : IsAtomlessMeasure μ)
    (hessential : p.HasEssentialRange μ (Icc K.lower K.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters K))
    {κ : Cardinal.{v}} (hsat : IsSaturated M₀ κ) (hhom : IsStronglyHomogeneous Model κ)
    (hcountable : Cardinal.aleph0 < κ)
    {r : BallRadius} (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1)
    (D : Substructure M₀) (hD : D.IsElementary)
    [∀ s, CompleteSpace (D.toPrestructure.Carrier s)] (haD : a ∈ D.carrier r) :
    Substructure.Included (exponentGeneratorSubstructure K hpK hp hbound a.1 ha) D := by
  let T : Structure (nakanoSignature parameters) := D.toStructure
  let emb : ElementaryEmbedding T.toPrestructure M₀ := D.elementaryEmbedding hD
  have hsubset (s : BallRadius) : singletonVectorParameters a s ⊆
      emb.parameterImage (fun _ => univ : ∀ k, Set (T.Carrier k)) s := by
    intro x hx
    change (⟨s, x⟩ : Σ k, ClosedBall (p.Space μ) k) = ⟨r, a⟩ at hx
    cases hx
    exact ⟨⟨a, haD⟩, mem_univ _, rfl⟩
  intro s x hx
  rw [exponentGeneratorSubstructure_carrier_eq_definableClosure K hpK hp hbound localization hμ
    hessential hqe hsat hhom hcountable a ha] at hx
  have hd := definableClosure_mono Model hsubset s hx
  letI : CompleteSpace (T.Carrier s) := inferInstanceAs (CompleteSpace (D.toPrestructure.Carrier s))
  obtain ⟨y, rfl⟩ := ElementaryEmbedding.definableClosure_parameterImage_univ_subset_range
    (M := T) (N := Model) emb s hd
  exact y.2

end

end ConditionalKernelsNondividing
