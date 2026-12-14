import ConditionalKernelsNondividing.SourcePositiveGenerator
import ConditionalKernelsNondividing.ConditioningTransport
import ConditionalKernelsNondividing.ProjectiveDefinableMultiples
import ConditionalKernelsNondividing.IsomorphismInvariantExtensions

/-! Conditional probabilities have actual definable vector representatives
in their original elementary source model. Saturation is constructed only
in an auxiliary target and definability of the known source point reflects. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory Nakano.Analysis
  Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance sourceKernelCoefficientsRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance sourceKernelCoefficientsFiniteAnchorWeight (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

private theorem mem_boundedAnchorMultiples_of_probability_ratio
    {a f : p.Space μ} (hf0 : 0 ≤ f) (hfa : f ≤ a)
    {m : MeasurableSpace Ω} {g : Ω → ℝ} (hg : Measurable[m] g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hratio : (fun x => f.1 x / a.1 x) =ᵐ[anchorMeasure μ p a.1] g) :
    f ∈ @boundedAnchorMultiples Ω mΩ p μ a m := by
  letI : MeasurableSpace Ω := mΩ
  refine ⟨g, hg, ⟨1, fun x => by rw [abs_of_nonneg (hg0 x)]; exact hg1 x⟩, ?_⟩
  have h := (ae_withDensity_iff
    (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mp hratio
  have hfa' := AEEqFun.coeFn_le.mpr (show f.1 ≤ a.1 from hfa)
  filter_upwards [h, hfa', ae_nonneg_of_nakano_nonneg hf0] with x hx hfax hfx
  by_cases hax : a.1 x = 0
  · have hzero : f.1 x = 0 := le_antisymm (hax ▸ hfax) hfx
    simp only [hzero, hax, zero_mul]
  · have hd : variablePower p a.1 x ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (abs_pos.mpr hax)) (p.nonneg x)).ne'
    exact ((div_eq_iff hax).mp (hx hd)).trans (mul_comm _ _)

variable {parameters : LanguageParameters} (hp : parameters.Compatible p)

local notation "M" => standardNakanoStructure parameters p μ hp

/-- An actual source vector between zero and a definable anchor, whose
normalized ratio is a conditional probability over the source base, is
definable over that base. No source monster or smallness premise is needed. -/
theorem mem_definableClosure_of_conditionalKernel_coefficient_of_source_model
    (K : WeightedDefect.ExponentInterval)
    (hM : Theory.Models (Axioms2.theory parameters K) (M).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (A : ∀ r, Set ((M).Carrier r)) {r t : BallRadius}
    (a : (M).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure M A r)
    (f : (M).Carrier t) (hf0 : 0 ≤ f.1) (hfa : f.1 ≤ a.1)
    {n : ℕ} (u : Fin n → p.Space μ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (hf : (fun x => f.1.1 x / a.1.1 x) =ᵐ[anchorMeasure μ p a.1.1]
      fun x => (conditionalKernel (anchorConditioning a.1.1 p
        (fun i : Σ k, A k => i.2.1.1.1)) (anchorMeasure μ p a.1.1)
          (anchoredRatios a.1 u) x s).toReal) :
    f ∈ definableClosure M A t := by
  let B := fun k => A k ∪ singletonVectorParameters a k
  let κ : Cardinal.{v} := Order.succ
    (Cardinal.aleph0 ⊔ Cardinal.mk (Σ k, LiftedSubsetNames M B k))
  have hκ : Cardinal.aleph0 < κ := lt_of_le_of_lt le_sup_left (Order.lt_succ _)
  have hB : Cardinal.mk (Σ k, LiftedSubsetNames M B k) < κ :=
    lt_of_le_of_lt le_sup_right (Order.lt_succ _)
  obtain ⟨Y, mY, ν, q, D, hq, _, _, _, e, hsat, hhom⟩ :=
    exists_elementaryEmbedding_into_homogeneous_nakano (M).toPrestructure hM hbound κ hκ
  letI := mY
  let N := standardNakanoStructure parameters q ν hq
  let C := e.parameterImage B
  let b : (Σ k, A k) → p.Space μ := fun i => i.2.1.1
  let c : (Σ k, C k) → q.Space ν := fun i => i.2.1.1
  let J := latticeIsometryOfStandardNakanoEmbedding
    (p := p) (q := q) (μ := μ) (ν := ν) e.toEmbedding
  have hmod : ∀ g, q.modular ν (J g).1 = p.modular μ g.1 :=
    modular_latticeIsometryOfStandardNakanoEmbedding e.toEmbedding
  have hJa : J a.1 = (e r a).1 := latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding r a
  have hJf : J f.1 = (e t f).1 := latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding t f
  have hJa0 : 0 ≤ J a.1 := nakanoIsometry_map_nonneg ha
  have hJf0 : 0 ≤ J f.1 := nakanoIsometry_map_nonneg hf0
  have hJfa : J f.1 ≤ J a.1 := J.toLatticeLinearMap.monotone hfa
  have hcoeff := conditionalKernel_coefficient_transport_of_ae J a.1 ha hmod b u hs f.1 hf0 hf
  let T := anchorConditioning (J a.1).1 q (fun i x => (J (b i)).1 x)
  letI : MeasurableSpace Y := mY
  let law := conditionalKernel T (anchorMeasure ν q (J a.1).1) (anchoredRatios (J a.1) (J ∘ u))
  have hle : T ≤ anchorConditioning (J a.1).1 q (fun i x => (c i).1 x) := by
    let j : (Σ k, A k) → Σ k, C k :=
      fun i => ⟨i.1, ⟨e i.1 i.2.1, ⟨i.2.1, Or.inl i.2.2, rfl⟩⟩⟩
    apply anchorConditioning_le_of_family j
    intro i
    exact congrArg (fun v : q.Space ν => (v.1 : Y → ℝ))
      (latticeIsometryOfStandardNakanoEmbedding_apply_ball e.toEmbedding i.1 i.2.1)
  have hmeas : Measurable[anchorConditioning (J a.1).1 q (fun i x => (c i).1 x)]
      (fun x => (law x s).toReal) :=
    (ENNReal.measurable_toReal.comp (law.measurable_coe hs)).mono hle le_rfl
  have hbounded : J f.1 ∈ boundedAnchorMultiples (J a.1)
      (anchorConditioning (J a.1).1 q (fun i x => (c i).1 x)) := by
    apply mem_boundedAnchorMultiples_of_probability_ratio hJf0 hJfa hmeas
      (fun _ => ENNReal.toReal_nonneg) _ hcoeff
    intro x
    have hprob : law x s ≤ 1 := (measure_mono (subset_univ s)).trans_eq (measure_univ : law x univ = 1)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hprob
  have hanchor : J a.1 ∈ ClosedBanachSublattice.generated (range c) := by
    apply ClosedBanachSublattice.subset_generated
    exact ⟨⟨r, ⟨e r a, ⟨a, Or.inr rfl, rfl⟩⟩⟩, hJa.symm⟩
  have hprojective : (e t f).1 ∈ boundedProjectiveMultiples c :=
    hJf ▸ ⟨J a.1, hJa0, hanchor, hbounded⟩
  have hsmall : Cardinal.mk (Σ k, LiftedSubsetNames N C k) < κ :=
    (e.cardinal_liftedNames_parameterImage_le B).trans_lt hB
  have hdef : e t f ∈ definableClosure N C t :=
    mem_definableClosure_of_mem_closure_projectiveSpan hq hsat hhom hκ.le C hsmall
      (subset_closure (Submodule.subset_span hprojective))
  have hsource : f ∈ definableClosure M B t := e.mem_definableClosure_of_map_mem B t f hdef
  apply definableClosure_mono_of_subset_definableClosure M _ t hsource
  intro k x hx
  rcases hx with hx | hx
  · exact subset_definableClosure M A k hx
  · cases hx
    exact haA

/-- Every Borel conditional probability over a source base is represented
by a vector definable over that base, in the same ball as its anchor.
The source may be unsaturated, and the conditioning algebra is arbitrary. -/
theorem exists_definable_conditionalKernel_coefficient_of_source_model
    (K : WeightedDefect.ExponentInterval)
    (hM : Theory.Models (Axioms2.theory parameters K) (M).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (A : ∀ r, Set ((M).Carrier r)) {r : BallRadius}
    (a : (M).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure M A r)
    {n : ℕ} (u : Fin n → p.Space μ) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    ∃ f : (M).Carrier r, 0 ≤ f.1 ∧ f.1 ≤ a.1 ∧ f ∈ definableClosure M A r ∧
      ((fun x => f.1.1 x / a.1.1 x) =ᵐ[anchorMeasure μ p a.1.1]
        fun x => (conditionalKernel (anchorConditioning a.1.1 p
          (fun i : Σ k, A k => i.2.1.1.1)) (anchorMeasure μ p a.1.1)
            (anchoredRatios a.1 u) x s).toReal) := by
  let b : (Σ k, A k) → p.Space μ := fun i => i.2.1.1
  obtain ⟨v, hv0, hva, hv, _⟩ := exists_conditionalKernel_coefficient_transport
    (LatticeLinearIsometry.id : LatticeLinearIsometry (p.Space μ) (p.Space μ))
    a.1 ha (fun _ => rfl) b u hs
  have hvnorm : ‖v‖ ≤ ‖a.1‖ := norm_le_norm_of_abs_le_abs (by
    rw [abs_of_nonneg hv0, abs_of_nonneg ha]
    exact hva)
  let f : (M).Carrier r := ⟨v, hvnorm.trans a.property⟩
  exact ⟨f, hv0, hva,
    mem_definableClosure_of_conditionalKernel_coefficient_of_source_model
      hp K hM hbound A a ha haA f hv0 hva u hs hv, hv⟩

end

end ConditionalKernelsNondividing
