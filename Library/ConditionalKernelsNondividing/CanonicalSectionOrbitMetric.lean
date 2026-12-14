import ConditionalKernelsNondividing.StableSectionAutomorphisms
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! The uniform section metric is the metric of actual canonical parameters.

Restriction of continuous functions to a dense family preserves uniform
distance. Applying this to realized types identifies the stable-section
metric with the predicate metric in the completed canonical-parameter sorts.
-/

namespace ContinuousLogic

open Set
open scoped BoundedContinuousFunction UniformConvergence

noncomputable section

universe u v w x

/-- Restricting bounded continuous functions to a dense family preserves
their uniform distance. The target is bounded so arbitrary functions on the
dense family carry the uniform metric. -/
theorem dist_eq_uniformRestriction_of_denseRange
    {A B Z : Type*} [TopologicalSpace A] [MetricSpace Z] [BoundedSpace Z]
    (f g : A →ᵇ Z) (r : B → A) (hr : DenseRange r) :
    dist f g = dist (UniformFun.ofFun (fun b => f (r b)))
      (UniformFun.ofFun (fun b => g (r b))) := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le (f := f) (g := g)
      (C := dist (UniformFun.ofFun (fun b => f (r b)))
        (UniformFun.ofFun (fun b => g (r b)))) dist_nonneg).mpr
    intro a
    exact hr.induction_on a (isClosed_le (f.continuous.dist g.continuous) continuous_const)
      (fun b => (UniformFun.dist_le
        (f := UniformFun.ofFun (fun b => f (r b)))
        (g := UniformFun.ofFun (fun b => g (r b))) dist_nonneg).mp le_rfl b)
  · apply (UniformFun.dist_le (C := dist f g) dist_nonneg).mpr
    intro b
    exact BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (r b)

theorem isometry_uniformRestriction_of_denseRange
    {A B Z : Type*} [TopologicalSpace A] [MetricSpace Z] [BoundedSpace Z]
    (r : B → A) (hr : DenseRange r) :
    Isometry (fun f : A →ᵇ Z => UniformFun.ofFun (fun b => f (r b))) :=
  Isometry.of_dist_eq (fun f g => (dist_eq_uniformRestriction_of_denseRange f g r hr).symm)

/-- Two families with identical pairwise distances are precompact together,
even when their common indexing type has no topology or metric. -/
theorem totallyBounded_range_iff_of_dist_eq
    {I A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : I → A) (g : I → B)
    (hdist : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    TotallyBounded (range f) ↔ TotallyBounded (range g) := by
  letI : PseudoMetricSpace I := PseudoMetricSpace.induced f inferInstance
  have hf : Isometry f := Isometry.of_dist_eq (fun _ _ => rfl)
  have hg : Isometry g := Isometry.of_dist_eq (fun i j => (hdist i j).symm)
  simpa only [image_univ] using
    (totallyBounded_image_iff (s := univ) hf.isUniformInducing).trans
      (totallyBounded_image_iff (s := univ) hg.isUniformInducing).symm

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n}

/-- The stable section distance can be computed on realized parameter tuples. -/
theorem FormulaSchema.dist_stableSection_eq_uniform_sectionValues
    (θ : FormulaSchema Γ) (hstable : HasStableFormulas M) (p r : OverModel M Γ) :
    dist (θ.stableSection hstable p) (θ.stableSection hstable r) =
      dist (UniformFun.ofFun (θ.sectionValue p)) (UniformFun.ofFun (θ.sectionValue r)) := by
  simpa only [FormulaSchema.stableSection_apply, FormulaSchema.stablePairing_realized_right] using
    dist_eq_uniformRestriction_of_denseRange (θ.stableSection hstable p) (θ.stableSection hstable r)
      (realizedType M (fun _ a => a)) (denseRange_realizedType M (fun _ a => a))

namespace CanonicalBaseRepresentation

open CountableDefinableMetricQuotient (mapTuple profileCode)

variable {q : OverModel M Γ} (R : CanonicalBaseRepresentation q)

/-- The represented predicate at an automorphic code is the section of the
actual automorphic type, including its inverse-pullback convention. -/
theorem predicate_mapTuple_eq_sectionValue_smul
    (σ : Isomorphism M M) (θ : FormulaSchema Γ) (b : M.Assignment θ.domain) :
    (R θ).predicates (mapTuple σ.toEmbedding (R θ).code) b =
      θ.sectionValue (σ • q) b := by
  have hb : σ.toEmbedding.mapAssignment ((σ⁻¹).toEmbedding.mapAssignment b) = b := by
    funext i
    exact Isomorphism.apply_inv_apply σ (θ.domain i) (b i)
  have h := CountablePredicateQuotient.predicate_mapTuple
    (R θ).schema (R θ).predicates (R θ).approximates (R θ).approximates
    (ElementaryEmbedding.ofIsomorphism σ) (R θ).code ((σ⁻¹).toEmbedding.mapAssignment b)
  change (R θ).predicates (mapTuple σ.toEmbedding (R θ).code)
    (σ.toEmbedding.mapAssignment ((σ⁻¹).toEmbedding.mapAssignment b)) = _ at h
  rw [hb] at h
  exact h.trans (((R θ).represents _).trans (θ.sectionValue_automorphism_smul σ q b).symm)

/-- The lifted automorphism carries the actual canonical parameter to the
profile represented by the automorphic countable real code. -/
theorem liftAutomorphism_canonicalParameter (σ : Isomorphism M M) (θ : FormulaSchema Γ) :
    R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ) =
      profileCode M (R.distances θ) (mapTuple σ.toEmbedding (R θ).code) := by
  exact (CountableDefinableMetricQuotientFamily.mapAutomorphism_isCodeLift
    R.schema R.distances R.approximates R.distances_isPseudometric σ).2 θ (R θ).code

/-- Distances in the genuine canonical-parameter orbit are exactly the
uniform distances in the corresponding orbit of stable sections. -/
theorem dist_liftAutomorphism_canonicalParameter
    (hstable : HasStableFormulas M) (σ τ : Isomorphism M M) (θ : FormulaSchema Γ) :
    dist (R.liftAutomorphism σ (.inr θ) (R.canonicalParameter θ))
      (R.liftAutomorphism τ (.inr θ) (R.canonicalParameter θ)) =
      dist (θ.stableSection hstable (σ • q)) (θ.stableSection hstable (τ • q)) := by
  rw [R.liftAutomorphism_canonicalParameter, R.liftAutomorphism_canonicalParameter]
  have hδ := R.distances_isPseudometric θ
  have hd := hδ.isometry_profileCode.dist_eq
    (show hδ.Point from mapTuple σ.toEmbedding (R θ).code)
    (show hδ.Point from mapTuple τ.toEmbedding (R θ).code)
  refine hd.trans ?_
  change dist (UniformFun.ofFun ((R θ).predicates (mapTuple σ.toEmbedding (R θ).code)))
    (UniformFun.ofFun ((R θ).predicates (mapTuple τ.toEmbedding (R θ).code))) = _
  rw [θ.dist_stableSection_eq_uniform_sectionValues hstable]
  congr 1 <;> apply congrArg UniformFun.ofFun <;> funext b
  · exact R.predicate_mapTuple_eq_sectionValue_smul σ θ b
  · exact R.predicate_mapTuple_eq_sectionValue_smul τ θ b

/-- Precompactness of the actual lifted canonical-parameter orbit is
equivalent to precompactness of its stable-section orbit. -/
theorem totallyBounded_liftedCanonicalParameter_orbit_iff
    (hstable : HasStableFormulas M) (A : ∀ sort, Set (M.Carrier sort)) (θ : FormulaSchema Γ) :
    TotallyBounded (range (fun σ : Isomorphism.fixingSubgroup A =>
      R.liftAutomorphism σ.val (.inr θ) (R.canonicalParameter θ))) ↔
    TotallyBounded (range (fun σ : Isomorphism.fixingSubgroup A =>
      θ.stableSection hstable (σ.val • q))) :=
  totallyBounded_range_iff_of_dist_eq _ _
    (fun σ τ => R.dist_liftAutomorphism_canonicalParameter hstable σ.val τ.val θ)

/-- A type in an invariant family with precompact sections has a precompact
orbit of each actual canonical parameter under all lifted base automorphisms. -/
theorem totallyBounded_liftedCanonicalParameter_orbit_of_invariant_family
    (hstable : HasStableFormulas M) (A : ∀ sort, Set (M.Carrier sort))
    (K : Set (OverModel M Γ)) (hq : q ∈ K)
    (hinv : ∀ (σ : Isomorphism.fixingSubgroup A) (p : OverModel M Γ),
      p ∈ K → σ.val • p ∈ K)
    (θ : FormulaSchema Γ) (htotal : TotallyBounded (θ.stableSection hstable '' K)) :
    TotallyBounded (range (fun σ : Isomorphism.fixingSubgroup A =>
      R.liftAutomorphism σ.val (.inr θ) (R.canonicalParameter θ))) := by
  apply (R.totallyBounded_liftedCanonicalParameter_orbit_iff hstable A θ).mpr
  apply htotal.subset
  rintro _ ⟨σ, rfl⟩
  exact ⟨σ.val • q, hinv σ q hq, rfl⟩

end CanonicalBaseRepresentation

end CompleteTypeSpace

end

end ContinuousLogic
