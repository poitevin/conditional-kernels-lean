import ConditionalKernelsNondividing.DefinablePredicateCanonicalParameters
import ConditionalKernelsNondividing.FormulaCanonicalParameterEmbeddings
import ContinuousLogic.Types.DefinableRepresentation

/-! Elementary transport of completed parameters for definable predicates. -/

namespace ContinuousLogic

open Set
open scoped UniformConvergence

noncomputable section

universe u v w x y z t

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  {parameter : ∀ s, Names s → M.Carrier s}

namespace StructureDefinablePredicate

/-- The interpretation of a definable predicate in the uniform metric. -/
def uniformValue (p : StructureDefinablePredicate L Names Γ M parameter) :
    M.Assignment Γ →ᵤ TruthValue := UniformFun.ofFun p.toFun

/-- Canonical extension preserves the uniform distance between definable
predicates over a common family of parameters. -/
theorem dist_uniformValue_extend (p q : StructureDefinablePredicate L Names Γ M parameter)
    (e : ElementaryEmbedding M N) :
    dist (p.extend e).uniformValue (q.extend e).uniformValue = dist p.uniformValue q.uniformValue := by
  apply le_antisymm
  · apply (UniformFun.dist_le dist_nonneg).mpr
    exact p.dist_extend_le q e ((UniformFun.dist_le (f := p.uniformValue) (g := q.uniformValue)
      dist_nonneg).mp le_rfl)
  · apply (UniformFun.dist_le dist_nonneg).mpr
    intro a
    change dist (p a) (q a) ≤ dist (p.extend e).uniformValue (q.extend e).uniformValue
    rw [← p.extend_mapAssignment e a, ← q.extend_mapAssignment e a]
    exact (UniformFun.dist_le (f := (p.extend e).uniformValue) (g := (q.extend e).uniformValue)
      dist_nonneg).mp le_rfl (e.toEmbedding.mapAssignment a)

theorem extend_ofFormula (φ : ParameterizedFormula L Names Γ) (e : ElementaryEmbedding M N) :
    (ofFormula (parameter := parameter) φ).extend e =
      ofFormula (parameter := fun s a => e s (parameter s a)) φ :=
  ((ofFormula (parameter := parameter) φ).extend_unique e _
    (φ.value_map_elementaryEmbedding e parameter)).symm

theorem extend_comp (p : StructureDefinablePredicate L Names Γ M parameter)
    {O : Prestructure.{u, v, w, t} L} (g : ElementaryEmbedding N O) (e : ElementaryEmbedding M N) :
    (p.extend e).extend g = p.extend (g.comp e) := by
  refine p.extend_unique (g.comp e) ((p.extend e).extend g) ?_
  intro a
  exact ((p.extend e).extend_mapAssignment g (e.toEmbedding.mapAssignment a)).trans
    (p.extend_mapAssignment e a)

end StructureDefinablePredicate

namespace PredicateCanonicalParameterSpace

variable {formulas : ℕ → ParameterizedFormula L Names Γ}

private theorem extend_uniformValue_mem_codedPredicates (e : ElementaryEmbedding M N)
    (q : PredicateCanonicalParameterSpace formulas M) (hq : q.1 ∈ codedPredicates formulas M) :
    (q.toDefinablePredicate.extend e).uniformValue ∈ codedPredicates formulas N := by
  intro k
  obtain ⟨c, hc⟩ := hq k
  let p := StructureDefinablePredicate.ofFormula
    (parameter := fun s (a : M.Carrier s) => a) ((formulas k).reindexParameters c)
  have happrox : ∀ a : M.Assignment Γ,
      dist (p a) (q.toDefinablePredicate a) ≤ predicateApproximationError k := by
    intro a
    change dist (((formulas k).reindexParameters c).value M (fun _ a => a) a)
      (UniformFun.toFun q.1 a) ≤ _
    rw [ParameterizedFormula.value_reindexParameters]
    exact (UniformFun.dist_le (predicateApproximationError_pos k).le).mp hc a
  refine ⟨fun s a => e s (c s a), (UniformFun.dist_le (predicateApproximationError_pos k).le).mpr ?_⟩
  intro b
  have hb := p.dist_extend_le q.toDefinablePredicate e happrox b
  have hp : p.extend e b = (formulas k).value N (fun s a => e s (c s a)) b := by
    dsimp only [p]
    rw [StructureDefinablePredicate.extend_ofFormula]
    change ((formulas k).reindexParameters c).value N (fun s a => e s a) b = _
    rw [ParameterizedFormula.value_reindexParameters]
  rw [hp] at hb
  exact hb

/-- Map a completed predicate parameter by canonically extending its
predicate along an elementary embedding. -/
def embed (e : ElementaryEmbedding M N) (q : PredicateCanonicalParameterSpace formulas M) :
    PredicateCanonicalParameterSpace formulas N := by
  refine ⟨(q.toDefinablePredicate.extend e).uniformValue, Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp q.2 ε hε
  let r : PredicateCanonicalParameterSpace formulas M := ⟨p, subset_closure hp⟩
  refine ⟨(r.toDefinablePredicate.extend e).uniformValue, extend_uniformValue_mem_codedPredicates e r hp, ?_⟩
  rw [StructureDefinablePredicate.dist_uniformValue_extend]
  exact hdist

theorem isometry_embed (e : ElementaryEmbedding M N) :
    Isometry (embed (formulas := formulas) e) := by
  apply Isometry.of_dist_eq
  intro q r
  exact StructureDefinablePredicate.dist_uniformValue_extend q.toDefinablePredicate r.toDefinablePredicate e

/-- The transported parameter evaluates to the original predicate on the
image of every source tuple. -/
theorem embed_value (e : ElementaryEmbedding M N) (q : PredicateCanonicalParameterSpace formulas M)
    (a : M.Assignment Γ) :
    UniformFun.toFun (q.embed e).1 (e.toEmbedding.mapAssignment a) = UniformFun.toFun q.1 a :=
  q.toDefinablePredicate.extend_mapAssignment e a

theorem embed_comp {O : Prestructure.{u, v, w, t} L}
    (g : ElementaryEmbedding N O) (e : ElementaryEmbedding M N)
    (q : PredicateCanonicalParameterSpace formulas M) :
    (q.embed e).embed g = q.embed (g.comp e) := by
  let p := q.toDefinablePredicate
  let r := (q.embed e).toDefinablePredicate
  let wide := ((p.extend e).extend g).reindexParameters (fun s a => e s a)
  have hwide : wide = r.extend g := r.extend_unique g wide fun a =>
    (p.extend e).extend_mapAssignment g a
  apply Subtype.ext
  apply UniformFun.toFun.injective
  funext a
  change r.extend g a = p.extend (g.comp e) a
  calc
    _ = (p.extend e).extend g a := (congrArg (fun f => f a) hwide).symm
    _ = _ := congrArg (fun f => f a) (p.extend_comp g e)

theorem embed_ofIsomorphism (σ : Isomorphism M N) (q : PredicateCanonicalParameterSpace formulas M) :
    q.embed (ElementaryEmbedding.ofIsomorphism σ) = mapPredicateCanonicalParameterSpace formulas σ q := by
  apply Subtype.ext
  apply UniformFun.toFun.injective
  funext a
  have h := q.embed_value (ElementaryEmbedding.ofIsomorphism σ) (σ.symm.toEmbedding.mapAssignment a)
  have he : σ.toEmbedding.mapAssignment (σ.symm.toEmbedding.mapAssignment a) = a :=
    funext fun i => (σ.toEquiv (Γ i)).apply_symm_apply (a i)
  change UniformFun.toFun (q.embed (ElementaryEmbedding.ofIsomorphism σ)).1
    (σ.toEmbedding.mapAssignment (σ.symm.toEmbedding.mapAssignment a)) = _ at h
  rw [he] at h
  exact h

end PredicateCanonicalParameterSpace

end

end ContinuousLogic
