import ConditionalKernelsNondividing.FormulaCanonicalParameters
import ContinuousLogic.Types.Realization

/-! Elementary embeddings on completed formula canonical-parameter spaces. -/

namespace ContinuousLogic
namespace ParameterizedFormula

open Set
open scoped UniformConvergence

noncomputable section

universe u v w x y z t

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

theorem value_map_elementaryEmbedding (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) (c : ∀ s, Names s → M.Carrier s) (a : M.Assignment Γ) :
    φ.value N (fun s p => e s (c s p)) (e.toEmbedding.mapAssignment a) = φ.value M c a := by
  unfold value
  rw [e.map_formula]
  congr 1
  funext i
  exact ((φ.source i).map_value e c a).symm

/-- The uniform distance between two formula instances is preserved by
elementary transport of their parameters. -/
theorem dist_canonicalParameter_map_elementaryEmbedding (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) (c d : ∀ s, Names s → M.Carrier s) :
    dist (φ.canonicalParameter N (fun s p => e s (c s p)))
      (φ.canonicalParameter N (fun s p => e s (d s p))) =
      dist (φ.canonicalParameter M c) (φ.canonicalParameter M d) := by
  let c' := fun s p => e s (c s p)
  let d' := fun s p => e s (d s p)
  change dist (φ.uniformValue N c') (φ.uniformValue N d') =
    dist (φ.uniformValue M c) (φ.uniformValue M d)
  apply le_antisymm
  · apply (UniformFun.dist_le dist_nonneg).mpr
    intro a
    change dist (φ.value N c' a) (φ.value N d' a) ≤ dist (φ.uniformValue M c) (φ.uniformValue M d)
    apply le_of_forall_pos_le_add
    intro ε hε
    let params (s : L.SortType) : Names s ⊕ Names s → M.Carrier s := Sum.elim (c s) (d s)
    let tests : Fin 2 → ParameterizedFormula L (fun s => Names s ⊕ Names s) Γ :=
      Fin.cases (φ.reindexParameters (fun _ => Sum.inl)) (fun _ =>
        φ.reindexParameters (fun _ => Sum.inr))
    obtain ⟨b, hb⟩ := exists_forall_value_dist_lt_of_elementaryEmbedding tests e params a
      (ε / 2) (half_pos hε)
    have hc : dist (φ.value M c b) (φ.value N c' a) < ε / 2 := by
      simpa only [tests, Fin.cases_zero, value_reindexParameters, params, Sum.elim_inl, c'] using hb 0
    have hd : dist (φ.value M d b) (φ.value N d' a) < ε / 2 := by
      have h := hb (Fin.succ (0 : Fin 1))
      simpa only [tests, Fin.cases_succ, value_reindexParameters, params, Sum.elim_inr, d'] using h
    have hM : dist (φ.value M c b) (φ.value M d b) ≤ dist (φ.uniformValue M c) (φ.uniformValue M d) :=
      (UniformFun.dist_le (f := φ.uniformValue M c) (g := φ.uniformValue M d) dist_nonneg).mp le_rfl b
    have htriangle := dist_triangle4 (φ.value N c' a) (φ.value M c b) (φ.value M d b) (φ.value N d' a)
    rw [dist_comm (φ.value N c' a) (φ.value M c b)] at htriangle
    linarith
  · apply (UniformFun.dist_le dist_nonneg).mpr
    intro a
    change dist (φ.value M c a) (φ.value M d a) ≤ dist (φ.uniformValue N c') (φ.uniformValue N d')
    rw [← value_map_elementaryEmbedding φ e c a, ← value_map_elementaryEmbedding φ e d a]
    exact (UniformFun.dist_le (f := φ.uniformValue N c') (g := φ.uniformValue N d')
      dist_nonneg).mp le_rfl (e.toEmbedding.mapAssignment a)

private def embedCanonicalParameterOnRange (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) (q : range (φ.canonicalParameter M)) :
    φ.CanonicalParameterSpace N :=
  φ.canonicalParameter N (fun s p => e s (q.2.choose s p))

private theorem isometry_embedCanonicalParameterOnRange (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) : Isometry (φ.embedCanonicalParameterOnRange e) := by
  apply Isometry.of_dist_eq
  intro a b
  change dist (φ.canonicalParameter N (fun s p => e s (a.2.choose s p)))
    (φ.canonicalParameter N (fun s p => e s (b.2.choose s p))) = dist a.1 b.1
  rw [dist_canonicalParameter_map_elementaryEmbedding, a.2.choose_spec, b.2.choose_spec]

/-- Extend the map on formula instances continuously to their completed
canonical-parameter spaces along an elementary embedding. -/
def embedCanonicalParameterSpace (φ : ParameterizedFormula L Names Γ) (e : ElementaryEmbedding M N) :
    φ.CanonicalParameterSpace M → φ.CanonicalParameterSpace N :=
  Dense.extend (φ.denseRange_canonicalParameter M) (φ.embedCanonicalParameterOnRange e)

theorem continuous_embedCanonicalParameterSpace (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) : Continuous (φ.embedCanonicalParameterSpace e) :=
  (Dense.uniformContinuous_extend (φ.denseRange_canonicalParameter M)
    (φ.isometry_embedCanonicalParameterOnRange e).uniformContinuous).continuous

@[simp]
theorem embedCanonicalParameterSpace_canonicalParameter (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) (c : ∀ s, Names s → M.Carrier s) :
    φ.embedCanonicalParameterSpace e (φ.canonicalParameter M c) =
      φ.canonicalParameter N (fun s p => e s (c s p)) := by
  let q : range (φ.canonicalParameter M) := ⟨φ.canonicalParameter M c, mem_range_self _⟩
  have h := Dense.extend_of_ind (φ.denseRange_canonicalParameter M)
    (φ.isometry_embedCanonicalParameterOnRange e).uniformContinuous q
  change φ.embedCanonicalParameterSpace e (φ.canonicalParameter M c) = _ at h ⊢
  rw [h]
  apply dist_eq_zero.mp
  change dist (φ.canonicalParameter N (fun s p => e s (q.2.choose s p)))
    (φ.canonicalParameter N (fun s p => e s (c s p))) = 0
  rw [dist_canonicalParameter_map_elementaryEmbedding, q.2.choose_spec]
  exact dist_self _

theorem isometry_embedCanonicalParameterSpace (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) : Isometry (φ.embedCanonicalParameterSpace e) := by
  let F := φ.embedCanonicalParameterSpace e
  have hF := φ.continuous_embedCanonicalParameterSpace e
  apply Isometry.of_dist_eq
  refine (φ.denseRange_canonicalParameter M).induction_on₂
    (isClosed_eq ((hF.comp continuous_fst).dist (hF.comp continuous_snd))
      (continuous_fst.dist continuous_snd)) ?_
  intro c d
  rw [embedCanonicalParameterSpace_canonicalParameter, embedCanonicalParameterSpace_canonicalParameter,
    dist_canonicalParameter_map_elementaryEmbedding]

/-- The completed parameter interprets the same predicate on tuples in the
source model and on their images in the elementary target. -/
theorem embedCanonicalParameterSpace_value (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) (q : φ.CanonicalParameterSpace M) (a : M.Assignment Γ) :
    UniformFun.toFun (φ.embedCanonicalParameterSpace e q).1 (e.toEmbedding.mapAssignment a) =
      UniformFun.toFun q.1 a := by
  have hleft := ((UniformFun.lipschitzWith_eval (e.toEmbedding.mapAssignment a)).continuous.comp
    continuous_subtype_val).comp (φ.continuous_embedCanonicalParameterSpace e)
  have hright := (UniformFun.lipschitzWith_eval a).continuous.comp
    (continuous_subtype_val (p := (· ∈ closure (range (φ.uniformValue M)))))
  refine (φ.denseRange_canonicalParameter M).induction_on q (isClosed_eq hleft hright) ?_
  intro c
  rw [embedCanonicalParameterSpace_canonicalParameter]
  exact value_map_elementaryEmbedding φ e c a

theorem embedCanonicalParameterSpace_unique (φ : ParameterizedFormula L Names Γ)
    (e : ElementaryEmbedding M N) {F : φ.CanonicalParameterSpace M → φ.CanonicalParameterSpace N}
    (hF : Continuous F) (h : ∀ c, F (φ.canonicalParameter M c) =
      φ.canonicalParameter N (fun s p => e s (c s p))) :
    F = φ.embedCanonicalParameterSpace e :=
  (φ.denseRange_canonicalParameter M).equalizer hF (φ.continuous_embedCanonicalParameterSpace e)
    (funext fun c => (h c).trans (φ.embedCanonicalParameterSpace_canonicalParameter e c).symm)

theorem embedCanonicalParameterSpace_comp (φ : ParameterizedFormula L Names Γ)
    {O : Prestructure.{u, v, w, t} L} (g : ElementaryEmbedding N O) (e : ElementaryEmbedding M N)
    (q : φ.CanonicalParameterSpace M) :
    φ.embedCanonicalParameterSpace g (φ.embedCanonicalParameterSpace e q) =
      φ.embedCanonicalParameterSpace (g.comp e) q := by
  have h := φ.embedCanonicalParameterSpace_unique (g.comp e)
    ((φ.continuous_embedCanonicalParameterSpace g).comp (φ.continuous_embedCanonicalParameterSpace e))
    (fun c => by simp only [Function.comp_apply, embedCanonicalParameterSpace_canonicalParameter]; rfl)
  exact congrFun h q

theorem embedCanonicalParameterSpace_ofIsomorphism (φ : ParameterizedFormula L Names Γ)
    (σ : Isomorphism M N) (q : φ.CanonicalParameterSpace M) :
    φ.embedCanonicalParameterSpace (ElementaryEmbedding.ofIsomorphism σ) q =
      φ.mapCanonicalParameterSpace σ q := by
  have h := φ.embedCanonicalParameterSpace_unique (ElementaryEmbedding.ofIsomorphism σ)
    (φ.mapCanonicalParameterSpace σ).continuous (φ.mapCanonicalParameterSpace_canonicalParameter σ)
  exact (congrFun h q).symm

end

end ParameterizedFormula
end ContinuousLogic
