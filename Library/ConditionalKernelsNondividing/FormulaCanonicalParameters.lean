import ContinuousLogic.Types.DefinableAutomorphism
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! The completed metric quotient of instances of one formula schema. -/

namespace ContinuousLogic
namespace ParameterizedFormula

open Set
open scoped UniformConvergence

noncomputable section

universe u v w x y z t

variable {L : Signature.{u, v, w}} {Names : L.SortType → Type z}
  {n : ℕ} {Γ : Context L n}

/-- The predicate defined by a formula instance, endowed with the uniform metric. -/
def uniformValue (φ : ParameterizedFormula L Names Γ) (M : Prestructure.{u, v, w, x} L)
    (c : ∀ s, Names s → M.Carrier s) : M.Assignment Γ →ᵤ TruthValue :=
  UniformFun.ofFun (φ.value M c)

/-- The completion of the metric quotient of formula instances by equality
of their predicates. The quotient is represented by its image in the space
of predicates with the uniform metric. -/
abbrev CanonicalParameterSpace (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) :=
  ↥(closure (range (φ.uniformValue M)))

instance (φ : ParameterizedFormula L Names Γ) (M : Prestructure.{u, v, w, x} L) :
    CompleteSpace (φ.CanonicalParameterSpace M) :=
  isClosed_closure.completeSpace_coe

/-- The canonical parameter of a formula instance. -/
def canonicalParameter (φ : ParameterizedFormula L Names Γ) (M : Prestructure.{u, v, w, x} L)
    (c : ∀ s, Names s → M.Carrier s) : φ.CanonicalParameterSpace M :=
  ⟨φ.uniformValue M c, subset_closure (mem_range_self c)⟩

theorem canonicalParameter_eq_iff (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) (c d : ∀ s, Names s → M.Carrier s) :
    φ.canonicalParameter M c = φ.canonicalParameter M d ↔
      ∀ a, φ.value M c a = φ.value M d a := by
  constructor
  · intro h a
    exact congrArg (fun e : φ.CanonicalParameterSpace M => UniformFun.toFun e.1 a) h
  · intro h
    exact Subtype.ext (congrArg UniformFun.ofFun (funext h))

theorem dist_canonicalParameter (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) (c d : ∀ s, Names s → M.Carrier s) :
    dist (φ.canonicalParameter M c) (φ.canonicalParameter M d) =
      ⨆ a : M.Assignment Γ, dist (φ.value M c a) (φ.value M d a) :=
  UniformFun.dist_def _ _

theorem denseRange_canonicalParameter (φ : ParameterizedFormula L Names Γ)
    (M : Prestructure.{u, v, w, x} L) : DenseRange (φ.canonicalParameter M) := by
  intro e
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp e.2 ε hε
  exact ⟨φ.canonicalParameter M c, mem_range_self c, hc⟩

private def assignmentEquiv {M : Prestructure.{u, v, w, x} L}
    {N : Prestructure.{u, v, w, y} L} (σ : Isomorphism M N) :
    M.Assignment Γ ≃ N.Assignment Γ where
  toFun := σ.toEmbedding.mapAssignment
  invFun := σ.symm.toEmbedding.mapAssignment
  left_inv a := funext fun i => (σ.toEquiv (Γ i)).symm_apply_apply (a i)
  right_inv a := funext fun i => (σ.toEquiv (Γ i)).apply_symm_apply (a i)

private def uniformPrecomp {X Y : Type*} (e : Y ≃ X) :
    (X →ᵤ TruthValue) ≃ᵢ (Y →ᵤ TruthValue) where
  toFun f := UniformFun.ofFun (UniformFun.toFun f ∘ e)
  invFun g := UniformFun.ofFun (UniformFun.toFun g ∘ e.symm)
  left_inv f := UniformFun.toFun.injective (funext fun x =>
    congrArg (UniformFun.toFun f) (e.apply_symm_apply x))
  right_inv g := UniformFun.toFun.injective (funext fun y =>
    congrArg (UniformFun.toFun g) (e.symm_apply_apply y))
  isometry_toFun f g :=
    e.surjective.iSup_comp (fun x => edist (UniformFun.toFun f x) (UniformFun.toFun g x))

variable {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}

/-- Transport uniform predicates by precomposing with the inverse isomorphism
on object tuples. -/
def mapUniformPredicate (σ : Isomorphism M N) (Γ : Context L n) :
    (M.Assignment Γ →ᵤ TruthValue) ≃ᵢ (N.Assignment Γ →ᵤ TruthValue) :=
  uniformPrecomp (assignmentEquiv (Γ := Γ) σ).symm

theorem mapUniformPredicate_uniformValue (φ : ParameterizedFormula L Names Γ)
    (σ : Isomorphism M N) (c : ∀ s, Names s → M.Carrier s) :
    mapUniformPredicate σ Γ (φ.uniformValue M c) =
      φ.uniformValue N (fun s a => σ s (c s a)) := by
  apply UniformFun.toFun.injective
  funext a
  exact (φ.value_isomorphism σ.symm (fun s x => σ s (c s x)) c
    (fun s x => (σ.toEquiv s).symm_apply_apply (c s x)) a).symm

/-- An isomorphism acts on the completed formula-parameter sort by
precomposing predicates with its inverse on object tuples. -/
def mapCanonicalParameterSpace (φ : ParameterizedFormula L Names Γ) (σ : Isomorphism M N) :
    φ.CanonicalParameterSpace M ≃ᵢ φ.CanonicalParameterSpace N := by
  let F := mapUniformPredicate σ Γ
  have hF : MapsTo F (range (φ.uniformValue M)) (range (φ.uniformValue N)) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨fun s a => σ s (c s a), (mapUniformPredicate_uniformValue φ σ c).symm⟩
  have hFsymm : MapsTo F.symm (range (φ.uniformValue N)) (range (φ.uniformValue M)) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun s a => σ.symm s (c s a), F.injective ?_⟩
    rw [F.apply_symm_apply]
    change mapUniformPredicate σ Γ
      (φ.uniformValue M (fun s a => σ.symm s (c s a))) = φ.uniformValue N c
    rw [mapUniformPredicate_uniformValue]
    congr 1
    exact funext fun s => funext fun a => (σ.toEquiv s).apply_symm_apply (c s a)
  exact
    { toFun := fun e => ⟨F e.1, hF.closure F.continuous e.2⟩
      invFun := fun e => ⟨F.symm e.1, hFsymm.closure F.symm.continuous e.2⟩
      left_inv := fun e => Subtype.ext (F.symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext (F.apply_symm_apply e.1)
      isometry_toFun := fun e d => F.isometry e.1 d.1 }

@[simp]
theorem mapCanonicalParameterSpace_canonicalParameter (φ : ParameterizedFormula L Names Γ)
    (σ : Isomorphism M N) (c : ∀ s, Names s → M.Carrier s) :
    φ.mapCanonicalParameterSpace σ (φ.canonicalParameter M c) =
      φ.canonicalParameter N (fun s a => σ s (c s a)) :=
  Subtype.ext (mapUniformPredicate_uniformValue φ σ c)

/-- The map on formula instances determines its continuous extension uniquely. -/
theorem mapCanonicalParameterSpace_unique (φ : ParameterizedFormula L Names Γ)
    (σ : Isomorphism M N) {F : φ.CanonicalParameterSpace M → φ.CanonicalParameterSpace N}
    (hF : Continuous F) (h : ∀ c, F (φ.canonicalParameter M c) =
      φ.canonicalParameter N (fun s a => σ s (c s a))) :
    F = φ.mapCanonicalParameterSpace σ :=
  (φ.denseRange_canonicalParameter M).equalizer hF (φ.mapCanonicalParameterSpace σ).continuous
    (funext fun c => (h c).trans (φ.mapCanonicalParameterSpace_canonicalParameter σ c).symm)

@[simp]
theorem mapCanonicalParameterSpace_id (φ : ParameterizedFormula L Names Γ)
    (e : φ.CanonicalParameterSpace M) : φ.mapCanonicalParameterSpace (Isomorphism.id M) e = e := by
  have h := φ.mapCanonicalParameterSpace_unique (Isomorphism.id M) continuous_id (fun _ => rfl)
  exact (congrFun h e).symm

theorem mapCanonicalParameterSpace_comp (φ : ParameterizedFormula L Names Γ)
    {O : Prestructure.{u, v, w, t} L} (τ : Isomorphism N O) (σ : Isomorphism M N)
    (e : φ.CanonicalParameterSpace M) :
    φ.mapCanonicalParameterSpace τ (φ.mapCanonicalParameterSpace σ e) =
      φ.mapCanonicalParameterSpace (τ.comp σ) e := by
  have h := φ.mapCanonicalParameterSpace_unique (τ.comp σ)
    ((φ.mapCanonicalParameterSpace τ).continuous.comp (φ.mapCanonicalParameterSpace σ).continuous)
    (fun c => by simp only [Function.comp_apply, mapCanonicalParameterSpace_canonicalParameter]; rfl)
  exact congrFun h e

/-- An automorphism fixes a completed canonical parameter exactly when
it preserves the corresponding predicate on every object tuple. -/
theorem mapCanonicalParameterSpace_eq_self_iff (φ : ParameterizedFormula L Names Γ)
    (σ : Isomorphism M M) (e : φ.CanonicalParameterSpace M) :
    φ.mapCanonicalParameterSpace σ e = e ↔
      ∀ a, UniformFun.toFun e.1 (σ.symm.toEmbedding.mapAssignment a) = UniformFun.toFun e.1 a := by
  constructor
  · intro h a
    exact congrArg (fun d : φ.CanonicalParameterSpace M => UniformFun.toFun d.1 a) h
  · intro h
    exact Subtype.ext (UniformFun.toFun.injective (funext h))

end

end ParameterizedFormula
end ContinuousLogic
