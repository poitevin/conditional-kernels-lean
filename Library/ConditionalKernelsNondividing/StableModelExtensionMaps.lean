import ConditionalKernelsNondividing.StableModelDefinitions

/-! Continuous extension maps and compatibility with restriction along elementary embeddings. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {N : Prestructure.{u, v, w, y} L} {M : Prestructure.{u, v, w, x} L}
  {P : Prestructure.{u, v, w, z} L}

theorem continuous_pullbackAlong (e : ElementaryEmbedding N M) :
    Continuous (pullbackAlong (Ω := Γ) e) := by
  apply continuous_induced_rng.2
  change Continuous (fun q : OverModel M Γ => (pullbackAlong e q).1)
  rw [show (fun q : OverModel M Γ => (pullbackAlong e q).1) =
    fun q => CompleteTypeProfile.restrictParameters (fun s a => e s a) q.1 from funext (pullbackAlong_val e)]
  exact (continuous_restrictParameters (fun s a => e s a)).comp continuous_subtype_val

theorem pullbackAlong_comp (e : ElementaryEmbedding N M) (f : ElementaryEmbedding M P) (q : OverModel P Γ) :
    pullbackAlong e (pullbackAlong f q) = pullbackAlong (f.comp e) q := by
  apply CompleteTypeSpace.ext
  intro φ
  simp only [pullbackAlong_val, CompleteTypeProfile.restrictParameters]
  rw [reindexParameters_reindexParameters]
  rfl

private theorem pullbackAlong_realized_map (e : ElementaryEmbedding N M) (a : N.Assignment Γ) :
    pullbackAlong e (realizedType M (fun _ p => p) (e.toEmbedding.mapAssignment a)) =
      realizedType N (fun _ p => p) a := by
  apply CompleteTypeSpace.ext
  intro φ
  rw [pullbackAlong_val]
  have hv := congrArg (fun t => t.1 φ)
    (typeOfElementaryExtension_mapAssignment (parameter := fun _ p => p) e a)
  simpa only [CompleteTypeProfile.restrictParameters, typeOfElementaryExtension_apply,
    realizedType_apply, ParameterizedFormula.value_reindexParameters] using hv

/-- Restricting a type finitely satisfiable in the source model preserves finite
satisfiability when an intermediate elementary model is inserted. -/
theorem FinitelySatisfiableIn.pullbackAlong
    (e : ElementaryEmbedding N M) (f : ElementaryEmbedding M P) {q : OverModel P Γ}
    (hq : FinitelySatisfiableIn (fun s a => f s (e s a)) q) :
    FinitelySatisfiableIn (fun s a => e s a) (pullbackAlong f q) := by
  have hmem := image_closure_subset_closure_image (continuous_pullbackAlong (Γ := Γ) f) ⟨q, hq, rfl⟩
  apply closure_mono _ hmem
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, (pullbackAlong_realized_map f (e.toEmbedding.mapAssignment a)).symm⟩

/-- The closed compact space of global types finitely satisfiable in the embedded source model. -/
abbrev FinitelySatisfiableTypes (e : ElementaryEmbedding N M) (Γ : Context L n) :=
  {q : OverModel M Γ // FinitelySatisfiableIn (fun s a => e s a) q}

instance (e : ElementaryEmbedding N M) : CompactSpace (FinitelySatisfiableTypes e Γ) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Restriction is a homeomorphism from finitely satisfiable extensions to the stable source type space. -/
def finitelySatisfiableExtensionHomeomorph (e : ElementaryEmbedding N M) (hstable : HasStableFormulas N) :
    FinitelySatisfiableTypes e Γ ≃ₜ OverModel N Γ := by
  let restriction : FinitelySatisfiableTypes e Γ → OverModel N Γ := fun q => pullbackAlong e q.val
  have hinj : Function.Injective restriction := by
    intro q r h
    exact Subtype.ext (eq_of_finitelySatisfiable_of_pullback_eq e hstable q.property r.property h)
  have hsurj : Function.Surjective restriction := by
    intro p
    obtain ⟨q, hq, _⟩ := existsUnique_finitelySatisfiableExtension_of_stable e hstable p
    exact ⟨⟨q, hq.1⟩, hq.2⟩
  have hc : Continuous restriction := (continuous_pullbackAlong e).comp continuous_subtype_val
  exact (Equiv.ofBijective restriction ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- The canonical finitely satisfiable extension to an elementary extension of a stable model. -/
def stableModelExtension (e : ElementaryEmbedding N M) (hstable : HasStableFormulas N) (p : OverModel N Γ) :
    OverModel M Γ :=
  ((finitelySatisfiableExtensionHomeomorph e hstable).symm p).val

theorem stableModelExtension_finitelySatisfiable (e : ElementaryEmbedding N M)
    (hstable : HasStableFormulas N) (p : OverModel N Γ) :
    FinitelySatisfiableIn (fun s a => e s a) (stableModelExtension e hstable p) :=
  ((finitelySatisfiableExtensionHomeomorph e hstable).symm p).property

@[simp]
theorem pullbackAlong_stableModelExtension (e : ElementaryEmbedding N M) (hstable : HasStableFormulas N)
    (p : OverModel N Γ) : pullbackAlong e (stableModelExtension e hstable p) = p :=
  (finitelySatisfiableExtensionHomeomorph e hstable).apply_symm_apply p

theorem continuous_stableModelExtension (e : ElementaryEmbedding N M) (hstable : HasStableFormulas N) :
    Continuous (stableModelExtension (Γ := Γ) e hstable) :=
  continuous_subtype_val.comp (finitelySatisfiableExtensionHomeomorph e hstable).symm.continuous

theorem stableModelExtension_isInvariant (e : ElementaryEmbedding N M) (hstable : HasStableFormulas N)
    (p : OverModel N Γ) : IsInvariantOver (fun s a => e s a) (stableModelExtension e hstable p) :=
  (stableModelExtension_finitelySatisfiable e hstable p).isInvariantOver

theorem stableModelExtension_hasDefinableFormulaSections (e : ElementaryEmbedding N M)
    (hstable : HasStableFormulas N) (p : OverModel N Γ) :
    HasDefinableFormulaSections (fun s a => e s a) (stableModelExtension e hstable p) :=
  hasDefinableFormulaSections_of_finitelySatisfiable_of_stable e hstable
    (stableModelExtension_finitelySatisfiable e hstable p)

/-- Canonical extension commutes with restriction to any intermediate elementary model. -/
theorem pullbackAlong_stableModelExtension_comp (e : ElementaryEmbedding N M) (f : ElementaryEmbedding M P)
    (hstable : HasStableFormulas N) (p : OverModel N Γ) :
    pullbackAlong f (stableModelExtension (f.comp e) hstable p) = stableModelExtension e hstable p := by
  apply eq_of_finitelySatisfiable_of_pullback_eq e hstable
    ((stableModelExtension_finitelySatisfiable (f.comp e) hstable p).pullbackAlong e f)
    (stableModelExtension_finitelySatisfiable e hstable p)
  rw [pullbackAlong_comp, pullbackAlong_stableModelExtension, pullbackAlong_stableModelExtension]

/-- Canonical extension uses exactly the canonical extensions of the source formula definitions. -/
theorem stableModelExtension_sectionValue (e : ElementaryEmbedding N M) (hstable : HasStableFormulas N)
    (p : OverModel N Γ) (θ : FormulaSchema Γ) (b : M.Assignment θ.domain) :
    θ.sectionValue (stableModelExtension e hstable p) b =
      ((θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)).extend e) b := by
  have h := θ.sectionValue_eq_extend_of_finitelySatisfiable e hstable
    (stableModelExtension_finitelySatisfiable e hstable p) b
  simpa only [pullbackAlong_stableModelExtension] using h

end

end ContinuousLogic.CompleteTypeSpace
