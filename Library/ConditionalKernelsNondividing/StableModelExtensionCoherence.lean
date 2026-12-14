import ConditionalKernelsNondividing.StableModelExtensionMaps
import ConditionalKernelsNondividing.StableElementaryExtensions

/-! Uniqueness of source-definable extensions and coherence along elementary towers. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x y z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  {P : Prestructure.{u, v, w, z} L}

private theorem lookup_mapAssignment (e : ElementaryEmbedding M N) {m : ℕ} {Δ : Context L m}
    (b : M.Assignment Δ) {s : L.SortType} (v : Context.Variable Δ s) :
    v.lookup (e.toEmbedding.mapAssignment b) = e s (v.lookup b) := by
  cases v
  rfl

/-- Restricting a global type restricts its sections on elementary images of parameter tuples. -/
theorem FormulaSchema.sectionValue_pullbackAlong (θ : FormulaSchema Γ) (e : ElementaryEmbedding M N)
    (q : OverModel N Γ) (b : M.Assignment θ.domain) :
    θ.sectionValue (pullbackAlong e q) b = θ.sectionValue q (e.toEmbedding.mapAssignment b) := by
  unfold FormulaSchema.sectionValue
  rw [pullbackAlong_val]
  change q.1 ((θ.formula.reindexParameters (fun _ v => v.lookup b)).reindexParameters (fun s a => e s a)) = _
  rw [reindexParameters_reindexParameters]
  simp only [lookup_mapAssignment]

/-- Sections determine a complete type, since every formula uses finitely many named parameters. -/
theorem eq_of_sectionValues_eq {q r : OverModel N Γ}
    (h : ∀ (θ : FormulaSchema Γ) b, θ.sectionValue q b = θ.sectionValue r b) : q = r := by
  apply CompleteTypeSpace.ext
  intro φ
  let θ : FormulaSchema Γ := ⟨_, φ.finiteCodeDomain, φ.finiteCodeSchema⟩
  let b := φ.restrictFormulaCode N (fun _ a => a)
  have hφ : θ.formula.reindexParameters (fun _ v => v.lookup b) = φ := by
    refine (φ.reindex_finiteCodeSchema_restrictFormulaCode N (fun _ a => a)).trans ?_
    cases φ with
    | mk k Δ source formula =>
      have hs (j : Fin k) : (source j).reindexParameters (fun _ a => a) = source j := by
        cases source j <;> rfl
      simp only [ParameterizedFormula.reindexParameters, funext hs]
  simpa only [FormulaSchema.sectionValue, hφ] using h θ b

/-- Types definable over an elementary source model are determined by restriction to that model.
This statement requires neither stability nor saturation. -/
theorem eq_of_definable_of_pullback_eq (e : ElementaryEmbedding M N)
    {q r : OverModel N Γ}
    (hq : HasDefinableFormulaSections (fun s a => e s a) q)
    (hr : HasDefinableFormulaSections (fun s a => e s a) r)
    (heq : pullbackAlong e q = pullbackAlong e r) : q = r := by
  apply eq_of_sectionValues_eq
  intro θ b
  let dq := θ.sectionDefinition q hq
  let dr := θ.sectionDefinition r hr
  have hagree (a : M.Assignment θ.domain) :
      dr (e.toEmbedding.mapAssignment a) = (dq.restrict e) a := by
    change θ.sectionValue r (e.toEmbedding.mapAssignment a) = θ.sectionValue q (e.toEmbedding.mapAssignment a)
    rw [← θ.sectionValue_pullbackAlong e, ← θ.sectionValue_pullbackAlong e, heq]
  have hd : dr = dq := ((dq.restrict e).extend_unique e dr hagree).trans dq.extend_restrict
  exact (congrArg (fun d => d b) hd).symm

/-- Over a stable elementary source, a global type is source-definable exactly when it is
finitely satisfiable there. No saturation or homogeneity of the extension is needed. -/
theorem hasDefinableFormulaSections_iff_finitelySatisfiable (e : ElementaryEmbedding M N)
    (hstable : HasStableFormulas M) (q : OverModel N Γ) :
    HasDefinableFormulaSections (fun s a => e s a) q ↔ FinitelySatisfiableIn (fun s a => e s a) q := by
  constructor
  · intro hq
    have heq : q = stableModelExtension e hstable (pullbackAlong e q) :=
      eq_of_definable_of_pullback_eq e hq (stableModelExtension_hasDefinableFormulaSections e hstable _)
        (pullbackAlong_stableModelExtension e hstable _).symm
    rw [heq]
    exact stableModelExtension_finitelySatisfiable e hstable _
  · exact hasDefinableFormulaSections_of_finitelySatisfiable_of_stable e hstable

/-- Every type over a stable model has exactly one extension definable over that source model. -/
theorem existsUnique_definableExtension_of_stable_elementaryEmbedding (e : ElementaryEmbedding M N)
    (hstable : HasStableFormulas M) (p : OverModel M Γ) :
    ∃! q : OverModel N Γ, HasDefinableFormulaSections (fun s a => e s a) q ∧ pullbackAlong e q = p := by
  refine ⟨stableModelExtension e hstable p,
    ⟨stableModelExtension_hasDefinableFormulaSections e hstable p, pullbackAlong_stableModelExtension e hstable p⟩,
    fun q hq => ?_⟩
  exact eq_of_definable_of_pullback_eq e hq.1 (stableModelExtension_hasDefinableFormulaSections e hstable p)
    (hq.2.trans (pullbackAlong_stableModelExtension e hstable p).symm)

/-- Finite satisfiability in the smaller model implies finite satisfiability in an intermediate one. -/
theorem FinitelySatisfiableIn.of_composite (e : ElementaryEmbedding M N) (f : ElementaryEmbedding N P)
    {q : OverModel P Γ} (hq : FinitelySatisfiableIn (fun s a => f s (e s a)) q) :
    FinitelySatisfiableIn (fun s a => f s a) q := by
  apply closure_mono _ hq
  rintro _ ⟨a, rfl⟩
  exact ⟨e.toEmbedding.mapAssignment a, rfl⟩

/-- Extending twice along an elementary tower agrees with extending directly.
Stability of the intermediate model follows from stability of the initial model. -/
theorem stableModelExtension_comp (e : ElementaryEmbedding M N) (f : ElementaryEmbedding N P)
    (hstable : HasStableFormulas M) (p : OverModel M Γ) :
    stableModelExtension f (hstable.elementaryExtension e) (stableModelExtension e hstable p) =
      stableModelExtension (f.comp e) hstable p := by
  apply eq_of_finitelySatisfiable_of_pullback_eq f (hstable.elementaryExtension e)
    (stableModelExtension_finitelySatisfiable f _ _)
    ((stableModelExtension_finitelySatisfiable (f.comp e) hstable p).of_composite e f)
  rw [pullbackAlong_stableModelExtension, pullbackAlong_stableModelExtension_comp]

/-- Finite satisfiability is transitive along elementary towers with a stable initial model. -/
theorem FinitelySatisfiableIn.trans_elementaryTower (e : ElementaryEmbedding M N)
    (f : ElementaryEmbedding N P) (hstable : HasStableFormulas M) {q : OverModel P Γ}
    (hq : FinitelySatisfiableIn (fun s a => f s a) q)
    (hr : FinitelySatisfiableIn (fun s a => e s a) (CompleteTypeSpace.pullbackAlong f q)) :
    FinitelySatisfiableIn (fun s a => f s (e s a)) q := by
  have hqeq : q = stableModelExtension f (hstable.elementaryExtension e) (CompleteTypeSpace.pullbackAlong f q) :=
    eq_of_finitelySatisfiable_of_pullback_eq f (hstable.elementaryExtension e) hq
      (stableModelExtension_finitelySatisfiable f _ _) (pullbackAlong_stableModelExtension f _ _).symm
  have hreq : CompleteTypeSpace.pullbackAlong f q = stableModelExtension e hstable (CompleteTypeSpace.pullbackAlong e (CompleteTypeSpace.pullbackAlong f q)) :=
    eq_of_finitelySatisfiable_of_pullback_eq e hstable hr
      (stableModelExtension_finitelySatisfiable e _ _) (pullbackAlong_stableModelExtension e _ _).symm
  have hqdirect : q = stableModelExtension (f.comp e) hstable (CompleteTypeSpace.pullbackAlong e (CompleteTypeSpace.pullbackAlong f q)) :=
    hqeq.trans ((congrArg (stableModelExtension f (hstable.elementaryExtension e)) hreq).trans
      (stableModelExtension_comp e f hstable _))
  rw [hqdirect]
  exact stableModelExtension_finitelySatisfiable (f.comp e) hstable _

end

end ContinuousLogic.CompleteTypeSpace
