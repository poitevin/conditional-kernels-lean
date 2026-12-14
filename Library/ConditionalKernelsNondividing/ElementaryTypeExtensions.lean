import ConditionalKernelsNondividing.StableModelExtensionCoherence
import ConditionalKernelsNondividing.DefinableNondividing

/-! Preserving finite satisfiability and definitions through elementary extensions. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x y z z'

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {N : Prestructure.{u, v, w, y} L}
  {Base : L.SortType → Type z} {Names : L.SortType → Type z'}

/-- Elementary restriction carries the type of an image tuple back to its original type. -/
theorem pullbackAlong_realizedType (e : ElementaryEmbedding M N) (a : M.Assignment Γ) :
    pullbackAlong e (realizedType N (fun _ p => p) (e.toEmbedding.mapAssignment a)) =
      realizedType M (fun _ p => p) a := by
  apply CompleteTypeSpace.ext
  intro φ
  rw [pullbackAlong_val]
  have hv := congrArg (fun t => t.1 φ)
    (typeOfElementaryExtension_mapAssignment (parameter := fun _ p => p) e a)
  simpa only [CompleteTypeProfile.restrictParameters, typeOfElementaryExtension_apply,
    realizedType_apply, ParameterizedFormula.value_reindexParameters] using hv

/-- Finite satisfiability over any named family is preserved by some further global extension.
Compactness supplies this without stability, saturation, or cardinal restrictions. -/
theorem FinitelySatisfiableIn.exists_elementaryExtension (e : ElementaryEmbedding M N)
    {base : ∀ s, Base s → M.Carrier s} {q : OverModel M Γ} (hq : FinitelySatisfiableIn base q) :
    ∃ r : OverModel N Γ, FinitelySatisfiableIn (fun s a => e s (base s a)) r ∧ CompleteTypeSpace.pullbackAlong e r = q := by
  let C : Set (OverModel N Γ) := {r | FinitelySatisfiableIn (fun s a => e s (base s a)) r}
  have hC : IsCompact C := isClosed_closure.isCompact
  have hclosed : IsClosed (CompleteTypeSpace.pullbackAlong e '' C) :=
    (hC.image (continuous_pullbackAlong e)).isClosed
  have hsub : (range fun a : ∀ i, Base (Γ i) =>
      realizedType M (fun _ p => p) (fun i => base (Γ i) (a i))) ⊆ CompleteTypeSpace.pullbackAlong e '' C := by
    rintro _ ⟨a, rfl⟩
    refine ⟨realizedType N (fun _ p => p) (fun i => e (Γ i) (base (Γ i) (a i))),
      subset_closure ⟨a, rfl⟩, ?_⟩
    exact pullbackAlong_realizedType e (fun i => base (Γ i) (a i))
  exact closure_minimal hsub hclosed hq

/-- Parameter restriction commutes with pulling a type back through an elementary embedding. -/
theorem parameterRestriction_pullbackAlong (e : ElementaryEmbedding M N)
    (parameter : ∀ s, Names s → M.Carrier s) (r : OverModel N Γ) :
    (parameterRestriction parameter M (fun _ p => p) (pullbackAlong e r)).1 =
      (parameterRestriction (fun s a => e s (parameter s a)) N (fun _ p => p) r).1 := by
  funext φ
  change (pullbackAlong e r).1 (φ.reindexParameters parameter) =
    r.1 (φ.reindexParameters (fun s a => e s (parameter s a)))
  rw [pullbackAlong_val]
  change r.1 ((φ.reindexParameters parameter).reindexParameters (fun s a => e s a)) = _
  rw [reindexParameters_reindexParameters]

/-- Stable canonical extension preserves definitions over any smaller named family. -/
theorem stableModelExtension_sectionValue_of_definable (e : ElementaryEmbedding M N)
    (hstable : HasStableFormulas M) {base : ∀ s, Base s → M.Carrier s}
    (p : OverModel M Γ) (hp : HasDefinableFormulaSections base p)
    (θ : FormulaSchema Γ) (b : N.Assignment θ.domain) :
    θ.sectionValue (stableModelExtension e hstable p) b = ((θ.sectionDefinition p hp).extend e) b := by
  let d := θ.sectionDefinition p hp
  let D := θ.sectionDefinition p (hasDefinableFormulaSections_of_stable hstable p)
  let wide := (d.extend e).reindexParameters base
  have hwide : wide = D.extend e := D.extend_unique e wide (fun a => d.extend_mapAssignment e a)
  exact (stableModelExtension_sectionValue e hstable p θ b).trans
    (congrArg (fun f => f b) hwide).symm

/-- In a stable source model, definability over a named family extends along every elementary embedding. -/
theorem stableModelExtension_hasDefinableFormulaSections_of_definable (e : ElementaryEmbedding M N)
    (hstable : HasStableFormulas M) {base : ∀ s, Base s → M.Carrier s}
    (p : OverModel M Γ) (hp : HasDefinableFormulaSections base p) :
    HasDefinableFormulaSections (fun s a => e s (base s a)) (stableModelExtension e hstable p) := by
  intro θ ε hε
  obtain ⟨ψ, hψ⟩ := ((θ.sectionDefinition p hp).extend e).exists_formula_uniformly_close hε
  refine ⟨ψ, fun b => ?_⟩
  rw [stableModelExtension_sectionValue_of_definable e hstable p hp θ b]
  exact hψ b

variable {U : Structure.{u, v, w, x} L}
  {B A : L.SortType → Type (max u v w x)}

/-- Finite satisfiability implies nondividing even for sequences beginning in any elementary extension.
There are no saturation, homogeneity, stability, or smallness assumptions. -/
theorem FinitelySatisfiableIn.restriction_doesNotDivideOverInExtensions_unconditionally
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : FinitelySatisfiableIn base q) (parameter : ∀ s, A s → U.Carrier s) :
    DoesNotDivideOverInExtensions (U := U) base
      (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) := by
  intro V e copies hfirst hind
  obtain ⟨r, hr, heq⟩ := hq.exists_elementaryExtension e
  obtain ⟨W, f, a, ha⟩ := hr.restriction_doesNotDivideOver
    (fun s a => e s (parameter s a)) copies hfirst hind
  have hrestrict := (parameterRestriction_pullbackAlong e parameter r).symm.trans
    (congrArg (fun p => (parameterRestriction parameter U.toPrestructure (fun _ a => a) p).1) heq)
  exact ⟨W, f, a, fun i => (ha i).trans hrestrict⟩

/-- In a stable ambient model, every restriction of a base-definable global type is nondividing
in elementary extensions, with no saturation, homogeneity, or smallness assumptions. -/
theorem HasDefinableFormulaSections.restriction_doesNotDivideOverInExtensions_of_stable
    (hstable : HasStableFormulas U.toPrestructure)
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : HasDefinableFormulaSections base q) (parameter : ∀ s, A s → U.Carrier s) :
    DoesNotDivideOverInExtensions (U := U) base
      (parameterRestriction parameter U.toPrestructure (fun _ a => a) q) := by
  intro V e copies hfirst hind
  let r := stableModelExtension e hstable q
  have hr := stableModelExtension_hasDefinableFormulaSections_of_definable e hstable q hq
  obtain ⟨W, f, a, ha⟩ := hr.restriction_doesNotDivideOver
    (fun s a => e s (parameter s a)) copies hfirst hind
  have heq : pullbackAlong e r = q := pullbackAlong_stableModelExtension e hstable q
  have hrestrict := (parameterRestriction_pullbackAlong e parameter r).symm.trans
    (congrArg (fun p => (parameterRestriction parameter U.toPrestructure (fun _ a => a) p).1) heq)
  exact ⟨W, f, a, fun i => (ha i).trans hrestrict⟩

/-- Exact values of finitely satisfiable global types are nondividing in every elementary extension. -/
theorem FinitelySatisfiableIn.valueDoesNotDivideOver_unconditionally
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : FinitelySatisfiableIn base q) (parameter : ∀ s, A s → U.Carrier s)
    (φ : ParameterizedFormula L A Γ) :
    φ.ValueDoesNotDivideOver base parameter (q.1 (φ.reindexParameters parameter)) := by
  intro V e copies hfirst hind
  obtain ⟨W, f, a, ha⟩ := hq.restriction_doesNotDivideOverInExtensions_unconditionally
    parameter V e copies hfirst hind
  exact ⟨W, f, a, fun i => congrFun (ha i) φ⟩

/-- Exact values of definable global types are nondividing in every elementary extension of a stable model. -/
theorem HasDefinableFormulaSections.valueDoesNotDivideOver_of_stable
    (hstable : HasStableFormulas U.toPrestructure)
    {base : ∀ s, B s → U.Carrier s} {q : OverModel U.toPrestructure Γ}
    (hq : HasDefinableFormulaSections base q) (parameter : ∀ s, A s → U.Carrier s)
    (φ : ParameterizedFormula L A Γ) :
    φ.ValueDoesNotDivideOver base parameter (q.1 (φ.reindexParameters parameter)) := by
  intro V e copies hfirst hind
  obtain ⟨W, f, a, ha⟩ := hq.restriction_doesNotDivideOverInExtensions_of_stable hstable
    parameter V e copies hfirst hind
  exact ⟨W, f, a, fun i => congrFun (ha i) φ⟩

end

end ContinuousLogic.CompleteTypeSpace
