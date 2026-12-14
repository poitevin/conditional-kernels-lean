import ConditionalKernelsNondividing.CountableDefinitionSupport
import ConditionalKernelsNondividing.IndexedRationalCanonicalBounds
import ConditionalKernelsNondividing.AlgebraicBaseDefinitions

/-! Actual algebraic descent of countably tested canonical bases without bounding the closure. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}

/-- Formula-section definitions over lifted names are ordinary definable
predicates over the underlying parameter subset. -/
theorem HasDefinableFormulaSections.section_isDefinablePredicateOver
    {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
    {D : ∀ s, Set (U.Carrier s)}
    (hq : HasDefinableFormulaSections (liftedSubsetParameter U D) q) (θ : FormulaSchema Γ) :
    IsDefinablePredicateOver U.toPrestructure D θ.domain (θ.sectionValue q) := by
  refine ⟨{ toFun := θ.sectionValue q, exists_formula_uniformly_close := ?_ }, rfl⟩
  intro ε hε
  obtain ⟨ψ, hψ⟩ := hq θ hε
  refine ⟨ψ.reindexParameters (fun _ name => name.down), ?_⟩
  intro tuple
  rw [ParameterizedFormula.value_reindexParameters]
  exact hψ tuple

/-- For a countable signature, definitions over actual acl(E) force a real
or imaginary canonical stabilizer family into acl(E), with no bound on E,
acl(E), or the family. Countable dense rational tests supply a small support. -/
theorem stabilizerBase_subset_algebraicClosure_of_algebraicDefinable_type
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (E S : ∀ s, Set (U.Carrier s))
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S)
    (hdefs : HasDefinableFormulaSections (liftedSubsetParameter U (algebraicClosure U E)) q) :
    ∀ s, S s ⊆ algebraicClosure U E s := by
  apply stabilizerFamily_subset_algebraicClosure_of_countable_definitions hsat hhom hκ
    (fun θ : RationalFormulaSchema Γ => θ.arity) (fun θ => θ.domain)
    (fun θ => θ.toFormulaSchema.sectionValue q) E S
  · intro θ
    exact hdefs.section_isDefinablePredicateOver θ.toFormulaSchema
  · intro σ hpreserved
    exact (hS σ).mp ((preserves_rationalFormulaSections_iff q σ).mp hpreserved)

/-- The same closure-size-free descent holds for countable indexed types. -/
theorem indexedStabilizerBase_subset_algebraicClosure_of_algebraicDefinable_type
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (E S : ∀ s, Set (U.Carrier s))
    {I : Type z} [Countable I] {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S)
    (hdefs : ∀ n indices, HasDefinableFormulaSections
      (liftedSubsetParameter U (algebraicClosure U E)) (q.finiteType n indices)) :
    ∀ s, S s ⊆ algebraicClosure U E s := by
  apply stabilizerFamily_subset_algebraicClosure_of_countable_definitions hsat hhom hκ
    (fun θ : IndexedRationalFormulaSchema sorts => θ.formula.arity) (fun θ => θ.formula.domain)
    (fun θ => θ.formula.toFormulaSchema.sectionValue (q.finiteType θ.arity θ.indices)) E S
  · intro θ
    exact (hdefs θ.arity θ.indices).section_isDefinablePredicateOver θ.formula.toFormulaSchema
  · intro σ hpreserved
    apply (hS σ).mp
    intro n indices
    apply (preserves_rationalFormulaSections_iff (q.finiteType n indices) σ).mp
    intro θ tuple
    exact hpreserved ⟨n, indices, θ⟩ tuple

/-- With a small stabilizer family in a stable countable signature, definitions
over actual acl(E) are equivalent to algebraicity of that family over E.
Neither E nor its actual algebraic closure needs to be small. -/
theorem algebraicDefinable_iff_stabilizerBase_subset_algebraicClosure
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (E S : ∀ s, Set (U.Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U S s) < κ)
    {n : ℕ} {Γ : Context L n} (q : OverModel U.toPrestructure Γ)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ φ : ParameterizedFormula L U.Carrier Γ,
        q.1 (φ.reindexParameters (fun s p => σ s p)) = q.1 φ) ↔ σ.Fixes S) :
    HasDefinableFormulaSections (liftedSubsetParameter U (algebraicClosure U E)) q ↔
      ∀ s, S s ⊆ algebraicClosure U E s := by
  refine ⟨stabilizerBase_subset_algebraicClosure_of_algebraicDefinable_type hsat hhom hκ E S q hS, ?_⟩
  intro hsub
  have hinv : IsInvariantOver (liftedSubsetParameter U S) q := by
    intro σ hfix φ
    exact (hS σ).mpr (fun s point hp => hfix s (ULift.up ⟨point, hp⟩)) φ
  have hdefs := hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hκ.le hsmall hinv
  exact hdefs.reindexParameters
    (fun s name => ULift.up ⟨name.down.1, hsub s name.down.2⟩) (fun _ _ => rfl)

/-- A countable indexed type has the same equivalence for every mixed base E,
using only smallness of its common stabilizer family. -/
theorem indexedAlgebraicDefinable_iff_stabilizerBase_subset_algebraicClosure
    [Countable L.SortType] [Countable L.FunctionSymbol] [Countable L.PredicateSymbol]
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure)
    (E S : ∀ s, Set (U.Carrier s))
    (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U S s) < κ)
    {I : Type z} [Countable I] {sorts : I → L.SortType} (q : IndexedGlobalType U.toPrestructure sorts)
    (hS : ∀ σ : Isomorphism U.toPrestructure U.toPrestructure,
      (∀ n indices (φ : ParameterizedFormula L U.Carrier (sorts ∘ indices)),
        (q.finiteType n indices).1 (φ.reindexParameters (fun s p => σ s p)) =
          (q.finiteType n indices).1 φ) ↔ σ.Fixes S) :
    (∀ n indices, HasDefinableFormulaSections (liftedSubsetParameter U (algebraicClosure U E))
      (q.finiteType n indices)) ↔ ∀ s, S s ⊆ algebraicClosure U E s := by
  refine ⟨indexedStabilizerBase_subset_algebraicClosure_of_algebraicDefinable_type
    hsat hhom hκ E S q hS, ?_⟩
  intro hsub n indices
  have hinv : IsInvariantOver (liftedSubsetParameter U S) (q.finiteType n indices) := by
    intro σ hfix φ
    exact (hS σ).mpr (fun s point hp => hfix s (ULift.up ⟨point, hp⟩)) n indices φ
  have hdefs := hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hκ.le hsmall hinv
  exact hdefs.reindexParameters
    (fun s name => ULift.up ⟨name.down.1, hsub s name.down.2⟩) (fun _ _ => rfl)

end

end ContinuousLogic.CompleteTypeSpace
