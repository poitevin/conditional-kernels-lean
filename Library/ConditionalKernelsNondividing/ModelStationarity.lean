import ConditionalKernelsNondividing.ModelInvariantExtensions

/-! Elementary submodels supply the existence hypothesis for stationary extensions. -/

namespace ContinuousLogic.CompleteTypeSpace

open Set

noncomputable section

universe u v w x y

variable {L : Signature.{u, v, w}} {N : Prestructure.{u, v, w, y} L}
  {U : Structure.{u, v, w, x} L}

local notation "U₀" => Structure.toPrestructure U

/-- The typed parameter set which is the image of an elementary submodel. -/
def elementaryModelBase (e : ElementaryEmbedding N U₀) (s : L.SortType) : Set (U.Carrier s) :=
  range (e s)

variable (e : ElementaryEmbedding N U.toPrestructure)

private def modelName (s : L.SortType) (p : LiftedSubsetNames U (elementaryModelBase e) s) : N.Carrier s :=
  Classical.choose p.down.property

private theorem modelName_image (s : L.SortType) (p : LiftedSubsetNames U (elementaryModelBase e) s) :
    e s (modelName e s p) = liftedSubsetParameter U (elementaryModelBase e) s p :=
  Classical.choose_spec p.down.property

/-- The finite-satisfiability construction gives invariant extensions over the typed image
of any elementary submodel. -/
theorem hasInvariantExtensions_elementaryModelBase : HasInvariantExtensions U (elementaryModelBase e) := by
  intro n Γ b
  let p := pullbackAlong e (realizedType U₀ (fun _ p => p) b)
  obtain ⟨q, _, hq, hp⟩ := exists_invariantExtension_of_elementaryEmbedding e p
  refine ⟨q, ?_, ?_⟩
  · intro σ hσ
    apply hq σ
    intro s a
    exact hσ s (ULift.up ⟨e s a, ⟨a, rfl⟩⟩)
  · apply CompleteTypeSpace.ext
    intro φ
    let ψ := φ.reindexParameters (modelName e)
    have hformula : ψ.reindexParameters (fun s a => e s a) =
        φ.reindexParameters (liftedSubsetParameter U (elementaryModelBase e)) := by
      rw [reindexParameters_reindexParameters]
      exact congrArg φ.reindexParameters (funext fun s => funext (modelName_image e s))
    have hv := congrFun (congrArg Subtype.val hp) ψ
    rw [pullbackAlong_val] at hv
    dsimp only [p] at hv
    rw [pullbackAlong_val] at hv
    change q.1 (ψ.reindexParameters (fun s a => e s a)) =
      (realizedType U₀ (fun _ p => p) b).1 (ψ.reindexParameters (fun s a => e s a)) at hv
    rw [hformula] at hv
    simpa only [realizedType_apply, ParameterizedFormula.value_reindexParameters] using hv

section Stable

variable {κ : Cardinal.{max u v w x}} {n : ℕ} {Γ : Context L n}
  (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
  (hκ : Cardinal.aleph0 ≤ κ)
  (hsmall : Cardinal.mk (Σ s, LiftedSubsetNames U (elementaryModelBase e) s) < κ)
  (hstable : HasStableFormulas U.toPrestructure)

local notation "base" => liftedSubsetParameter U (elementaryModelBase e)

include hsat hhom hκ hsmall hstable in
/-- Every complete type over a small elementary submodel has a unique invariant global extension. -/
theorem existsUnique_invariantExtension_elementaryModelBase (p : CompleteTypeSpace U₀ base Γ) :
    ∃! q : OverModel U₀ Γ, IsInvariantOver base q ∧
      parameterRestriction base U₀ (fun _ a => a) q = p :=
  existsUnique_invariantExtension hsat hhom hκ hsmall hstable
    (hasInvariantExtensions_elementaryModelBase e) p

/-- The invariant extension operation over a small elementary submodel is continuous. -/
def elementaryModelExtensionHomeomorph :
    InvariantTypes U (elementaryModelBase e) Γ ≃ₜ CompleteTypeSpace U₀ base Γ :=
  invariantExtensionHomeomorph hsat hhom hκ hsmall hstable (hasInvariantExtensions_elementaryModelBase e)

include hsat hhom hκ hsmall hstable in
/-- Over a small elementary submodel of a stable saturated homogeneous model, a global type
is invariant exactly when it is finitely satisfiable in the submodel. -/
theorem isInvariantOver_iff_finitelySatisfiable_elementaryModelBase (q : OverModel U₀ Γ) :
    IsInvariantOver base q ↔ FinitelySatisfiableIn (fun s a => e s a) q := by
  refine ⟨?_, fun hq => ?_⟩
  · intro hq
    obtain ⟨r, hrFS, hr, heq⟩ := exists_invariantExtension_of_elementaryEmbedding e (pullbackAlong e q)
    have hrbase : IsInvariantOver base r := by
      intro σ hσ
      apply hr σ
      intro s a
      exact hσ s (ULift.up ⟨e s a, ⟨a, rfl⟩⟩)
    have hrestrict : parameterRestriction base U₀ (fun _ a => a) r =
        parameterRestriction base U₀ (fun _ a => a) q := by
      apply CompleteTypeSpace.ext
      intro φ
      let ψ := φ.reindexParameters (modelName e)
      have hv := congrFun (congrArg Subtype.val heq) ψ
      rw [pullbackAlong_val, pullbackAlong_val] at hv
      change r.1 (ψ.reindexParameters (fun s a => e s a)) =
        q.1 (ψ.reindexParameters (fun s a => e s a)) at hv
      have hformula : ψ.reindexParameters (fun s a => e s a) = φ.reindexParameters base := by
        rw [reindexParameters_reindexParameters]
        exact congrArg φ.reindexParameters (funext fun s => funext (modelName_image e s))
      rw [hformula] at hv
      exact hv
    have hrq := eq_of_invariant_of_restriction_eq_of_stable hsat hhom hκ hsmall hstable
      (HasInvariantExtensions.exists_definableExtension hsat hhom hκ hsmall hstable
        (hasInvariantExtensions_elementaryModelBase e)) hrbase hq hrestrict
    exact hrq ▸ hrFS
  · intro σ hσ
    apply hq.isInvariantOver σ
    intro s a
    exact hσ s (ULift.up ⟨e s a, ⟨a, rfl⟩⟩)

end Stable

end

end ContinuousLogic.CompleteTypeSpace
