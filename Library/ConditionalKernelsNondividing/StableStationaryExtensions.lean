import ConditionalKernelsNondividing.StableTypeDefinability

/-! Stationary extension maps from existence of invariant extensions over a small base. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z

variable {L : Signature.{u, v, w}} {n : ℕ} {Γ : Context L n}
  {M : Prestructure.{u, v, w, x} L} {Names : L.SortType → Type z}
  {parameter : ∀ s, Names s → M.Carrier s}

/-- Definable formula sections make a global type invariant over their parameters. -/
theorem HasDefinableFormulaSections.isInvariantOver {p : OverModel M Γ}
    (hp : HasDefinableFormulaSections parameter p) : IsInvariantOver parameter p := by
  intro σ hσ
  apply (preserves_formulaSections_iff p σ).mp
  intro θ b
  exact (θ.sectionDefinition p hp).apply_mapAssignment_eq_of_isomorphism σ hσ b

variable {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
  {D : ∀ s, Set (U.Carrier s)}

local notation "U₀" => Structure.toPrestructure U
local notation "base" => liftedSubsetParameter U D
local notation "restrictToBase" => parameterRestriction base U₀ (fun _ a => a)

/-- Every finite tuple type over the base has a global extension invariant over that base. -/
def HasInvariantExtensions (model : Structure.{u, v, w, x} L) (A : ∀ s, Set (model.Carrier s)) : Prop :=
  ∀ (m : ℕ) (Δ : Context L m) (b : model.toPrestructure.Assignment Δ),
    ∃ r : OverModel model.toPrestructure Δ, IsInvariantOver (liftedSubsetParameter model A) r ∧
      parameterRestriction (liftedSubsetParameter model A) model.toPrestructure (fun _ a => a) r =
        realizedType model.toPrestructure (liftedSubsetParameter model A) b

variable (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
  (hκ : Cardinal.aleph0 ≤ κ) (hD : Cardinal.mk (Σ s, LiftedSubsetNames U D s) < κ)
  (hstable : HasStableFormulas U.toPrestructure) (hexists : HasInvariantExtensions U D)

include hsat hhom hκ hD hstable in
/-- Over a small base in a stable saturated homogeneous model, invariance and definability agree. -/
theorem isInvariantOver_iff_hasDefinableFormulaSections {p : OverModel U₀ Γ} :
    IsInvariantOver base p ↔ HasDefinableFormulaSections base p :=
  ⟨hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hκ hD,
    HasDefinableFormulaSections.isInvariantOver⟩

include hsat hhom hκ hD hstable hexists in
theorem HasInvariantExtensions.exists_definableExtension (m : ℕ) (Δ : Context L m)
    (b : (U₀).Assignment Δ) :
    ∃ r : OverModel U₀ Δ, HasDefinableFormulaSections base r ∧ restrictToBase r = realizedType U₀ base b := by
  obtain ⟨r, hr, hb⟩ := hexists m Δ b
  exact ⟨r, hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hκ hD hr, hb⟩

include hsat hhom hκ hD hstable hexists in
/-- Every complete type over the base has exactly one global invariant extension. -/
theorem existsUnique_invariantExtension (p : CompleteTypeSpace U₀ base Γ) :
    ∃! q : OverModel U₀ Γ, IsInvariantOver base q ∧ restrictToBase q = p := by
  obtain ⟨b, hb⟩ := realizedType_surjective_of_isSaturated hsat base hD p
  obtain ⟨q, hq, hqb⟩ := hexists n Γ b
  refine ⟨q, ⟨hq, hqb.trans hb⟩, ?_⟩
  intro r hr
  exact eq_of_invariant_of_restriction_eq_of_stable hsat hhom hκ hD hstable
    (HasInvariantExtensions.exists_definableExtension hsat hhom hκ hD hstable hexists)
    hr.1 hq (hr.2.trans (hqb.trans hb).symm)

/-- The compact space of global types invariant over the base. -/
abbrev InvariantTypes (model : Structure.{u, v, w, x} L) (A : ∀ s, Set (model.Carrier s)) (Δ : Context L n) :=
  {q : OverModel model.toPrestructure Δ // IsInvariantOver (liftedSubsetParameter model A) q}

instance : CompactSpace (InvariantTypes U D Γ) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_isInvariantOver (Γ := Γ) base).isCompact

/-- Restriction identifies invariant global types homeomorphically with all types over the base. -/
def invariantExtensionHomeomorph : InvariantTypes U D Γ ≃ₜ CompleteTypeSpace U₀ base Γ := by
  let restriction : InvariantTypes U D Γ → CompleteTypeSpace U₀ base Γ := fun q => restrictToBase q.val
  have hinj : Function.Injective restriction := by
    intro q r heq
    apply Subtype.ext
    exact eq_of_invariant_of_restriction_eq_of_stable hsat hhom hκ hD hstable
      (HasInvariantExtensions.exists_definableExtension hsat hhom hκ hD hstable hexists)
      q.property r.property heq
  have hsurj : Function.Surjective restriction := by
    intro p
    obtain ⟨q, hq, _⟩ := existsUnique_invariantExtension hsat hhom hκ hD hstable hexists p
    exact ⟨⟨q, hq.1⟩, hq.2⟩
  have hcontinuous : Continuous restriction :=
    (continuous_parameterRestriction base U₀ (fun _ a => a)).comp continuous_subtype_val
  exact (Equiv.ofBijective restriction ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcontinuous
    hcontinuous.isClosedMap

/-- Choose the stationary global extension of a complete type over the base. -/
def invariantExtension (p : CompleteTypeSpace U₀ base Γ) : OverModel U₀ Γ :=
  (invariantExtensionHomeomorph hsat hhom hκ hD hstable hexists).symm p |>.val

theorem invariantExtension_isInvariant (p : CompleteTypeSpace U₀ base Γ) :
    IsInvariantOver base (invariantExtension hsat hhom hκ hD hstable hexists p) :=
  ((invariantExtensionHomeomorph hsat hhom hκ hD hstable hexists).symm p).property

@[simp]
theorem restrict_invariantExtension (p : CompleteTypeSpace U₀ base Γ) :
    restrictToBase (invariantExtension hsat hhom hκ hD hstable hexists p) = p :=
  (invariantExtensionHomeomorph hsat hhom hκ hD hstable hexists).apply_symm_apply p

theorem continuous_invariantExtension :
    Continuous (invariantExtension (Γ := Γ) hsat hhom hκ hD hstable hexists) :=
  continuous_subtype_val.comp (invariantExtensionHomeomorph hsat hhom hκ hD hstable hexists).symm.continuous

/-- The stationary extension is definable over its base. -/
theorem invariantExtension_hasDefinableFormulaSections (p : CompleteTypeSpace U₀ base Γ) :
    HasDefinableFormulaSections base (invariantExtension hsat hhom hκ hD hstable hexists p) :=
  hasDefinableFormulaSections_of_invariant_of_stable hstable hsat hhom hκ hD
    (invariantExtension_isInvariant hsat hhom hκ hD hstable hexists p)

include hsat hhom hκ hD hstable hexists in
/-- The stationarity bridge uses only existence of invariant parameter-type extensions
together with stable formulas and the exact-condition extension criterion. -/
theorem existsUnique_nondividingExtension_of_invariantExtensions
    (hcountable : Cardinal.aleph0 < κ)
    {A B : ∀ s, Set (U.Carrier s)} (hAD : ∀ s, A s ⊆ D s) (hAB : ∀ s, A s ⊆ B s)
    (hA : Cardinal.mk (Σ s, LiftedSubsetNames U A s) < κ)
    (hB : Cardinal.mk (Σ s, LiftedSubsetNames U B s) < κ)
    (hpreserved : ∀ σ : Isomorphism U₀ U₀, σ.Fixes A → ∀ s a, a ∈ D s → σ s a ∈ D s)
    (criterion : ExactValueInvariantExtensionCriterion (U := U) (liftedSubsetParameter U A) base Γ)
    {q : OverModel U₀ Γ} (hq : IsInvariantOver (liftedSubsetParameter U A) q) :
    ∃! p : CompleteTypeSpace U₀ (liftedSubsetParameter U B) Γ,
      subsetRestriction hAB p = parameterRestriction (liftedSubsetParameter U A) U₀ (fun _ a => a) q ∧
        DoesNotDivideOverInExtensions (U := U) (liftedSubsetParameter U A) p :=
  existsUnique_nondividingExtension_of_stable hsat hhom hcountable hAD hAB hA hD hB hpreserved
    criterion hstable (HasInvariantExtensions.exists_definableExtension hsat hhom hκ hD hstable hexists) hq

end

end ContinuousLogic.CompleteTypeSpace
