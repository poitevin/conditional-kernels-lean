import ConditionalKernelsNondividing.MixedSectionDetermination
import ConditionalKernelsNondividing.CanonicalParameterDefinitions
import ConditionalKernelsNondividing.LocalSectionDefinitionDescent

/-! Each mixed section has an actual countable support inside the canonical
parameter family. Local stable descent therefore defines every mixed section
without a cardinal bound on the family of semantic formula schemas. -/

namespace ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation

open CountableDefinableMetricQuotientFamily Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}
  (R : CanonicalBaseRepresentation q)

local notation "V" => expandStructure R.schema U R.distances R.approximates

variable (θ : FormulaSchema (L := signature R.schema) (Sum.inl ∘ Γ))

/-- The actual codes of the countable real translations of this section. -/
def mixedSectionSupport (s : (signature R.schema).SortType) : Set ((V).Carrier s) :=
  {a | ∃ k : ℕ,
    (⟨.inr (realSectionTranslation R.schema θ k),
      R.canonicalParameter (realSectionTranslation R.schema θ k)⟩ : Σ t, (V).Carrier t) = ⟨s, a⟩}

theorem canonicalParameter_mem_mixedSectionSupport (k : ℕ) :
    R.canonicalParameter (realSectionTranslation R.schema θ k) ∈
      R.mixedSectionSupport θ (.inr (realSectionTranslation R.schema θ k)) := ⟨k, rfl⟩

theorem mixedSectionSupport_subset_canonicalFamily :
    ∀ s, R.mixedSectionSupport θ s ⊆ R.canonicalParameterFamily s := by
  rintro s a ⟨k, he⟩
  cases he
  exact mem_singleton _

theorem countable_mixedSectionSupport_names :
    Countable (Σ s, LiftedSubsetNames V (R.mixedSectionSupport θ) s) := by
  let send (k : ℕ) : Σ s, LiftedSubsetNames V (R.mixedSectionSupport θ) s :=
    ⟨.inr (realSectionTranslation R.schema θ k),
      ULift.up ⟨R.canonicalParameter (realSectionTranslation R.schema θ k),
        R.canonicalParameter_mem_mixedSectionSupport θ k⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨s, ⟨⟨a, k, he⟩⟩⟩
    cases he
    exact ⟨k, rfl⟩
  exact hsurj.countable

/-- Fixing only this section's countably many actual codes suffices, even
for arbitrary expanded automorphisms and completed mixed parameter tuples. -/
theorem sectionValue_eq_of_fixes_mixedSectionSupport
    (hstable : HasStableFormulas U.toPrestructure)
    (τ : Isomorphism (V).toPrestructure (V).toPrestructure)
    (hτ : τ.Fixes (R.mixedSectionSupport θ))
    (b : (V).Assignment θ.domain) :
    θ.sectionValue R.interpretedType (τ.toEmbedding.mapAssignment b) =
      θ.sectionValue R.interpretedType b := by
  let σ := restrictAutomorphism R.schema R.distances R.approximates τ
  have hlift : R.liftAutomorphism σ = τ :=
    mapAutomorphism_restrictAutomorphism R.schema R.distances R.approximates
      R.distances_isPseudometric τ
  have hreal (k : ℕ) (a : U.Assignment (realSectionTranslation R.schema θ k).domain) :
      (realSectionTranslation R.schema θ k).sectionValue
        (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) a =
      (realSectionTranslation R.schema θ k).sectionValue q a := by
    have hcode : R.liftAutomorphism σ (.inr (realSectionTranslation R.schema θ k))
        (R.canonicalParameter (realSectionTranslation R.schema θ k)) =
        R.canonicalParameter (realSectionTranslation R.schema θ k) := by
      rw [hlift]
      exact hτ _ _ (R.canonicalParameter_mem_mixedSectionSupport θ k)
    have he := (R.fixes_canonicalParameter_iff σ _).mp hcode a
    rw [FormulaSchema.sectionValue_mapAssignment] at he
    simpa only [FormulaSchema.sectionValue, pullbackAlong_val,
      CompleteTypeProfile.restrictParameters] using he
  have he := mixedSection_eq_of_realTranslations_eq R.schema R.distances R.approximates
    R.distances_isPseudometric θ hstable
    (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) q hreal b
  rw [interpretType_pullbackAlong_automorphism] at he
  change θ.sectionValue
    (pullbackAlong (ElementaryEmbedding.ofIsomorphism (R.liftAutomorphism σ))
      R.interpretedType) b = _ at he
  rw [hlift] at he
  calc
    _ = R.interpretedType.1
        ((θ.formula.reindexParameters (fun _ v => v.lookup b)).reindexParameters
          (fun s a => τ s a)) := θ.sectionValue_mapAssignment R.interpretedType τ b
    _ = _ := by
      simpa only [FormulaSchema.sectionValue, pullbackAlong_val,
        CompleteTypeProfile.restrictParameters] using he

/-- All mixed sections descend through their own countable supports.
The entire canonical family need not be small. -/
theorem hasDefinableFormulaSections_interpretedType_without_schemaBound
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure) :
    HasDefinableFormulaSections (liftedSubsetParameter V R.canonicalParameterFamily)
      R.interpretedType := by
  intro θ ε hε
  have hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V (R.mixedSectionSupport θ) s) <
      κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (R.countable_mixedSectionSupport_names θ)).trans_lt hκ
  obtain ⟨φ, hφ⟩ := θ.exists_baseDefinition_of_section_invariant
    (hasStableFormulas_expand R.schema R.distances R.approximates R.distances_isPseudometric hstable)
    (R.isSaturated_expansion hsat hκ) (R.isStronglyHomogeneous_expansion hsat hhom hκ)
    hκ.le hsmall
    R.interpretedType (R.sectionValue_eq_of_fixes_mixedSectionSupport θ hstable) hε
  refine ⟨φ.reindexParameters (subsetNameInclusion
    (R.mixedSectionSupport_subset_canonicalFamily θ)), fun b => ?_⟩
  simpa only [ParameterizedFormula.value_reindexParameters,
    subsetNameInclusion, liftedSubsetParameter] using hφ b

end
end ContinuousLogic.CompleteTypeSpace.CanonicalBaseRepresentation
