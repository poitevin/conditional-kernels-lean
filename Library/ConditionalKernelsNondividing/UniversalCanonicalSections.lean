import ConditionalKernelsNondividing.MixedSectionCanonicalSupport
import ConditionalKernelsNondividing.CountableImaginaryFamily

/-! Full mixed-section definitions in the SAME universal countable imaginary
expansion for every real global type. The ambient family does not depend on
the type or its selected canonical representations. -/

namespace ContinuousLogic.CountableImaginaryFamily

open CompleteTypeSpace CountableDefinableMetricQuotientFamily Set

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}} {U : Structure.{u, v, w, x} L}
  {n : ℕ} {Γ : Context L n} {q : OverModel U.toPrestructure Γ}

local notation "F" => family U.toPrestructure
local notation "δ" => distances U.toPrestructure
local notation "h" => approximates U.toPrestructure
local notation "hδ" => isPseudometric U.toPrestructure
local notation "V" => expandStructure F U δ h

/-- The universal expansion inherits saturation at the source cardinal. -/
theorem isSaturated_expansion {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ) :
    IsSaturated (V).toPrestructure κ := by
  simpa only [Cardinal.lift_id] using isSaturated_expand F hsat hκ δ h hδ

/-- Its strong homogeneity is also derived from the source. -/
theorem isStronglyHomogeneous_expansion {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hhom : IsStronglyHomogeneous U κ)
    (hκ : Cardinal.aleph0 < κ) : IsStronglyHomogeneous V κ := by
  simpa only [Cardinal.lift_id] using isStronglyHomogeneous_expand F hsat hhom hκ δ h hδ

variable (R : CanonicalBaseRepresentation q)

/-- The actual universal sort containing a given section's canonical code. -/
def canonicalIndex (α : FormulaSchema Γ) : QuotientData U.toPrestructure :=
  ofPredicate (R α).schema (R α).predicates (R α).approximates

def canonicalCode (α : FormulaSchema Γ) : (V).Carrier (.inr (canonicalIndex R α)) :=
  representedPredicateCode (R α)

/-- All of this type's canonical codes in the fixed universal expansion. -/
def canonicalFamily (s : (signature F).SortType) : Set ((V).Carrier s) :=
  {a | ∃ α : FormulaSchema Γ,
    (⟨.inr (canonicalIndex R α), canonicalCode R α⟩ : Σ t, (V).Carrier t) = ⟨s, a⟩}

/-- Only countably many universal codes are needed for this mixed section. -/
def sectionSupport (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ))
    (s : (signature F).SortType) : Set ((V).Carrier s) :=
  {a | ∃ k : ℕ,
    (⟨.inr (canonicalIndex R (realSectionTranslation F θ k)),
      canonicalCode R (realSectionTranslation F θ k)⟩ : Σ t, (V).Carrier t) = ⟨s, a⟩}

theorem code_mem_sectionSupport (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ)) (k : ℕ) :
    canonicalCode R (realSectionTranslation F θ k) ∈
      sectionSupport R θ (.inr (canonicalIndex R (realSectionTranslation F θ k))) := ⟨k, rfl⟩

theorem sectionSupport_subset_canonicalFamily
    (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ)) :
    ∀ s, sectionSupport R θ s ⊆ canonicalFamily R s := by
  rintro s a ⟨k, he⟩
  exact ⟨realSectionTranslation F θ k, he⟩

theorem countable_sectionSupport_names
    (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ)) :
    Countable (Σ s, LiftedSubsetNames V (sectionSupport R θ) s) := by
  let send (k : ℕ) : Σ s, LiftedSubsetNames V (sectionSupport R θ) s :=
    ⟨.inr (canonicalIndex R (realSectionTranslation F θ k)),
      ULift.up ⟨canonicalCode R (realSectionTranslation F θ k), code_mem_sectionSupport R θ k⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨s, ⟨⟨a, k, he⟩⟩⟩
    cases he
    exact ⟨k, rfl⟩
  exact hsurj.countable

/-- Section invariance is derived for arbitrary actual automorphisms of
the fixed universal expansion, on every completed parameter tuple. -/
theorem sectionValue_eq_of_fixes_sectionSupport
    (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ))
    (hstable : HasStableFormulas U.toPrestructure)
    (τ : Isomorphism (V).toPrestructure (V).toPrestructure)
    (hτ : τ.Fixes (sectionSupport R θ)) (b : (V).Assignment θ.domain) :
    θ.sectionValue (interpretType F δ h hδ q) (τ.toEmbedding.mapAssignment b) =
      θ.sectionValue (interpretType F δ h hδ q) b := by
  let σ := restrictAutomorphism F δ h τ
  have hlift : mapAutomorphism U.toPrestructure σ = τ :=
    mapAutomorphism_restrictAutomorphism F δ h hδ τ
  have hreal (k : ℕ) (a : U.Assignment (realSectionTranslation F θ k).domain) :
      (realSectionTranslation F θ k).sectionValue
        (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) a =
      (realSectionTranslation F θ k).sectionValue q a := by
    have hcode : mapAutomorphism U.toPrestructure σ
        (.inr (canonicalIndex R (realSectionTranslation F θ k)))
        (canonicalCode R (realSectionTranslation F θ k)) =
        canonicalCode R (realSectionTranslation F θ k) := by
      rw [hlift]
      exact hτ _ _ (code_mem_sectionSupport R θ k)
    have he := (fixes_representedPredicateCode_iff (R (realSectionTranslation F θ k)) σ).mp hcode a
    rw [FormulaSchema.sectionValue_mapAssignment] at he
    simpa only [FormulaSchema.sectionValue, pullbackAlong_val,
      CompleteTypeProfile.restrictParameters] using he
  have he := mixedSection_eq_of_realTranslations_eq F δ h hδ θ hstable
    (pullbackAlong (ElementaryEmbedding.ofIsomorphism σ) q) q hreal b
  rw [interpretType_pullbackAlong_automorphism] at he
  change θ.sectionValue (pullbackAlong
    (ElementaryEmbedding.ofIsomorphism (mapAutomorphism U.toPrestructure σ))
    (interpretType F δ h hδ q)) b = _ at he
  rw [hlift] at he
  calc
    _ = (interpretType F δ h hδ q).1
        ((θ.formula.reindexParameters (fun _ v => v.lookup b)).reindexParameters
          (fun s a => τ s a)) := θ.sectionValue_mapAssignment _ τ b
    _ = _ := by
      simpa only [FormulaSchema.sectionValue, pullbackAlong_val,
        CompleteTypeProfile.restrictParameters] using he

/-- Every mixed section is definable over actual canonical codes in the
SAME universal expansion. No schema-family size bound is imposed. -/
theorem hasDefinableFormulaSections_canonicalFamily
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hhom : IsStronglyHomogeneous U κ) (hκ : Cardinal.aleph0 < κ)
    (hstable : HasStableFormulas U.toPrestructure) :
    HasDefinableFormulaSections (liftedSubsetParameter V (canonicalFamily R))
      (interpretType F δ h hδ q) := by
  intro θ ε hε
  have hsmall : Cardinal.mk (Σ s, LiftedSubsetNames V (sectionSupport R θ) s) < κ :=
    (Cardinal.mk_le_aleph0_iff.mpr (countable_sectionSupport_names R θ)).trans_lt hκ
  obtain ⟨φ, hφ⟩ := θ.exists_baseDefinition_of_section_invariant
    (hasStableFormulas_expand F δ h hδ hstable)
    (isSaturated_expansion hsat hκ) (isStronglyHomogeneous_expansion hsat hhom hκ)
    hκ.le hsmall (interpretType F δ h hδ q)
    (sectionValue_eq_of_fixes_sectionSupport R θ hstable) hε
  refine ⟨φ.reindexParameters (subsetNameInclusion
    (sectionSupport_subset_canonicalFamily R θ)), fun b => ?_⟩
  simpa only [ParameterizedFormula.value_reindexParameters,
    subsetNameInclusion, liftedSubsetParameter] using hφ b

end
end ContinuousLogic.CountableImaginaryFamily
