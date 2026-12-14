import ContinuousLogic.Types.Realization

/-! Completing finitely satisfiable partial types and a complete-type saturation criterion. -/

namespace ContinuousLogic

noncomputable section

open Filter

universe u v w x z

variable {L : Signature.{u, v, w}}

/-- Every finitely satisfiable finite-tuple partial type extends to a complete type-space
point. Finite-fragment witnesses and a completed ultrapower supply the extension. -/
theorem TuplePartialType.FinitelySatisfiableIn.exists_completeTypeSpace
    {M : Prestructure.{u, v, w, x} L} {Names : L.SortType → Type z}
    {n : ℕ} {domain : Context L n} {parameter : ∀ s, Names s → M.Carrier s}
    {partialType : TuplePartialType L Names domain}
    (hfinite : partialType.FinitelySatisfiableIn M parameter) :
    ∃ q : CompleteTypeSpace M parameter domain,
      partialType ⊆ CompleteTypeProfile.conditionType q.1 := by
  classical
  let Index := Finset (ParameterizedFormulaCondition L Names domain)
  have hfragment (fragment : Index) :
      ∃ tuple : M.Assignment domain,
        ∀ condition ∈ fragment, condition ∈ partialType → condition.SatisfiedBy M parameter tuple := by
    obtain ⟨tuple, htuple⟩ := hfinite (fragment.filter fun condition => condition ∈ partialType)
      (by intro condition hc; exact (Finset.mem_filter.mp hc).2)
    exact ⟨tuple, fun condition hc hp => htuple condition (Finset.mem_filter.mpr ⟨hc, hp⟩)⟩
  choose tuples htuples using hfragment
  let V : Ultrafilter Index := Ultrafilter.of (atTop : Filter Index)
  let Power := Structure.toPrestructure (ReducedProduct.completedReducedProduct V (fun _ : Index => M))
  let raw := ReducedProduct.rawPrestructure V (fun _ : Index => M)
  let tuplePower : (Power).Assignment domain :=
    (raw).completionEmbedding.mapAssignment (fun i index => tuples index i)
  let embedding := ReducedProduct.diagonalCompletedElementaryEmbedding V M
  let q : CompleteTypeSpace M parameter domain :=
    CompleteTypeSpace.typeOfElementaryExtension (parameter := parameter) embedding tuplePower
  refine ⟨q, ?_⟩
  intro condition hcondition
  have hmem : ∀ᶠ fragment : Index in (atTop : Filter Index), condition ∈ fragment :=
    (eventually_ge_atTop ({condition} : Index)).mono
      (fun fragment hfragment => hfragment (Finset.mem_singleton_self condition))
  have hmemV : ∀ᶠ fragment : Index in V, condition ∈ fragment :=
    (Ultrafilter.of_le (atTop : Filter Index)) hmem
  have heventually : ∀ᶠ fragment : Index in V,
      condition.SatisfiedBy M parameter (tuples fragment) :=
    hmemV.mono (fun fragment hc => htuples fragment condition hc hcondition)
  have hreal := ParameterizedFormulaCondition.satisfiedBy_completedReducedProduct_of_eventually
    V M parameter condition tuples heventually
  change condition ∈ CompleteTypeProfile.conditionType
    (realizedCompleteTypeProfile Power (fun s p => embedding s (parameter s p)) tuplePower)
  rw [CompleteTypeProfile.conditionType_realizedCompleteTypeProfile]
  exact hreal

/-- Realizing all complete type-space points over every small named family suffices for
full finite-tuple partial-type saturation. No completeness or stability assumption is used. -/
theorem isSaturated_of_realizedType_surjective
    {M : Prestructure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    (hrealized : ∀ (Names : L.SortType → Type (max u v w x))
      (parameter : ∀ s, Names s → M.Carrier s),
      Cardinal.mk (Σ s, Names s) < κ → ∀ (n : ℕ) (domain : Context L n),
        Function.Surjective (CompleteTypeSpace.realizedType M parameter :
          M.Assignment domain → CompleteTypeSpace M parameter domain)) :
    IsSaturated M κ := by
  intro Names parameter hNames n domain partialType hfinite
  obtain ⟨q, hq⟩ := hfinite.exists_completeTypeSpace
  obtain ⟨tuple, htuple⟩ := hrealized Names parameter hNames n domain q
  refine ⟨tuple, ?_⟩
  intro condition hcondition
  change condition ∈ TuplePartialType.completeType M parameter tuple
  rw [← CompleteTypeProfile.conditionType_realizedCompleteTypeProfile]
  have hprofile : realizedCompleteTypeProfile M parameter tuple = q.1 := congrArg Subtype.val htuple
  rw [hprofile]
  exact hq hcondition

end

end ContinuousLogic
