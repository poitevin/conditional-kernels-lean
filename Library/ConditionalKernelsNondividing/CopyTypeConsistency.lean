import ConditionalKernelsNondividing.FiniteNondividingTests

/-! Simultaneous consistency of arbitrary indexed copies as ONE complete
type over the literal family of all copied names. -/

namespace ContinuousLogic.CompleteTypeSpace

noncomputable section

universe u v w x z t

variable {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
  {Names : L.SortType → Type z} {ι : Type t}
  {n : ℕ} {Γ : Context L n}

/-- Simultaneous realization of EVERY indexed copy is equivalent to a
single complete type over ALL copied names, with exact profile restrictions.
No indiscernibility, saturation or cardinality premise is needed. -/
theorem exists_realizingCopies_iff_exists_completeCopyType
    (profile : CompleteTypeProfile L Names Γ) (copies : ι → ∀ r, Names r → M.Carrier r) :
    (∃ (N : Prestructure.{u, v, w, max u v w x} L) (e : ElementaryEmbedding M N) (a : N.Assignment Γ),
      ∀ i, realizedCompleteTypeProfile N (fun r b => e r (copies i r b)) a = profile) ↔
    ∃ q : CompleteTypeSpace M (fun r (b : ι × Names r) => copies b.1 r b.2) Γ,
      ∀ i, CompleteTypeProfile.restrictParameters (fun _ b => (i, b)) q.1 = profile := by
  constructor
  · rintro ⟨N, e, a, ha⟩
    refine ⟨typeOfElementaryExtension (parameter := fun r (b : ι × Names r) => copies b.1 r b.2) e a, ?_⟩
    intro i
    funext φ
    change (φ.reindexParameters (fun _ b => (i, b))).value N
      (fun r (b : ι × Names r) => e r (copies b.1 r b.2)) a = profile φ
    rw [ParameterizedFormula.value_reindexParameters]
    exact congrFun (ha i) φ
  · rintro ⟨q, hq⟩
    let combined (r : L.SortType) (b : ι × Names r) := copies b.1 r b.2
    obtain ⟨g, hg⟩ := parameterRestriction_surjective combined M (fun _ a => a) q
    refine ⟨_, ultrapowerElementaryEmbedding g, ultrapowerTuple g, ?_⟩
    intro i
    funext φ
    have hvalue := congrFun (realizedCompleteTypeProfile_ultrapowerTuple g)
      ((φ.reindexParameters (fun _ b => (i, b))).reindexParameters combined)
    have hglobal := congrFun (congrArg Subtype.val hg) (φ.reindexParameters (fun _ b => (i, b)))
    have hrestrict := congrFun (hq i) φ
    simpa only [realizedCompleteTypeProfile_apply, ParameterizedFormula.value_reindexParameters]
      using hvalue.trans (hglobal.trans hrestrict)

/-- The original ambient-model nondividing definition can be checked by
one complete type over all the indiscernible copied names at once. -/
theorem doesNotDivideOver_iff_completeCopyTypes
    {Base : L.SortType → Type t} (base : ∀ r, Base r → M.Carrier r)
    {parameter : ∀ r, Names r → M.Carrier r} (p : CompleteTypeSpace M parameter Γ) :
    DoesNotDivideOver base p ↔
      ∀ (copies : ℕ → ∀ r, Names r → M.Carrier r), copies 0 = parameter →
        IsIndiscernibleOver base copies →
        ∃ q : CompleteTypeSpace M (fun r (b : ℕ × Names r) => copies b.1 r b.2) Γ,
          ∀ i, CompleteTypeProfile.restrictParameters (fun _ b => (i, b)) q.1 = p.1 := by
  constructor
  · intro hnd copies hzero hind
    exact (exists_realizingCopies_iff_exists_completeCopyType p.1 copies).mp (hnd copies hzero hind)
  · intro htypes copies hzero hind
    exact (exists_realizingCopies_iff_exists_completeCopyType p.1 copies).mpr (htypes copies hzero hind)

/-- The SAME complete-copy-type test works in every elementary extension,
so it characterizes the original full ordinary nondividing predicate. -/
theorem doesNotDivideOverInExtensions_iff_completeCopyTypes
    {U : Structure.{u, v, w, x} L}
    {Base Names : L.SortType → Type (max u v w x)}
    (base : ∀ r, Base r → U.Carrier r)
    {parameter : ∀ r, Names r → U.Carrier r}
    (p : CompleteTypeSpace U.toPrestructure parameter Γ) :
    DoesNotDivideOverInExtensions (U := U) base p ↔
      ∀ (V : Structure.{u, v, w, x} L) (e : ElementaryEmbedding U.toPrestructure V.toPrestructure)
        (copies : ℕ → ∀ r, Names r → V.Carrier r),
        copies 0 = (fun r b => e r (parameter r b)) →
        IsIndiscernibleOver (fun r b => e r (base r b)) copies →
        ∃ q : CompleteTypeSpace V.toPrestructure (fun r (b : ℕ × Names r) => copies b.1 r b.2) Γ,
          ∀ i, CompleteTypeProfile.restrictParameters (fun _ b => (i, b)) q.1 = p.1 := by
  constructor
  · intro hnd V e copies hzero hind
    exact (exists_realizingCopies_iff_exists_completeCopyType p.1 copies).mp (hnd V e copies hzero hind)
  · intro htypes V e copies hzero hind
    exact (exists_realizingCopies_iff_exists_completeCopyType p.1 copies).mpr (htypes V e copies hzero hind)

end
end ContinuousLogic.CompleteTypeSpace
