import ConditionalKernelsNondividing.StableStationaryExtensions
import ConditionalKernelsNondividing.FormulaCanonicalParameterEmbeddings
import ContinuousLogic.Types.DefinableElementaryExtension

/-! Invariant-extension existence transports across structure isomorphisms. -/

namespace ContinuousLogic

open Set

noncomputable section

universe u v w x

/-- Taking an elementary image cannot increase the number of lifted names
of a sorted parameter family in the same carrier universe. -/
theorem ElementaryEmbedding.cardinal_liftedNames_parameterImage_le
    {L : Signature.{u, v, w}} {M N : Structure.{u, v, w, x} L}
    (e : ElementaryEmbedding M.toPrestructure N.toPrestructure)
    (A : ∀ s, Set (M.Carrier s)) :
    Cardinal.mk (Σ s, LiftedSubsetNames N (e.parameterImage A) s) ≤
      Cardinal.mk (Σ s, LiftedSubsetNames M A s) := by
  let send : (Σ s, LiftedSubsetNames M A s) → Σ s, LiftedSubsetNames N (e.parameterImage A) s :=
    fun ⟨s, name⟩ => ⟨s, ULift.up ⟨e s name.down.1, ⟨name.down.1, name.down.2, rfl⟩⟩⟩
  have hsurj : Function.Surjective send := by
    rintro ⟨s, ⟨⟨value, ⟨source, hs, he⟩⟩⟩⟩
    subst value
    exact ⟨⟨s, ULift.up ⟨source, hs⟩⟩, rfl⟩
  exact Cardinal.mk_le_of_surjective hsurj

namespace CompleteTypeSpace

variable {L : Signature.{u, v, w}} {M N : Structure.{u, v, w, x} L}
    (e : Isomorphism M.toPrestructure N.toPrestructure) (A : ∀ s, Set (M.Carrier s))

/-- Pulling a type back through an isomorphism preserves invariance over
the inverse image of its named parameter family. -/
theorem isInvariantOver_pullbackAlong_isomorphism {n : ℕ} {Γ : Context L n}
    (q : OverModel N.toPrestructure Γ)
    (hq : IsInvariantOver
      (liftedSubsetParameter N ((ElementaryEmbedding.ofIsomorphism e).parameterImage A)) q) :
    IsInvariantOver (liftedSubsetParameter M A) (pullbackAlong (ElementaryEmbedding.ofIsomorphism e) q) := by
  intro σ hσ φ
  have hcancel (s : L.SortType) (value : M.Carrier s) : e.symm s (e s value) = value :=
    (e.toEquiv s).symm_apply_apply value
  let τ := e.comp (σ.comp e.symm)
  have hτ : ∀ s name,
      τ s (liftedSubsetParameter N ((ElementaryEmbedding.ofIsomorphism e).parameterImage A) s name) =
        liftedSubsetParameter N ((ElementaryEmbedding.ofIsomorphism e).parameterImage A) s name := by
    intro s name
    obtain ⟨source, hs, he⟩ := name.down.2
    change τ s name.down.1 = name.down.1
    rw [← he]
    change e s (σ s (e.symm s (e s source))) = e s source
    rw [hcancel]
    exact congrArg (e s) (hσ s (ULift.up ⟨source, hs⟩))
  have hcomm (s : L.SortType) (value : M.Carrier s) : τ s (e s value) = e s (σ s value) := by
    change e s (σ s (e.symm s (e s value))) = _
    rw [hcancel]
  have hv := hq τ hτ (φ.reindexParameters (fun s value => e s value))
  rw [reindexParameters_reindexParameters] at hv
  rw [pullbackAlong_val]
  change q.1 ((φ.reindexParameters (fun s value => σ s value)).reindexParameters (fun s value => e s value)) =
    q.1 (φ.reindexParameters (fun s value => e s value))
  rw [reindexParameters_reindexParameters]
  simpa only [hcomm] using hv

/-- Invariant extensions for realized tuples over the image base give
invariant extensions over the original base. No saturation or stability
assumption is needed for this isomorphism transport. -/
theorem HasInvariantExtensions.pullback_isomorphism
    (hN : HasInvariantExtensions N ((ElementaryEmbedding.ofIsomorphism e).parameterImage A)) :
    HasInvariantExtensions M A := by
  intro n Γ b
  let E := ElementaryEmbedding.ofIsomorphism e
  let B := E.parameterImage A
  obtain ⟨q, hq, hrestrict⟩ := hN n Γ (E.toEmbedding.mapAssignment b)
  refine ⟨pullbackAlong E q, isInvariantOver_pullbackAlong_isomorphism e A q hq, ?_⟩
  let names : ∀ s, LiftedSubsetNames M A s → LiftedSubsetNames N B s :=
    fun s name => ULift.up ⟨e s name.down.1, ⟨name.down.1, name.down.2, rfl⟩⟩
  apply CompleteTypeSpace.ext
  intro φ
  have hv := congrFun (congrArg Subtype.val hrestrict) (φ.reindexParameters names)
  change q.1 ((φ.reindexParameters names).reindexParameters (liftedSubsetParameter N B)) =
    (φ.reindexParameters names).value N.toPrestructure (liftedSubsetParameter N B)
      (E.toEmbedding.mapAssignment b) at hv
  rw [reindexParameters_reindexParameters, ParameterizedFormula.value_reindexParameters] at hv
  have hv' : q.1 (φ.reindexParameters (fun s name => e s name.down.1)) =
      φ.value M.toPrestructure (liftedSubsetParameter M A) b :=
    hv.trans (φ.value_map_elementaryEmbedding E (liftedSubsetParameter M A) b)
  change (pullbackAlong E q).1 (φ.reindexParameters (liftedSubsetParameter M A)) =
    φ.value M.toPrestructure (liftedSubsetParameter M A) b
  rw [pullbackAlong_val]
  change q.1 ((φ.reindexParameters (liftedSubsetParameter M A)).reindexParameters
    (fun s value => e s value)) = _
  rw [reindexParameters_reindexParameters]
  exact hv'

end CompleteTypeSpace

end

end ContinuousLogic
