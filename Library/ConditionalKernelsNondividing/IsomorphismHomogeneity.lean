import ContinuousLogic.Elementary.HomogeneousChain

/-! Strong homogeneity is preserved by a structure isomorphism. -/

namespace ContinuousLogic

noncomputable section

universe u v w x

/-- Conjugating an automorphism transports strong homogeneity across a
structure isomorphism. The naming cardinal is unchanged. -/
theorem IsStronglyHomogeneous.of_isomorphism
    {L : Signature.{u, v, w}} {M N : Structure.{u, v, w, x} L}
    {κ : Cardinal.{max u v w x}} (hM : IsStronglyHomogeneous M κ)
    (e : Isomorphism M.toPrestructure N.toPrestructure) : IsStronglyHomogeneous N κ := by
  intro Names hNames source target hsame
  let backward := ElementaryEmbedding.ofIsomorphism e.symm
  have htype : ParameterInterpretationsHaveSameType M.toPrestructure M.toPrestructure
      (fun r name => e.symm r (source r name)) (fun r name => e.symm r (target r name)) := by
    intro n Γ φ names
    exact (backward.map_formula φ (fun i => source (Γ i) (names i))).symm.trans
      ((hsame φ names).trans (backward.map_formula φ (fun i => target (Γ i) (names i))))
  obtain ⟨σ, hσ⟩ := hM Names hNames
    (fun r name => e.symm r (source r name)) (fun r name => e.symm r (target r name)) htype
  refine ⟨e.comp (σ.comp e.symm), ?_⟩
  intro r name
  exact (congrArg (e r) (hσ r name)).trans ((e.toEquiv r).apply_symm_apply (target r name))

end

end ContinuousLogic
