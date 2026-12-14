import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn

/-! Minimal closed relations covering a prescribed set under a projection.

Compactness preserves the covering property along decreasing chains: each
fiber meets the intersection. A minimal cover then has a useful localization
property for open sets meeting it. This is a compact-space ingredient of the
fragmentation argument for separately continuous kernels.
-/

namespace ContinuousLogic

open Set

/-- A closed subset of a compact space covering `U` contains a minimal
closed subset that still covers `U`. The set `U` need not be closed. -/
theorem exists_minimal_closed_projection_cover
    {P X : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X]
    (π : P → X) (hπ : Continuous π) (C : Set P) (hC : IsClosed C)
    (U : Set X) (hcover : U ⊆ π '' C) :
    ∃ F : Set P, F ⊆ C ∧ IsClosed F ∧ U ⊆ π '' F ∧
      ∀ H : Set P, H ⊆ F → IsClosed H → U ⊆ π '' H → H = F := by
  classical
  let family : Set (Set P) := {K | K ⊆ C ∧ IsClosed K ∧ U ⊆ π '' K}
  have hchain : ∀ chain ⊆ family, IsChain (· ⊆ ·) chain → chain.Nonempty →
      ∃ lower ∈ family, ∀ K ∈ chain, lower ⊆ K := by
    intro chain hfamily hlinear hne
    obtain ⟨K₀, hK₀⟩ := hne
    letI : Nonempty chain := ⟨⟨K₀, hK₀⟩⟩
    refine ⟨⋂₀ chain, ⟨(sInter_subset_of_mem hK₀).trans (hfamily hK₀).1,
      isClosed_sInter (fun K hK => (hfamily hK).2.1), ?_⟩,
      fun K hK => sInter_subset_of_mem hK⟩
    intro x hx
    let fiber : chain → Set P := fun K => K.1 ∩ π ⁻¹' {x}
    have hfclosed (K : chain) : IsClosed (fiber K) :=
      (hfamily K.2).2.1.inter (isClosed_singleton.preimage hπ)
    have hfnonempty (K : chain) : (fiber K).Nonempty := by
      obtain ⟨p, hp, hpx⟩ := (hfamily K.2).2.2 hx
      exact ⟨p, hp, hpx⟩
    have hfdir : Directed (· ⊇ ·) fiber := by
      intro A B
      rcases hlinear.total A.2 B.2 with hAB | hBA
      · exact ⟨A, Subset.rfl, inter_subset_inter_left _ hAB⟩
      · exact ⟨B, inter_subset_inter_left _ hBA, Subset.rfl⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      fiber hfdir hfnonempty (fun K => (hfclosed K).isCompact) hfclosed
    exact ⟨p, mem_sInter.mpr (fun K hK => (mem_iInter.mp hp ⟨K, hK⟩).1),
      (mem_iInter.mp hp ⟨K₀, hK₀⟩).2⟩
  obtain ⟨F, hFC, hF⟩ := zorn_superset_nonempty family hchain C
    ⟨Subset.rfl, hC, hcover⟩
  refine ⟨F, hFC, hF.prop.2.1, hF.prop.2.2, ?_⟩
  intro H hHF hHclosed hHcover
  exact hF.eq_of_le ⟨hHF.trans hFC, hHclosed, hHcover⟩ hHF

/-- An open set meeting a minimal closed cover contains all the points in
that cover over some nonempty open part of the covered open set. -/
theorem exists_open_localization_of_minimal_closed_projection_cover
    {P X : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X]
    (π : P → X) (hπ : Continuous π)
    (U : Set X) (hU : IsOpen U) (F : Set P) (hF : IsClosed F)
    (hcover : U ⊆ π '' F)
    (hminimal : ∀ H : Set P, H ⊆ F → IsClosed H → U ⊆ π '' H → H = F)
    (R : Set P) (hR : IsOpen R) (hmeet : (F ∩ R).Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, ∃ p ∈ F, π p = x) ∧
      ∀ p ∈ F, π p ∈ V → p ∈ R := by
  classical
  have hclosed : IsClosed (π '' (F \ R)) :=
    hπ.isClosedMap _ (hF.sdiff hR)
  have hnotcover : ¬ U ⊆ π '' (F \ R) := by
    intro h
    have heq := hminimal (F \ R) (fun _ hp => hp.1) (hF.sdiff hR) h
    obtain ⟨p, hpF, hpR⟩ := hmeet
    have hp : p ∈ F \ R := heq.symm ▸ hpF
    exact hp.2 hpR
  obtain ⟨x, hxU, hxnot⟩ := not_subset.mp hnotcover
  refine ⟨U \ π '' (F \ R), hU.sdiff hclosed, ⟨x, hxU, hxnot⟩,
    (fun _ hx => hx.1), fun x hx => hcover hx.1, ?_⟩
  intro p hpF hpV
  by_contra hpR
  exact hpV.2 ⟨p, ⟨hpF, hpR⟩, rfl⟩

end ContinuousLogic
