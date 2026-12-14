import ConditionalKernelsNondividing.QuantifierFreeBackAndForth
import ConditionalKernelsNondividing.QuantifierFreeDetermination
import ContinuousLogic.Elementary.Completion
import ContinuousLogic.Elementary.TransfiniteZigzag
import NakanoLattices.QuantifierElimination.ArbitraryModelExtension

/-! Uniform quantifier elimination for the compact atomless theory on the original sorts. -/

namespace NakanoLattices

open ConditionalKernelsNondividing ContinuousLogic Nakano.ContinuousLogic

noncomputable section

universe v w

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : CompactNakanoRange} {L : LanguageParameters}

/-- The one-vector extension property for complete models of the same compact
atomless theory, in their original ball sorts. Only the target is saturated. -/
theorem atomlessCompact_hasFiniteQuantifierFreeExtension
    {S : Structure.{0, 0, 0, w} (nakanoSignature L)}
    {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
    [∀ r, CompleteSpace (S.Carrier r)] [∀ r, CompleteSpace (M.Carrier r)]
    (hS : Theory.Models (atomlessCompactRangeTheory L K) S.toPrestructure)
    (hM : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ) :
    HasFiniteQuantifierFreeExtension S.toPrestructure M.toPrestructure := by
  intro m Γ r a b hbase x
  exact exists_atomlessCompactModel_extension_over_arbitrary_parameters
    (atomlessCompactModel_reconstruction hS)
    (fun condition hc => hS condition (Or.inl (Or.inl (Or.inr hc)))) hM hsat hκ a b hbase x

/-- The elementary completion and saturated extension stay in the compact
atomless theory by elementarity. -/
private theorem exists_elementaryEmbedding_into_saturated_compactAtomlessModel
    (M : Prestructure.{0, 0, 0, v} (nakanoSignature L))
    (hM : Theory.Models (atomlessCompactRangeTheory L K) M) :
    ∃ N : Structure.{0, 0, 0, v} (nakanoSignature L),
      Theory.Models (atomlessCompactRangeTheory L K) N.toPrestructure ∧
      IsSaturated N.toPrestructure (Cardinal.aleph 1) ∧
      Nonempty (ElementaryEmbedding M N.toPrestructure) := by
  let T := atomlessCompactRangeTheory L K
  let completion := M.completion
  let e := M.completionElementaryEmbedding
  have hcompletion : T.Models completion.toPrestructure := (e.models_iff T).mp hM
  let κ : Cardinal.{v} := Cardinal.aleph 1
  let U := HomogeneousChainConstruction.universalDomain completion T hcompletion κ
    Cardinal.aleph0_lt_aleph_one.le
  let f := HomogeneousChainConstruction.universalDomainEmbedding completion T hcompletion κ
    Cardinal.aleph0_lt_aleph_one.le
  exact ⟨U.model, U.models, U.saturated, ⟨f.comp e⟩⟩

/-- In any two models of the compact atomless theory, the quantifier-free type
of a tuple determines all formula values. -/
theorem atomlessCompact_realize_eq_of_quantifierFree_eq
    {M : Prestructure.{0, 0, 0, v} (nakanoSignature L)}
    {N : Prestructure.{0, 0, 0, w} (nakanoSignature L)}
    (hM : Theory.Models (atomlessCompactRangeTheory L K) M)
    (hN : Theory.Models (atomlessCompactRangeTheory L K) N)
    {m : ℕ} {Γ : Context (nakanoSignature L) m}
    (a : M.Assignment Γ) (b : N.Assignment Γ)
    (hbase : ∀ ψ : Formula (nakanoSignature L) Γ, ψ.IsQuantifierFree → ψ.realize N b = ψ.realize M a)
    (φ : Formula (nakanoSignature L) Γ) :
    φ.realize N b = φ.realize M a := by
  obtain ⟨U, hU, hsU, ⟨e⟩⟩ := exists_elementaryEmbedding_into_saturated_compactAtomlessModel M hM
  obtain ⟨V, hV, hsV, ⟨f⟩⟩ := exists_elementaryEmbedding_into_saturated_compactAtomlessModel N hN
  letI : ∀ r, CompleteSpace (U.Carrier r) := hsU.completeSpace_carrier le_rfl
  letI : ∀ r, CompleteSpace (V.Carrier r) := hsV.completeSpace_carrier le_rfl
  have hcopy (ψ : Formula (nakanoSignature L) Γ) (hψ : ψ.IsQuantifierFree) :
      ψ.realize V.toPrestructure (f.mapAssignment b) = ψ.realize U.toPrestructure (e.mapAssignment a) := by
    rw [← f.map_formula ψ b, ← e.map_formula ψ a]
    exact hbase ψ hψ
  calc
    φ.realize N b = φ.realize V.toPrestructure (f.mapAssignment b) := f.map_formula φ b
    _ = φ.realize U.toPrestructure (e.mapAssignment a) :=
      realize_eq_of_quantifierFreeExtensions
        (atomlessCompact_hasFiniteQuantifierFreeExtension hU hV hsV Cardinal.aleph0_lt_aleph_one.le)
        (atomlessCompact_hasFiniteQuantifierFreeExtension hV hU hsU Cardinal.aleph0_lt_aleph_one.le)
        φ (e.mapAssignment a) (f.mapAssignment b) hcopy
    _ = φ.realize M a := (e.map_formula φ a).symm

/-- Chapter 4's uniform quantifier elimination for the atomless theory of
an arbitrary nonempty compact exponent set in the modular signature. -/
theorem atomlessCompact_hasUniformQuantifierElimination :
    Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (atomlessCompactRangeTheory L K) := by
  apply hasUniformQuantifierElimination_of_semanticDetermination
  intro M N hM hN m Γ a b hbase φ
  exact atomlessCompact_realize_eq_of_quantifierFree_eq hM hN a b hbase φ

end
end NakanoLattices
