import ConditionalKernelsNondividing.SmallCodeBases
import ConditionalKernelsNondividing.CountableQuotientTypeUltrapowers

/-! Realizing arbitrary finite mixed quotient types in the saturated real source. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x q

variable {L : Signature.{u, v, w}} {ι : Type a} {U : Structure.{u, v, w, x} L}
    (F : Schema L ι) (δ : Distances F U.toPrestructure) (h : Approximates F δ)
    (hδ : IsPseudometric F δ)

local notation "E" => expand F δ h

include hδ in
/-- Uncountable real saturation realizes every complete type of an arbitrary finite mixed
real/imaginary tuple over a small named family in the quotient expansion. All parameter
codes and their small real support base are derived. Empty object contexts require no
inhabited real sort. Stability and homogeneity are unnecessary. Full partial-type saturation
is a separate consequence requiring a complete-type realization criterion. -/
theorem realizedType_surjective_mixed_of_isSaturated
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated U.toPrestructure κ)
    (hκ : Cardinal.aleph0 < κ)
    {Names : (signature F).SortType → Type q}
    (parameter : ∀ s, Names s → (E).Carrier s)
    (hsmall : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
      Cardinal.lift.{max u a q} κ)
    {k : ℕ} (Ξ : Context (signature F) k) :
    Function.Surjective (CompleteTypeSpace.realizedType E parameter :
      (E).Assignment Ξ → CompleteTypeSpace E parameter Ξ) := by
  intro p
  cases k with
  | zero =>
    let b : (E).Assignment Ξ := fun j => Fin.elim0 j
    have htuple (c : (E).Assignment Ξ) : c = b := by
      funext j
      exact Fin.elim0 j
    have hrange : Set.range (realizedCompleteTypeProfile E parameter :
        (E).Assignment Ξ → CompleteTypeProfile (signature F) Names Ξ) =
          {realizedCompleteTypeProfile E parameter b} := by
      ext profile
      constructor
      · rintro ⟨c, rfl⟩
        exact Set.mem_singleton_iff.mpr
          (congrArg (realizedCompleteTypeProfile E parameter) (htuple c))
      · intro hc
        exact ⟨b, (Set.mem_singleton_iff.mp hc).symm⟩
    have hp := p.property
    change p.1 ∈ closure (Set.range (realizedCompleteTypeProfile E parameter :
      (E).Assignment Ξ → CompleteTypeProfile (signature F) Names Ξ)) at hp
    rw [hrange, closure_singleton] at hp
    exact ⟨b, Subtype.ext (Set.mem_singleton_iff.mp hp).symm⟩
  | succ n =>
    let V := CompleteTypeSpace.realizingUltrafilter p
    let e := ReducedProduct.diagonalCompletedElementaryEmbedding V U.toPrestructure
    obtain ⟨objects, hobjects⟩ := exists_realizedProfile_realUltrapower_of_isSaturated
      F U hsat hκ δ h hδ parameter p
    obtain ⟨codes, hcodes⟩ := exists_codes_sameParameterizedValues_of_smallNames
      F hsat hκ e δ h hδ parameter hsmall Ξ objects
    refine ⟨realizeCodes F δ h codes, ?_⟩
    apply Subtype.ext
    funext φ
    exact (hcodes φ).symm.trans (congrFun hobjects φ)

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
