import ConditionalKernelsNondividing.CompleteTypeSaturation
import ConditionalKernelsNondividing.CountableQuotientTypeRealization

/-! Uncountable saturation passes from a real model to its countable quotient expansions. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {ι : Type a} (F : Schema L ι)

/-- Adjoining any family of completed countable definable pseudometric quotient sorts
preserves uncountable saturation. The controlling cardinal is lifted to the expanded
signature universe. This realizes all finitely satisfiable finite-tuple partial types,
including mixed and empty contexts, without stability, homogeneity, or regularity. -/
theorem isSaturated_expand
    {U : Structure.{u, v, w, x} L} {κ : Cardinal.{max u v w x}}
    (hsat : IsSaturated U.toPrestructure κ) (hκ : Cardinal.aleph0 < κ)
    (δ : Distances F U.toPrestructure) (h : Approximates F δ) (hδ : IsPseudometric F δ) :
    IsSaturated (expand F δ h) (Cardinal.lift.{a} κ) := by
  apply isSaturated_of_realizedType_surjective
  intro Names parameter hNames n Ξ
  have hsmall : Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
      Cardinal.lift.{max u a (max u v w a x)} κ := by
    simpa only [Cardinal.lift_lift] using
      (Cardinal.lift_lt.2 hNames :
        Cardinal.lift.{max u v w x} (Cardinal.mk (Σ s, Names s)) <
          Cardinal.lift.{max u v w x} (Cardinal.lift.{a} κ))
  exact realizedType_surjective_mixed_of_isSaturated F δ h hδ hsat hκ parameter hsmall Ξ

end

end ContinuousLogic.CountableDefinableMetricQuotientFamily
