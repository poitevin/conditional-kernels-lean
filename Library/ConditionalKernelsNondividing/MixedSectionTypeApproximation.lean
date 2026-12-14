import ConditionalKernelsNondividing.MixedRealSectionTranslation
import ConditionalKernelsNondividing.CountableDefinableMetricQuotientFamilyRealRestriction
import ContinuousLogic.Types.DenseParameters

/-! The uniform translated real schemas approximate mixed section values
on EVERY global type, not only on internally realized object tuples. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace Filter

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {Index : Type a} (F : Schema L Index)
  {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
  (hδ : IsPseudometric F δ) {n : ℕ} {Γ : Context L n}
  (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ))

/-- A single countable sequence of real schemas, in the ORIGINAL
object context, controls this mixed section for EVERY global type and
EVERY mixed parameter code. No stability or monster hypotheses. -/
theorem eventually_dist_mixedSectionType_realTranslation_le
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ stage in atTop, ∀ (q : OverModel M Γ) (b : ∀ j, ValueCode F M (θ.domain j)),
      dist ((realSectionTranslation F θ stage).sectionValue q (realParameterAssignment F stage b))
        (θ.sectionValue (interpretType F δ h hδ q) (realizeCodes F δ h b)) ≤ ε := by
  filter_upwards [eventually_dist_realSectionTranslation_lt F θ δ h hδ hε]
    with stage hs q b
  let ψ : ParameterizedFormula L M.Carrier Γ :=
    (realSectionTranslation F θ stage).formula.reindexParameters
      (fun _ v => v.lookup (realParameterAssignment F stage b))
  let φ : ParameterizedFormula (signature F) (expand F δ h).Carrier (Sum.inl ∘ Γ) :=
    θ.formula.reindexParameters (fun _ v => v.lookup (realizeCodes F δ h b))
  let lifted := liftRealParameterizedFormula F δ h ψ
  have hreal : ∀ a : (expand F δ h).Assignment (Sum.inl ∘ Γ),
      dist (lifted.value (expand F δ h) (fun _ p => p) a)
        (φ.value (expand F δ h) (fun _ p => p) a) ≤ ε := by
    intro a
    let a₀ : M.Assignment Γ := fun j => a j
    change dist ((liftRealParameterizedFormula F δ h ψ).value (expand F δ h)
      (fun _ p => p) (realAssignment F δ h a₀))
      (φ.value (expand F δ h) (fun _ p => p) (realAssignment F δ h a₀)) ≤ ε
    rw [value_liftRealParameterizedFormula]
    simpa only [ψ, φ, ParameterizedFormula.value_reindexParameters] using (hs a₀ b).le
  have ht := evaluation_dist_le_of_realized lifted φ hreal (interpretType F δ h hδ q)
  change dist ((restrictRealType F δ h (interpretType F δ h hδ q)).1 ψ)
    (θ.sectionValue (interpretType F δ h hδ q) (realizeCodes F δ h b)) ≤ ε at ht
  rw [restrictRealType_interpretType] at ht
  exact ht

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
