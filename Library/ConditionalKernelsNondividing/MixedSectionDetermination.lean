import ConditionalKernelsNondividing.MixedSectionTypeApproximation
import ConditionalKernelsNondividing.StableTypeDefinability

/-! A single mixed section is determined by the explicitly constructed
COUNTABLE sequence of original real sections, for arbitrary global types. -/

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CompleteTypeSpace Filter

noncomputable section

universe u v w a x

variable {L : Signature.{u, v, w}} {Index : Type a} (F : Schema L Index)
  {M : Prestructure.{u, v, w, x} L} (δ : Distances F M) (h : Approximates F δ)
  (hδ : IsPseudometric F δ) {n : ℕ} {Γ : Context L n}
  (θ : FormulaSchema (L := signature F) (Sum.inl ∘ Γ))

/-- Agreement of the explicitly given countable real section sequence
forces agreement of this mixed section on ALL completion points. No size
bound on the primitive language or quotient family is required. -/
theorem mixedSection_eq_of_realTranslations_eq
    (hstable : HasStableFormulas M) (q r : OverModel M Γ)
    (heq : ∀ stage (b : M.Assignment (realSectionTranslation F θ stage).domain),
      (realSectionTranslation F θ stage).sectionValue q b =
        (realSectionTranslation F θ stage).sectionValue r b)
    (b : (expand F δ h).Assignment θ.domain) :
    θ.sectionValue (interpretType F δ h hδ q) b =
      θ.sectionValue (interpretType F δ h hδ r) b := by
  have hstableP := hasStableFormulas_expand F δ h hδ hstable
  obtain ⟨dq, hdq⟩ := θ.exists_continuous_section hstableP (interpretType F δ h hδ q)
  obtain ⟨dr, hdr⟩ := θ.exists_continuous_section hstableP (interpretType F δ h hδ r)
  have hcontq : Continuous (θ.sectionValue (interpretType F δ h hδ q)) := by
    have he : θ.sectionValue (interpretType F δ h hδ q) =
        dq ∘ realizedType (expand F δ h) (fun _ p => p) := funext fun a => (hdq a).symm
    rw [he]
    exact dq.continuous.comp continuous_realizedType
  have hcontr : Continuous (θ.sectionValue (interpretType F δ h hδ r)) := by
    have he : θ.sectionValue (interpretType F δ h hδ r) =
        dr ∘ realizedType (expand F δ h) (fun _ p => p) := funext fun a => (hdr a).symm
    rw [he]
    exact dr.continuous.comp continuous_realizedType
  apply congrFun ((denseRange_realizeCodes (Ξ := θ.domain) F δ h).equalizer hcontq hcontr ?_) b
  funext codes
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨stage, hs⟩ := (eventually_dist_mixedSectionType_realTranslation_le F δ h hδ θ
    (half_pos hε)).exists
  have hq := hs q codes
  have hr := hs r codes
  have hmiddle := heq stage (realParameterAssignment F stage codes)
  rw [← hmiddle] at hr
  calc
    dist (θ.sectionValue (interpretType F δ h hδ q) (realizeCodes F δ h codes))
        (θ.sectionValue (interpretType F δ h hδ r) (realizeCodes F δ h codes)) ≤
      dist (θ.sectionValue (interpretType F δ h hδ q) (realizeCodes F δ h codes))
        ((realSectionTranslation F θ stage).sectionValue q (realParameterAssignment F stage codes)) +
      dist ((realSectionTranslation F θ stage).sectionValue q (realParameterAssignment F stage codes))
        (θ.sectionValue (interpretType F δ h hδ r) (realizeCodes F δ h codes)) := dist_triangle _ _ _
    _ ≤ ε := by rw [dist_comm]; linarith

end
end ContinuousLogic.CountableDefinableMetricQuotientFamily
