import ConditionalKernelsNondividing.CountableQuotientStationarity

/-! The metric and functoriality assertions at the start of §11.1. -/

namespace NakanoLattices.MetricImaginaries

open UniformSpace

set_option autoImplicit false

/-- The displayed estimate before Definition 11.1. In particular the
distance is independent of the choice of representatives. -/
theorem change_representatives_bound {X : Type*} [PseudoMetricSpace X] (x y x' y' : X) :
    |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
  have h₁ := abs_dist_sub_le x x' y
  have h₂ := abs_dist_sub_le y y' x'
  rw [dist_comm y x', dist_comm y' x'] at h₂
  exact (abs_sub_le _ (dist x' y) _).trans (add_le_add h₁ h₂)

/-- Equip X with the pullback pseudometric. A retraction then induces
an isometry onto the quotient of D, and hence onto its completion. -/
theorem completedQuotient_of_retraction {X D : Type*} [PseudoMetricSpace X] [PseudoMetricSpace D]
    (r : X → D) (j : D → X) (hfix : ∀ y, r (j y) = y)
    (hd : ∀ x y, dist x y = dist (r x) (r y)) :
    ∃ e : Completion (SeparationQuotient X) ≃ᵢ Completion (SeparationQuotient D),
      ∀ x : X, e (↑(SeparationQuotient.mk x : SeparationQuotient X)) =
        (↑(SeparationQuotient.mk (r x) : SeparationQuotient D) : Completion (SeparationQuotient D)) := by
  have hr : Isometry r := Isometry.of_dist_eq fun x y => (hd x y).symm
  have hi : Isometry (SeparationQuotient.map r) := by
    apply Isometry.of_dist_eq
    intro p q
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    rw [SeparationQuotient.map_mk hr.uniformContinuous, SeparationQuotient.map_mk hr.uniformContinuous,
      SeparationQuotient.dist_mk, SeparationQuotient.dist_mk, hd]
  have hs : Function.Surjective (SeparationQuotient.map r) := by
    intro p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk p
    exact ⟨SeparationQuotient.mk (j y), by rw [SeparationQuotient.map_mk hr.uniformContinuous, hfix]⟩
  have h := Completion.coe_isometry.comp hi
  refine ⟨h.completionEquivOfDenseRange (Completion.denseRange_coe.mono ?_), fun x => ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := hs p
    exact ⟨q, rfl⟩
  · exact (Completion.extension_coe h.uniformContinuous (SeparationQuotient.mk x)).trans
      (congrArg (fun z : SeparationQuotient D => (z : Completion (SeparationQuotient D)))
        (SeparationQuotient.map_mk hr.uniformContinuous x))

end NakanoLattices.MetricImaginaries

namespace ContinuousLogic.CountableDefinableMetricQuotientFamily

open CountableDefinableMetricQuotient (Tuple ProfileSpace profileCode denseRange_profileCode mapTuple)

set_option autoImplicit false
universe u v w a x y

variable {L : Signature.{u, v, w}} {ι : Type a} {M : Prestructure.{u, v, w, x} L}
  {N : Prestructure.{u, v, w, y} L} (F : Schema L ι)
  (δ : Distances F M) (h : Approximates F δ) (hδ : IsPseudometric F δ)
  (j : ElementaryEmbedding M N)

/-- Fixing the real submodel fixes every point of its completed quotient
sorts. This also applies to points which have no tuple representative. -/
theorem fixes_completed_submodel
    (g : Isomorphism N N) (hg : ∀ r x, g r (j r x) = j r x)
    (s : (signature F).SortType) (p : (expand F δ h).Carrier s) :
    mapAutomorphism F (extendDistances F δ h j) (h.extend j) (hδ.extend h j) g s
      (embed F δ h hδ j s p) = embed F δ h hδ j s p := by
  let Δ := extendDistances F δ h j
  let G := mapAutomorphism F Δ (h.extend j) (hδ.extend h j) g
  have hG := mapAutomorphism_isCodeLift F Δ (h.extend j) (hδ.extend h j) g
  cases s with
  | inl r => exact (hG.1 r (j r p)).trans (hg r p)
  | inr i =>
    let f : ProfileSpace M (δ i) → ProfileSpace N (Δ i) := embed F δ h hδ j (.inr i)
    let k : ProfileSpace N (Δ i) → ProfileSpace N (Δ i) := G (.inr i)
    have hf : Continuous f := ((embed F δ h hδ j).isometry (.inr i)).continuous
    have hk : Continuous k := (G.isometry (.inr i)).continuous
    apply congrFun ((denseRange_profileCode M (δ i)).equalizer (hk.comp hf) hf ?_) p
    funext x
    change G (.inr i) (embed F δ h hδ j (.inr i) (profileCode M (δ i) x)) =
      embed F δ h hδ j (.inr i) (profileCode M (δ i) x)
    rw [embed_profileCode]
    exact (hG.2 i (mapTuple j.toEmbedding x)).trans
      (congrArg (profileCode N (Δ i)) (funext fun t => hg (F.domain i t) (x t)))

end ContinuousLogic.CountableDefinableMetricQuotientFamily
