import ConditionalKernelsNondividing.AnchoredExponentCuts
import ConditionalKernelsNondividing.KernelTests

/-! Joint anchored kernels are invariant under base-fixing Nakano automorphisms. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {p : Exponent Ω} {μ : Measure Ω} {n : ℕ}

variable (J : LatticeLinearIsometry (p.Space μ) (p.Space μ))
  (hJ : Function.Surjective J) (a : p.Space μ) (ha : 0 ≤ a) (hJa : J a = a)

/-- The coordinatewise ratios of a Nakano tuple by an anchor. -/
noncomputable def anchoredRatios (u : Fin n → p.Space μ) : Ω → Fin n → ℝ :=
  normalizeTuple a.1 (fun ω i => (u i).1 ω)

private theorem measurable_ratios (u : Fin n → p.Space μ) : Measurable (anchoredRatios a u) :=
  measurable_normalizeTuple a.1.measurable
    (measurable_pi_iff.mpr fun i => (u i).1.measurable)

include hJ ha hJa in
/-- Transport of the scalar upper cuts gives transport of every Borel
preimage of the normalized joint tuple, as a component of the anchor. -/
theorem map_anchorPart_ratioPreimage (u : Fin n → p.Space μ) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) :
    J (Exponent.Space.indicatorPart p a (anchoredRatios a u ⁻¹' s) (measurable_ratios a u hs)) =
      Exponent.Space.indicatorPart p a (anchoredRatios a (J ∘ u) ⁻¹' s) (measurable_ratios a (J ∘ u) hs) := by
  let t := transportedAnchorEvents J hJ a ha hJa (measurable_ratios a u) (measurable_ratios a (J ∘ u))
  have hcut (i : Fin n) (r : ℝ) : MeasurableSet[t] {z | r < z i} := by
    refine ⟨(measurable_pi_apply i) measurableSet_Ioi, ?_⟩
    change J (anchorRatioCut a (u i) r) = anchorRatioCut a (J (u i)) r
    rw [map_anchorRatioCut J a (u i) r ha, hJa]
  have hid : @Measurable (Fin n → ℝ) (Fin n → ℝ) t MeasurableSpace.pi id := by
    apply measurable_pi_iff.mpr
    intro i
    letI : MeasurableSpace (Fin n → ℝ) := t
    exact measurable_of_Ioi (hcut i)
  obtain ⟨_, h⟩ := hid hs
  exact h

/-- Intersection of events becomes infimum of the positive anchor parts. -/
theorem indicatorPart_inter_eq_inf (a : p.Space μ) (ha : 0 ≤ a)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Exponent.Space.indicatorPart p a (s ∩ t) (hs.inter ht) =
      Exponent.Space.indicatorPart p a s hs ⊓ Exponent.Space.indicatorPart p a t ht := by
  apply Subtype.ext
  apply AEEqFun.ext
  change (aeIndicator (s ∩ t) (hs.inter ht) a.1 : Ω → ℝ) =ᵐ[μ]
    (aeIndicator s hs a.1 ⊓ aeIndicator t ht a.1 : Ω →ₘ[μ] ℝ)
  filter_upwards [ae_nonneg_of_nakano_nonneg ha, aeIndicator_coeFn (s ∩ t) (hs.inter ht) a.1,
    aeIndicator_coeFn s hs a.1, aeIndicator_coeFn t ht a.1,
    AEEqFun.coeFn_inf (aeIndicator s hs a.1) (aeIndicator t ht a.1)]
    with ω hω hst hₛ hₜ hinf
  rw [hst, hinf]
  change (s ∩ t).indicator (a.1 : Ω → ℝ) ω =
    min (aeIndicator s hs a.1 ω) (aeIndicator t ht a.1 ω)
  rw [hₛ, hₜ]
  by_cases hmemS : ω ∈ s <;> by_cases hmemT : ω ∈ t <;>
    simp [hmemS, hmemT, hω]

/-- The weighted rectangle measures are invariant when the isometry fixes
the anchor and the component belonging to the conditioning event. -/
theorem anchorMeasure_ratioRectangle_eq
    (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    (u : Fin n → p.Space μ) {c : Set Ω} (hc : MeasurableSet[fixedAnchorEvents J hJ a ha hJa] c)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    anchorMeasure μ p a.1 (c ∩ anchoredRatios a u ⁻¹' s) =
      anchorMeasure μ p a.1 (c ∩ anchoredRatios a (J ∘ u) ⁻¹' s) := by
  obtain ⟨hc, hfix⟩ := hc
  change J (Exponent.Space.indicatorPart p a c hc) = Exponent.Space.indicatorPart p a c hc at hfix
  have hu := measurable_ratios a u hs
  have hv := measurable_ratios a (J ∘ u) hs
  have hmap :
      J (Exponent.Space.indicatorPart p a (c ∩ anchoredRatios a u ⁻¹' s) (hc.inter hu)) =
        Exponent.Space.indicatorPart p a (c ∩ anchoredRatios a (J ∘ u) ⁻¹' s) (hc.inter hv) := by
    rw [indicatorPart_inter_eq_inf a ha hc hu, indicatorPart_inter_eq_inf a ha hc hv,
      J.map_inf, hfix, map_anchorPart_ratioPreimage J hJ a ha hJa u hs]
  have h := hmod (Exponent.Space.indicatorPart p a (c ∩ anchoredRatios a u ⁻¹' s) (hc.inter hu))
  rw [hmap] at h
  change p.modular μ (aeIndicator _ (hc.inter hv) a.1) =
    p.modular μ (aeIndicator _ (hc.inter hu) a.1) at h
  rw [p.modular_indicatorPart, p.modular_indicatorPart] at h
  exact h.symm

local instance : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

/-- The joint conditional kernel is invariant under an onto modular-preserving
lattice isometry fixing the anchor and all its conditioning components. -/
theorem conditionalKernel_normalizeTuple_ae_eq_of_le_fixedAnchorEvents
    (hm : m ≤ fixedAnchorEvents J hJ a ha hJa)
    (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    (u : Fin n → p.Space μ) :
    conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a (J ∘ u)) =ᵐ[anchorMeasure μ p a.1]
      conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u) := by
  have hmΩ : m ≤ mΩ := fun c hc => (hm c hc).1
  apply ae_eq_conditionalKernel_of_rectangle hmΩ (measurable_ratios a u).aemeasurable
  intro c hc s hs
  rw [setLIntegral_conditionalKernel hmΩ (measurable_ratios a (J ∘ u)).aemeasurable hc hs]
  exact (anchorMeasure_ratioRectangle_eq J hJ a ha hJa hmod u (hm c hc) hs).symm

include hJ ha hJa in
/-- Fixing the named parameters fixes the joint anchored kernel of every
tuple over their generated concrete conditioning algebra. -/
theorem conditionalKernel_normalizeTuple_ae_eq (hmod : ∀ f : p.Space μ, p.modular μ (J f).1 = p.modular μ f.1)
    {ι : Type*} (b : ι → p.Space μ) (hJb : ∀ i, J (b i) = b i) (u : Fin n → p.Space μ) :
    conditionalKernel (anchorConditioning a.1 p (fun i ω => (b i).1 ω))
        (anchorMeasure μ p a.1) (anchoredRatios a (J ∘ u)) =ᵐ[anchorMeasure μ p a.1]
      conditionalKernel (anchorConditioning a.1 p (fun i ω => (b i).1 ω))
        (anchorMeasure μ p a.1) (anchoredRatios a u) :=
  conditionalKernel_normalizeTuple_ae_eq_of_le_fixedAnchorEvents J hJ a ha hJa
    (anchorConditioning_le_fixedAnchorEvents_of_modular J hJ hmod a ha hJa b hJb) hmod u

end ConditionalKernelsNondividing
