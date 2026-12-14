import ConditionalKernelsNondividing.SourceKernelCoefficients

/-! Conditioning-event components are definable in the original source,
including events measurable only modulo the anchor weight's null sets. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic GurarijBanachLattice MeasureTheory ProbabilityTheory
  Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal

noncomputable section

universe v

/-- An observable already measurable over the conditioning algebra has its
Dirac law, also when the original observable agrees with it only a.e. -/
theorem conditionalKernel_ae_eq_dirac_of_ae_eq_measurable
    {Ω Z : Type*} {mΩ m : MeasurableSpace Ω} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {f g : Ω → Z} (hg : Measurable[m] g) (h : f =ᵐ[μ] g) :
    conditionalKernel m μ f =ᵐ[μ] fun x => Measure.dirac (g x) := by
  rw [conditionalKernel_congr_ae (m := m) h]
  have hdirac := condDistrib_comp_self (mβ := m) (μ := μ) id hg
  rw [← trim_eq_map (μ := μ) hm] at hdirac
  apply ae_eq_of_ae_eq_trim (hm := hm)
  filter_upwards [hdirac] with x hx
  exact hx.trans (Kernel.deterministic_apply _ _)

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

local instance sourceConditioningEventsRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance sourceConditioningEventsFiniteAnchorWeight (a : p.Space μ) :
    IsFiniteMeasure (anchorMeasure μ p a.1) := isFiniteMeasure_anchorMeasure a.property

private theorem indicatorPart_nonneg_le_anchor (a : p.Space μ) (ha : 0 ≤ a)
    {c : Set Ω} (hc : MeasurableSet c) :
    0 ≤ Exponent.Space.indicatorPart p a c hc ∧ Exponent.Space.indicatorPart p a c hc ≤ a := by
  exact ⟨Exponent.Space.indicatorPart_nonneg p ha c hc, Exponent.Space.indicatorPart_le p ha c hc⟩

variable {parameters : LanguageParameters} (hp : parameters.Compatible p)

local notation "M" => standardNakanoStructure parameters p μ hp

/-- Every ball name of a conditioning-event component of a definable
anchor is definable in the original scheduled source model. The event may
belong to the completed conditioning algebra for the finite anchor weight. -/
theorem mem_definableClosure_of_anchorEvent_of_source_model
    (K : WeightedDefect.ExponentInterval)
    (hM : Theory.Models (Axioms2.theory parameters K) (M).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (A : ∀ r, Set ((M).Carrier r)) {r t : BallRadius}
    (a : (M).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure M A r)
    {c : Set Ω} (hc : MeasurableSet c)
    (hcA : MeasurableSet[conditioningWithNullSets
      (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1))
      (anchorMeasure μ p a.1.1)] c)
    (f : (M).Carrier t) (hf : f.1 = Exponent.Space.indicatorPart p a.1 c hc) :
    f ∈ definableClosure M A t := by
  obtain ⟨d, hd, hcd⟩ := hcA
  let H := anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1)
  letI : MeasurableSpace Ω := mΩ
  let g : Ω → Fin 1 → ℝ := fun x _ => d.indicator (fun _ => 1) x
  let u : Fin 1 → p.Space μ := fun _ => f.1
  have hg : Measurable[H] g := by
    letI : MeasurableSpace Ω := H
    exact measurable_pi_iff.mpr fun _ => measurable_const.indicator hd
  have hm : H ≤ mΩ := anchorConditioning_le_ambient a.1.1.measurable p.measurable_toFun
    (fun i => i.2.1.1.1.measurable)
  have hrep : (f.1.1 : Ω → ℝ) =ᵐ[μ] c.indicator (a.1.1 : Ω → ℝ) := by
    rw [hf]
    exact aeIndicator_coeFn c hc a.1.1
  have hratio : anchoredRatios a.1 u =ᵐ[anchorMeasure μ p a.1.1] g := by
    filter_upwards [(withDensity_absolutelyContinuous μ (variablePower p a.1.1)).ae_eq hrep,
      ae_anchorWeight_pos a.1 ha, hcd] with x hx hax hcx
    funext i
    change f.1.1 x / a.1.1 x = d.indicator (fun _ => 1) x
    rw [hx]
    by_cases hxc : x ∈ c
    · have hxd : x ∈ d := (Iff.of_eq hcx).mp hxc
      simp [hxc, hxd, hax.ne']
    · have hxd : x ∉ d := fun hxd => hxc ((Iff.of_eq hcx).mpr hxd)
      simp [hxc, hxd]
  have hkernel := conditionalKernel_ae_eq_dirac_of_ae_eq_measurable hm hg hratio
  let s : Set (Fin 1 → ℝ) := {z | 0 < z 0}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hcoeff : (fun x => f.1.1 x / a.1.1 x) =ᵐ[anchorMeasure μ p a.1.1]
      fun x => (conditionalKernel H (anchorMeasure μ p a.1.1) (anchoredRatios a.1 u) x s).toReal := by
    filter_upwards [hratio, hkernel] with x hx hkx
    have hr := congrFun hx 0
    change f.1.1 x / a.1.1 x = g x 0 at hr
    rw [hkx]
    by_cases hxd : x ∈ d <;> simpa [Measure.dirac_apply', hs, s, g, hxd] using hr
  obtain ⟨hf0, hfa⟩ := indicatorPart_nonneg_le_anchor a.1 ha hc
  rw [← hf] at hf0 hfa
  exact mem_definableClosure_of_conditionalKernel_coefficient_of_source_model
    hp K hM hbound A a ha haA f hf0 hfa u hs hcoeff

/-- The actual event component has a definable name in the same ball as
the anchor, without any saturation or smallness requirement on the source. -/
theorem exists_definable_anchorEvent_of_source_model
    (K : WeightedDefect.ExponentInterval)
    (hM : Theory.Models (Axioms2.theory parameters K) (M).toPrestructure)
    (hbound : (2 : ℝ≥0∞) ^ K.upper ≤ (parameters.k₀ : ℝ≥0∞))
    (A : ∀ r, Set ((M).Carrier r)) {r : BallRadius}
    (a : (M).Carrier r) (ha : 0 ≤ a.1) (haA : a ∈ definableClosure M A r)
    {c : Set Ω} (hc : MeasurableSet c)
    (hcA : MeasurableSet[conditioningWithNullSets
      (anchorConditioning a.1.1 p (fun i : Σ k, A k => i.2.1.1.1))
      (anchorMeasure μ p a.1.1)] c) :
    ∃ f : (M).Carrier r, f.1 = Exponent.Space.indicatorPart p a.1 c hc ∧
      0 ≤ f.1 ∧ f.1 ≤ a.1 ∧ f ∈ definableClosure M A r := by
  let v := Exponent.Space.indicatorPart p a.1 c hc
  obtain ⟨hv0, hva⟩ := indicatorPart_nonneg_le_anchor a.1 ha hc
  have hvnorm : ‖v‖ ≤ ‖a.1‖ := norm_le_norm_of_abs_le_abs (by
    rw [abs_of_nonneg hv0, abs_of_nonneg ha]
    exact hva)
  let f : (M).Carrier r := ⟨v, hvnorm.trans a.property⟩
  exact ⟨f, rfl, hv0, hva,
    mem_definableClosure_of_anchorEvent_of_source_model hp K hM hbound A a ha haA hc hcA f rfl⟩

end

end ConditionalKernelsNondividing
