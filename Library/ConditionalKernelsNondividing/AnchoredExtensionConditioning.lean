import ConditionalKernelsNondividing.AnchoredExtension
import ConditionalKernelsNondividing.ConditioningAE

/-! Transport of conditioning algebras to a weighted anchor extension. -/

namespace ConditionalKernelsNondividing

open Axioms2.SigmaMeasure Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Set

noncomputable section

open scoped ENNReal

/-- The exponent trace represents the exponent almost everywhere for the
weight of a nonnegative anchor. -/
theorem exists_measurable_anchorExponent_ae {X ι : Type*} [MeasurableSpace X] {p : Exponent X} {μ : Measure X}
    (a : p.Space μ) (ha : 0 ≤ a)
    (b : ι → X → ℝ) :
    ∃ r : X → ℝ, Measurable[anchorConditioning a.1 p b] r ∧
      r =ᵐ[anchorMeasure μ p a.1] (p : X → ℝ) := by
  have hpos : ∀ᵐ ω ∂anchorMeasure μ p a.1, 0 < a.1 ω := by
    apply (ae_withDensity_iff (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mpr
    filter_upwards [ae_nonneg_of_nakano_nonneg ha] with ω hω hd
    exact lt_of_le_of_ne hω ((variablePower_anchor_ne_zero_iff a ω).mp hd).symm
  exact ⟨_, measurable_anchorExponent a.1 p b,
    hpos.mono fun ω h => indicator_of_mem (show ω ∈ {ω | 0 < a.1 ω} from h) (p : X → ℝ)⟩

universe u v

variable {Ω : Type (max u v)} {Z : Type v} [MeasurableSpace Ω] [MeasurableSpace Z]
  {p : Exponent Ω} {μ : Measure Ω} (a : p.Space μ) (ρ : Measure (Ω × Z))
  (hfst : MeasurePreserving (Prod.fst : Ω × Z → Ω) ρ (anchorMeasure μ p a.1))
  (ha : 0 ≤ a)

local notation "B" => anchorExtensionFirstCopy a ρ hfst ha
local notation "q" => anchorExtensionExponent p Z
local notation "Q" => anchorExtensionMeasure a ρ
local notation "τ" => (anchorExtensionFirstBase : Sigma (AnchorExtensionFiber Ω Z) → Ω)

/-- The projection from the glued space preserves the anchor weight and
pulls back every normalized ratio from the original space. -/
theorem anchorExtensionFirstCopy_weight_ratio :
    let α := B a
    let ν := anchorMeasure Q q α.1
    MeasurePreserving τ ν (anchorMeasure μ p a.1) ∧
      ∀ f : p.Space μ, (fun x => (B f).1 x / α.1 x) =ᵐ[ν]
        fun x => f.1 (τ x) / a.1 (τ x) := by
  dsimp only
  let α := B a
  let ν := anchorMeasure Q q α.1
  obtain ⟨hα, hoff⟩ := anchorExtensionFirstCopy_anchor_fibers a ρ hfst ha
  have hν : ν = Measure.map (Sigma.mk false) ρ :=
    anchorMeasure_eq_map_anchorExtensionFiber a ρ α hα hoff
  refine ⟨⟨measurable_anchorExtensionFirstBase, ?_⟩, ?_⟩
  · change Measure.map τ ν = _
    rw [hν, Measure.map_map measurable_anchorExtensionFirstBase (measurable_mk false)]
    exact hfst.map_eq
  · intro f
    change (fun x => (B f).1 x / α.1 x) =ᵐ[ν] _
    rw [hν]
    apply measurableEmbedding_anchorExtensionInclusion.ae_map_iff.mpr
    filter_upwards [ae_anchorExtensionFirstCopy_product a ρ hfst ha f, hα] with x hx h₁
    change (B f).1 ⟨false, x⟩ / α.1 ⟨false, x⟩ = f.1 x.1 / a.1 x.1
    rwa [h₁, div_one]

/-- Conditioning on the actual images of the parameters has the same
events as pulling back the original conditioning algebra, modulo the
image-anchor null sets. -/
theorem anchorConditioning_anchorExtensionFirstCopy {ι : Type*} (b : ι → p.Space μ) :
    let α := B a
    let ν := anchorMeasure Q q α.1
    let original := (anchorConditioning a.1 p (fun i x => (b i).1 x)).comap τ
    let image := anchorConditioning α.1 q (fun i x => (B (b i)).1 x)
    image ≤ conditioningWithNullSets original ν ∧ original ≤ conditioningWithNullSets image ν := by
  dsimp only
  let α := B a
  let ν := anchorMeasure Q q α.1
  obtain ⟨hα, hoff⟩ := anchorExtensionFirstCopy_anchor_fibers a ρ hfst ha
  have hν : ν = Measure.map (Sigma.mk false) ρ :=
    anchorMeasure_eq_map_anchorExtensionFiber a ρ α hα hoff
  have hpos : ∀ᵐ x ∂anchorMeasure μ p a.1, 0 < a.1 x := by
    apply (ae_withDensity_iff (variablePower_measurable p.measurable_toFun a.1.measurable p.one_le)).mpr
    filter_upwards [ae_nonneg_of_nakano_nonneg ha] with x hx hne
    exact lt_of_le_of_ne hx ((variablePower_anchor_ne_zero_iff a x).mp hne).symm
  have hposP := hfst.quasiMeasurePreserving.ae hpos
  let s : Set (Sigma (AnchorExtensionFiber Ω Z)) := {x | 0 < α.1 x}
  let t : Set (Sigma (AnchorExtensionFiber Ω Z)) := {x | 0 < a.1 (τ x)}
  have hs : s =ᵐ[ν] t := by
    rw [hν]
    apply measurableEmbedding_anchorExtensionInclusion.ae_map_iff.mpr
    filter_upwards [hα, hposP] with x h₁ h₂
    change (0 < α.1 ⟨false, x⟩) = (0 < a.1 x.1)
    exact propext (iff_of_true (h₁.symm ▸ zero_lt_one) h₂)
  have hp : s.indicator (q : Sigma (AnchorExtensionFiber Ω Z) → ℝ) =ᵐ[ν]
      t.indicator ((p : Ω → ℝ) ∘ τ) := by
    rw [hν]
    apply measurableEmbedding_anchorExtensionInclusion.ae_map_iff.mpr
    filter_upwards [hα, hposP] with x h₁ h₂
    have hsx : Sigma.mk false x ∈ s := by
      change 0 < α.1 ⟨false, x⟩
      rw [h₁]
      exact zero_lt_one
    have htx : Sigma.mk false x ∈ t := h₂
    rw [indicator_of_mem hsx, indicator_of_mem htx]
    rfl
  have hb (i : ι) := (anchorExtensionFirstCopy_weight_ratio a ρ hfst ha).2 (b i)
  simp only [anchorConditioning_comap]
  exact ⟨anchorConditioning_le_conditioningWithNullSets hs hp hb,
    anchorConditioning_le_conditioningWithNullSets hs.symm hp.symm (fun i => (hb i).symm)⟩

/-- The kernel over actual image parameters can be computed over the
pullback of the original parameter algebra. -/
theorem conditionalKernel_anchorExtensionFirstCopy {ι Y : Type*}
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (b : ι → p.Space μ) {F : Sigma (AnchorExtensionFiber Ω Z) → Y} (hF : Measurable F) :
    let α := B a
    let ν := anchorMeasure Q q α.1
    letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
    conditionalKernel (anchorConditioning α.1 q (fun i x => (B (b i)).1 x)) ν F =ᵐ[ν]
      conditionalKernel ((anchorConditioning a.1 p (fun i x => (b i).1 x)).comap τ) ν F := by
  dsimp only
  let α := B a
  letI : IsFiniteMeasure (anchorMeasure Q q α.1) := isFiniteMeasure_anchorMeasure α.property
  have h₁ := anchorConditioning_le_ambient α.1.measurable (anchorExtensionExponent p Z).measurable_toFun
    (fun i => (B (b i)).1.measurable)
  have h₂ := (MeasurableSpace.comap_mono (anchorConditioning_le_ambient
    a.1.measurable p.measurable_toFun (fun i => (b i).1.measurable))).trans
      (measurable_anchorExtensionFirstBase (Ω := Ω) (Z := Z)).comap_le
  obtain ⟨h₁₂, h₂₁⟩ := anchorConditioning_anchorExtensionFirstCopy a ρ hfst ha b
  exact conditionalKernel_ae_eq_of_same_aeEvents h₁ h₂ h₁₂ h₂₁ hF.aemeasurable

end

end ConditionalKernelsNondividing
