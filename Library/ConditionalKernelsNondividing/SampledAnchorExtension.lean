import Axioms2.LocalizedNecessity
import ConditionalKernelsNondividing.AnchorSampling
import ConditionalKernelsNondividing.AnchoredExtension
import ConditionalKernelsNondividing.ModularTests
import ContinuousLogic.ModelCompletion

/-! Realizing the sampled ratios in an extension with the original complementary band. -/

namespace ConditionalKernelsNondividing

open Axioms2.SigmaMeasure ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.Analysis Nakano.ContinuousLogic ProbabilityTheory
open scoped ENNReal

noncomputable section

universe v

variable {Ω : Type v} {m d : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {p : Exponent Ω} {μ : Measure Ω} {n : ℕ}
  (a : p.Space μ) (hm : m ≤ mΩ) (u : Fin n → p.Space μ)

local notation "P" => anchorSamplingMeasure a hm u
local notation "fiberExp" => pullbackExponent p (measurable_fst : Measurable (Prod.fst : Ω × (Fin n → ℝ) → Ω))

local instance sampledAnchorExtension_finiteWeight : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

/-- The sampled coordinates belong to the weighted Nakano space and
preserve every scaled modular. For a supported source coordinate, this
also preserves the norm in the original model. -/
theorem exists_sampledAnchorRatios
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ)) :
    ∃ w : Fin n → Exponent.Space fiberExp P,
      (∀ i, (w i).1 =ᵐ[P] (fun x => x.2 i)) ∧
      (∀ i (c : ℝ), (fiberExp).modular P (c • w i).1 =
        p.modular (anchorMeasure μ p a.1) (c • anchorRatioLinear a (u i)).1) ∧
      ∀ i, u i ∈ principalBand a → ‖w i‖ = ‖u i‖ := by
  let coord (i : Fin n) : Ω × (Fin n → ℝ) → ℝ := fun x => x.2 i
  have hcoord (i : Fin n) : Measurable (coord i) := (measurable_pi_apply i).comp measurable_snd
  have hscaled (i : Fin n) (c : ℝ) :
      (fiberExp).modular P (c • AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable) =
        p.modular (anchorMeasure μ p a.1) (c • anchorRatioLinear a (u i)).1 := by
    rw [← lintegral_sampledRatio_modular a hm u hp i c]
    unfold Exponent.modular
    apply lintegral_congr_ae
    filter_upwards [AEEqFun.coeFn_mk (coord i) (hcoord i).aestronglyMeasurable,
      AEEqFun.coeFn_smul c (AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable)]
      with x hx hc
    change (c • AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable) x =
      c * AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable x at hc
    rw [variablePower, hc, hx]
    rfl
  let w (i : Fin n) : Exponent.Space fiberExp P :=
    ⟨AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable, by
      change (fiberExp).modular P (AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable) < ∞
      rw [show (fiberExp).modular P (AEEqFun.mk (coord i) (hcoord i).aestronglyMeasurable) =
          p.modular (anchorMeasure μ p a.1) (anchorRatioLinear a (u i)).1 by
        simpa only [one_smul] using hscaled i 1]
      exact (anchorRatioLinear a (u i)).property⟩
  refine ⟨w, fun i => AEEqFun.coeFn_mk _ _, hscaled, ?_⟩
  intro i hi
  have hnorm : ‖w i‖ = ‖anchorRatioLinear a (u i)‖ :=
    norm_eq_of_pos_smul_modular_eq (f := w i) (g := anchorRatioLinear a (u i)) (fun c _ => hscaled i c)
  exact hnorm.trans (norm_anchorRatioLinear_of_mem_principalBand a (u i) hi)

local notation "Q" => anchorExtensionMeasure a P
local notation "extensionExp" => anchorExtensionExponent p (Fin n → ℝ)
local notation "baseCopy" => anchorExtensionFirstCopy a P (measurePreserving_fst_anchorSampling a hm u)

set_option maxHeartbeats 800000 in
/-- The glued extension contains a supported tuple with the original
coordinate norms. In the weight of the image anchor its kernel over
every larger first-coordinate algebra is the original kernel pulled
back from the base. -/
theorem exists_anchoredSampleExtension (hmd : m ≤ d) (hd : d ≤ mΩ) (ha : 0 ≤ a)
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ))
    (hu : ∀ i, u i ∈ principalBand a) :
    let α := baseCopy ha a
    let ν := anchorMeasure Q extensionExp α.1
    letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
    ∃ w : Fin n → Exponent.Space extensionExp Q,
      (∀ i, ‖w i‖ = ‖u i‖) ∧
      (∀ i, w i ∈ principalBand α) ∧
      conditionalKernel (d.comap anchorExtensionFirstBase) ν (anchoredRatios α w) =ᵐ[ν]
        fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u)
          (anchorExtensionFirstBase x) := by
  dsimp only
  let α := baseCopy ha a
  let ν := anchorMeasure Q extensionExp α.1
  let τ : Sigma (AnchorExtensionFiber Ω (Fin n → ℝ)) → Ω := anchorExtensionFirstBase
  let e : Ω × (Fin n → ℝ) → Sigma (AnchorExtensionFiber Ω (Fin n → ℝ)) :=
    Sigma.mk (β := AnchorExtensionFiber Ω (Fin n → ℝ)) false
  letI : IsFiniteMeasure ν := isFiniteMeasure_anchorMeasure α.property
  obtain ⟨v, hv, _, hnorm⟩ := exists_sampledAnchorRatios a hm u hp
  let w := fun i => anchorExtensionSupportedLift a P (v i)
  obtain ⟨hα, hoff⟩ := anchorExtensionFirstCopy_anchor_fibers a P
    (measurePreserving_fst_anchorSampling a hm u) ha
  have hν : ν = Measure.map e P := anchorMeasure_eq_map_anchorExtensionFiber a P α hα hoff
  have hnorm' (i : Fin n) : ‖w i‖ = ‖v i‖ :=
    norm_eq_of_pos_smul_modular_eq (f := w i) (g := v i) (fun c _ =>
      modular_smul_anchorExtensionSupportedLift a P c (v i))
  refine ⟨w, fun i => (hnorm' i).trans (hnorm i (hu i)), ?_, ?_⟩
  · intro i
    apply mem_principalBand_of_ae_anchorExtensionFiber a P hα
    have h := (ae_fiber (anchorExtensionMeasures a P) true (w i).1).symm
    rw [show fiber (anchorExtensionMeasures a P) true (w i).1 = 0 from
      fiber_anchorExtensionSupportedLift_complement a P (v i)] at h
    exact h.trans AEEqFun.coeFn_zero
  · let F := anchoredRatios α w
    have hF : Measurable F := measurable_anchoredRatios α w
    have he : MeasurePreserving e P ν := ⟨measurable_mk false, hν.symm⟩
    have hD : d.comap τ ≤ (inferInstance : MeasurableSpace (Sigma (AnchorExtensionFiber Ω (Fin n → ℝ)))) :=
      (MeasurableSpace.comap_mono hd).trans measurable_anchorExtensionFirstBase.comap_le
    have hobs : F ∘ e =ᵐ[P] (Prod.snd : Ω × (Fin n → ℝ) → Fin n → ℝ) := by
      have hcoord (i : Fin n) :
          (fun x : Ω × (Fin n → ℝ) => (w i).1 ⟨false, x⟩) =ᵐ[P] fun x => x.2 i := by
        have h := (ae_fiber (anchorExtensionMeasures a P) false (w i).1).symm
        rw [show fiber (anchorExtensionMeasures a P) false (w i).1 = (v i).1 from
          fiber_anchorExtensionSupportedLift_product a P (v i)] at h
        exact h.trans (hv i)
      filter_upwards [ae_all_iff.mpr hcoord, hα] with x hx h₁
      funext i
      change (w i).1 ⟨false, x⟩ / α.1 ⟨false, x⟩ = x.2 i
      rw [h₁, div_one, hx i]
    have htransport := conditionalKernel_comp_measurePreserving he hD hF
    have hcomap : (d.comap τ).comap e = d.comap (Prod.fst : Ω × (Fin n → ℝ) → Ω) := by
      rw [MeasurableSpace.comap_comp]
      rfl
    rw [hcomap] at htransport
    have hchange : conditionalKernel (d.comap (Prod.fst : Ω × (Fin n → ℝ) → Ω)) P (F ∘ e) =
        conditionalKernel (d.comap Prod.fst) P Prod.snd := conditionalKernel_congr_ae hobs
    rw [hchange] at htransport
    have hlaw := conditionalKernel_anchorSampling a hm u hmd hd
    have htarget : conditionalKernel (d.comap τ) ν F =ᵐ[Measure.map e P]
        fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u) (τ x) :=
      measurableEmbedding_anchorExtensionInclusion.ae_map_iff.mpr (htransport.symm.trans hlaw)
    rwa [← hν] at htarget

/-- Under uniform quantifier elimination, the glued sampling presentation
is an elementary extension via the first-coordinate copy. -/
def anchorSamplingElementaryEmbedding {parameters : LanguageParameters}
    {interval : WeightedDefect.ExponentInterval}
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) (hinterval : interval.Contains p)
    (hessential : p.HasEssentialRange μ (Set.Icc interval.lower interval.upper))
    (hqe : Theory.HasUniformQuantifierElimination.{0, 0, 0, v} (Axioms2.theory parameters interval))
    (ha : 0 ≤ a) :
    ElementaryEmbedding (standardNakanoStructure parameters p μ hp).toPrestructure
      (standardNakanoStructure parameters extensionExp Q hp).toPrestructure := by
  let hfst := measurePreserving_fst_anchorSampling a hm u
  let embed := standardNakanoEmbedding (q := extensionExp) (ν := Q)
    hp hp (baseCopy ha) (modular_anchorExtensionFirstCopy a P hfst ha)
  exact ⟨embed, hqe.isElementary
    (Axioms2.strictlyLocalizable_standard_models parameters p μ hp D interval hμ hinterval hessential)
    (Axioms2.strictlyLocalizable_standard_models parameters extensionExp Q hp
      (anchorExtensionStrictLocalization a P D) interval
      (isAtomlessMeasure_anchorExtension a P hfst hμ) hinterval
      ((hasEssentialRange_anchorExtension_iff a P hfst _).mpr hessential)) embed⟩

end

end ConditionalKernelsNondividing
