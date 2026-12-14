import ConditionalKernelsNondividing.AnchorComponentTransport
import ConditionalKernelsNondividing.AnchorNormalization
import ConditionalKernelsNondividing.RelativeProductLaw
import ConditionalKernelsNondividing.RelativeProductSeparation

/-! Sampling finitely many anchor ratios on an arbitrary ambient space. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {Ω : Type*} {m d : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {p : Exponent Ω} {μ : Measure Ω} {n : ℕ}
  (a : p.Space μ) (hm : m ≤ mΩ) (u : Fin n → p.Space μ)

local instance anchorSampling_finiteWeight : IsFiniteMeasure (anchorMeasure μ p a.1) :=
  isFiniteMeasure_anchorMeasure a.property

/-- Adjoin just the tuple of ratios using its conditional law. Only the
sampled coordinate needs to be a standard Borel space. -/
def anchorSamplingMeasure : Measure (Ω × (Fin n → ℝ)) :=
  relativeProduct hm (anchorMeasure μ p a.1)
    (conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u))

local notation "P" => anchorSamplingMeasure a hm u

instance : IsFiniteMeasure P := by
  unfold anchorSamplingMeasure
  infer_instance

/-- The first projection preserves the original anchor weight. -/
theorem measurePreserving_fst_anchorSampling :
    MeasurePreserving (Prod.fst : Ω × (Fin n → ℝ) → Ω) P (anchorMeasure μ p a.1) :=
  ⟨measurable_fst, relativeProduct_fst hm (anchorMeasure μ p a.1) _⟩

/-- Reading the sampled ratios gives the original conditional law even
after conditioning on the first-coordinate pullback of a larger algebra. -/
theorem conditionalKernel_anchorSampling (hmd : m ≤ d) (hd : d ≤ mΩ) :
    conditionalKernel (d.comap (Prod.fst : Ω × (Fin n → ℝ) → Ω)) P Prod.snd =ᵐ[P]
      fun x => conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u) x.1 := by
  have h := conditionalKernel_relativeProduct_comp_snd (μ := anchorMeasure μ p a.1) hmd hd
    (conditionalKernel m (anchorMeasure μ p a.1) (anchoredRatios a u)) (F := id) measurable_id
  simpa only [anchorSamplingMeasure, Function.id_comp, Kernel.map_id] using h


/-- Each sampled coordinate has the same scaled modular as the
corresponding normalized vector. The exponent must be measurable modulo
the anchor weight in the conditioning algebra. -/
theorem lintegral_sampledRatio_modular
    (hp : ∃ r : Ω → ℝ, Measurable[m] r ∧ r =ᵐ[anchorMeasure μ p a.1] (p : Ω → ℝ))
    (i : Fin n) (c : ℝ) :
    (∫⁻ x : Ω × (Fin n → ℝ), ENNReal.ofReal |c * x.2 i| ^ p x.1 ∂P) =
      p.modular (anchorMeasure μ p a.1) (c • anchorRatioLinear a (u i)).1 := by
  obtain ⟨r, hr, hrp⟩ := hp
  let F (x : Ω × (Fin n → ℝ)) := ENNReal.ofReal |c * x.2 i| ^ r x.1
  have hF : @Measurable (Ω × (Fin n → ℝ)) ℝ≥0∞
      (m.prod (inferInstance : MeasurableSpace (Fin n → ℝ))) _ F := by
    letI : MeasurableSpace Ω := m
    have hx : Measurable (fun x : Ω × (Fin n → ℝ) => c * x.2 i) :=
      measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)
    exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hx)).pow
      (hr.comp measurable_fst)
  have hrepr := (measurePreserving_fst_anchorSampling a hm u).quasiMeasurePreserving.ae_eq_comp hrp
  calc
    _ = ∫⁻ x, F x ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hrepr] with x hx
      change r x.1 = p x.1 at hx
      simp only [F, hx]
    _ = ∫⁻ ω, F (ω, anchoredRatios a u ω) ∂anchorMeasure μ p a.1 :=
      lintegral_relativeProduct_conditionalKernel hm
        (measurable_anchoredRatios a u).aemeasurable hF
    _ = p.modular (anchorMeasure μ p a.1) (c • anchorRatioLinear a (u i)).1 := by
      unfold Exponent.modular
      apply lintegral_congr_ae
      filter_upwards [hrp, ae_anchorRatioLinear a (u i),
        AEEqFun.coeFn_smul c (anchorRatioLinear a (u i)).1] with ω hpω hratio hsmul
      change r ω = p ω at hpω
      change (c • (anchorRatioLinear a (u i)).1) ω = c * (anchorRatioLinear a (u i)).1 ω at hsmul
      change ENNReal.ofReal |c * anchoredRatios a u ω i| ^ r ω =
        ENNReal.ofReal |(c • (anchorRatioLinear a (u i)).1) ω| ^ p ω
      rw [hpω, hsmul, hratio]
      rfl

end

end ConditionalKernelsNondividing
