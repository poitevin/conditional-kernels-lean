import Axioms2.SigmaMeasure
import Nakano.Analysis.LuxemburgLattice

/-! Fiberwise coordinates and modular for an arbitrary direct sum of measure spaces. -/

namespace Axioms2.SigmaMeasure

open MeasureTheory Filter Nakano.Analysis
open scoped ENNReal Topology

noncomputable section

universe u w

variable {ι : Type u} {Ω : ι → Type w} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i))

private theorem quasiMeasurePreserving_mk (i : ι) :
    Measure.QuasiMeasurePreserving (Sigma.mk i) (μ i) (measure μ) :=
  ⟨measurable_mk i, Measure.absolutelyContinuous_of_le
    (Measure.le_sum (fun j => Measure.map (Sigma.mk j) (μ j)) i)⟩

/-- Restriction of an a.e. class to one fiber. -/
def fiber (i : ι) (f : Sigma Ω →ₘ[measure μ] ℝ) : Ω i →ₘ[μ i] ℝ :=
  f.compQuasiMeasurePreserving (Sigma.mk i) (quasiMeasurePreserving_mk μ i)

theorem ae_fiber (i : ι) (f : Sigma Ω →ₘ[measure μ] ℝ) :
    fiber μ i f =ᵐ[μ i] fun ω => f ⟨i, ω⟩ :=
  AEEqFun.coeFn_compQuasiMeasurePreserving _ _

theorem eq_of_fiber_eq {f g : Sigma Ω →ₘ[measure μ] ℝ}
    (h : ∀ i, fiber μ i f = fiber μ i g) : f = g := by
  apply AEEqFun.ext
  apply (ae_iff μ (measurableSet_eq_fun f.measurable g.measurable)).mpr
  intro i
  exact (ae_fiber μ i f).symm.trans (by rw [h i]; exact ae_fiber μ i g)

/-- Glue fiberwise a.e. classes using their measurable representatives. -/
def glue (f : ∀ i, Ω i →ₘ[μ i] ℝ) : Sigma Ω →ₘ[measure μ] ℝ :=
  AEEqFun.mk (fun ω => f ω.1 ω.2)
    ((measurable_iff.mpr fun i => (f i).measurable).aestronglyMeasurable)

theorem fiber_glue (f : ∀ i, Ω i →ₘ[μ i] ℝ) (i : ι) :
    fiber μ i (glue μ f) = f i := by
  apply AEEqFun.ext
  apply (ae_fiber μ i (glue μ f)).trans
  exact (AEEqFun.coeFn_mk _ _).comp_tendsto (quasiMeasurePreserving_mk μ i).tendsto_ae

def fiberLinear (i : ι) : (Sigma Ω →ₘ[measure μ] ℝ) →ₗ[ℝ] (Ω i →ₘ[μ i] ℝ) where
  toFun := fiber μ i
  map_add' f g := by
    apply AEEqFun.ext
    filter_upwards [ae_fiber μ i (f + g), ae_fiber μ i f, ae_fiber μ i g,
      AEEqFun.coeFn_add (fiber μ i f) (fiber μ i g),
      (AEEqFun.coeFn_add f g).comp_tendsto (quasiMeasurePreserving_mk μ i).tendsto_ae]
      with ω hfg hf hg hlocal hglobal
    exact hfg.trans (hglobal.trans (by simpa [hf, hg] using hlocal.symm))
  map_smul' c f := by
    apply AEEqFun.ext
    filter_upwards [ae_fiber μ i (c • f), ae_fiber μ i f, AEEqFun.coeFn_smul c (fiber μ i f),
      (AEEqFun.coeFn_smul c f).comp_tendsto (quasiMeasurePreserving_mk μ i).tendsto_ae]
      with ω hcf hf hlocal hglobal
    exact hcf.trans (hglobal.trans (by simpa [hf] using hlocal.symm))

theorem fiber_abs (i : ι) (f : Sigma Ω →ₘ[measure μ] ℝ) :
    fiber μ i |f| = |fiber μ i f| := by
  apply AEEqFun.ext
  filter_upwards [ae_fiber μ i |f|, ae_fiber μ i f, AEEqFun.coeFn_abs (fiber μ i f),
    (AEEqFun.coeFn_abs f).comp_tendsto (quasiMeasurePreserving_mk μ i).tendsto_ae]
    with ω habs hf hlocal hglobal
  exact habs.trans (hglobal.trans (by simpa [hf] using hlocal.symm))

/-- Fiberwise gluing is linear. -/
def glueLinear : (∀ i, Ω i →ₘ[μ i] ℝ) →ₗ[ℝ] (Sigma Ω →ₘ[measure μ] ℝ) where
  toFun := glue μ
  map_add' f g := by
    apply eq_of_fiber_eq μ
    intro i
    change fiber μ i (glue μ (f + g)) =
      fiberLinear μ i (glue μ f + glue μ g)
    rw [fiber_glue, map_add]
    change f i + g i = fiber μ i (glue μ f) + fiber μ i (glue μ g)
    rw [fiber_glue, fiber_glue]
  map_smul' c f := by
    apply eq_of_fiber_eq μ
    intro i
    change fiber μ i (glue μ (c • f)) = fiberLinear μ i (c • glue μ f)
    rw [fiber_glue, map_smul]
    change c • f i = c • fiber μ i (glue μ f)
    rw [fiber_glue]

theorem glue_abs (f : ∀ i, Ω i →ₘ[μ i] ℝ) :
    glue μ (fun i => |f i|) = |glue μ f| := by
  apply eq_of_fiber_eq μ
  intro i
  rw [fiber_glue, fiber_abs, fiber_glue]

variable {p : Exponent (Sigma Ω)} {q : ∀ i, Exponent (Ω i)}
  (hp : ∀ i ω, p ⟨i, ω⟩ = q i ω)

include hp in
/-- The modular of a global a.e. class is the sum of the modulars of its fibers. -/
theorem modular_eq_tsum (f : Sigma Ω →ₘ[measure μ] ℝ) :
    p.modular (measure μ) f = ∑' i, (q i).modular (μ i) (fiber μ i f) := by
  change (∫⁻ ω, variablePower p f ω ∂measure μ) = _
  rw [lintegral_eq_tsum μ (variablePower_measurable p.measurable_toFun f.measurable p.one_le)]
  congr 1
  funext i
  symm
  calc
    (q i).modular (μ i) (fiber μ i f) =
        Nakano.Analysis.modular (μ i) (q i) (fun ω => f ⟨i, ω⟩) :=
      modular_congr_ae (ae_eq_refl _) (ae_fiber μ i f)
    _ = ∫⁻ ω, variablePower p f ⟨i, ω⟩ ∂μ i := by
      apply lintegral_congr
      intro ω
      simp only [variablePower, hp]

include hp in
theorem modular_glue (f : ∀ i, Ω i →ₘ[μ i] ℝ) :
    p.modular (measure μ) (glue μ f) = ∑' i, (q i).modular (μ i) (f i) := by
  rw [modular_eq_tsum μ hp]
  simp_rw [fiber_glue]

end
end Axioms2.SigmaMeasure
