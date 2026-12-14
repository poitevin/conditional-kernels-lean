import Nakano.Analysis.LuxemburgNorm
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# The lattice order on a bounded variable-exponent space

This file proves that the finite-modular carrier is closed under pointwise
lattice operations.  The inherited order is compatible with addition and
real scalar multiplication, and modular monotonicity makes the Luxemburg
norm solid.
-/

open scoped ENNReal
open MeasureTheory

namespace Nakano.Analysis

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Exponent

theorem memFinite_abs {p : Exponent Ω} {μ : Measure Ω} {f : Ω →ₘ[μ] ℝ}
    (hf : p.MemFinite μ f) : p.MemFinite μ |f| := by
  simpa [MemFinite, p.modular_abs μ f] using hf

theorem modular_mono_abs (p : Exponent Ω) (μ : Measure Ω)
    {f g : Ω →ₘ[μ] ℝ} (hfg : |f| ≤ |g|) :
    p.modular μ f ≤ p.modular μ g := by
  unfold modular
  apply Nakano.Analysis.modular_mono p f g
  · exact ae_of_all μ p.nonneg
  · have hcoe : ((|f| : Ω →ₘ[μ] ℝ) : Ω → ℝ) ≤ᵐ[μ]
        ((|g| : Ω →ₘ[μ] ℝ) : Ω → ℝ) := AEEqFun.coeFn_le.mpr hfg
    filter_upwards [hcoe, AEEqFun.coeFn_abs f, AEEqFun.coeFn_abs g] with ω hω hfω hgω
    simpa [hfω, hgω] using hω

theorem memFinite_mono_abs {p : Exponent Ω} {μ : Measure Ω}
    {f g : Ω →ₘ[μ] ℝ} (hfg : |f| ≤ |g|) (hg : p.MemFinite μ g) :
    p.MemFinite μ f :=
  (p.modular_mono_abs μ hfg).trans_lt hg

theorem memFinite_sup {p : Exponent Ω} {μ : Measure Ω}
    {f g : Ω →ₘ[μ] ℝ} (hf : p.MemFinite μ f) (hg : p.MemFinite μ g) :
    p.MemFinite μ (f ⊔ g) := by
  apply memFinite_mono_abs ?_ (memFinite_add (memFinite_abs hf) (memFinite_abs hg))
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (f ⊔ g), AEEqFun.coeFn_sup f g,
    AEEqFun.coeFn_abs (|f| + |g|), AEEqFun.coeFn_add |f| |g|,
    AEEqFun.coeFn_abs f, AEEqFun.coeFn_abs g] with
      ω habs hsup hrabs hadd hfabs hgabs
  rw [habs, hsup, hrabs, hadd, Pi.add_apply, hfabs, hgabs]
  calc
    |max (f ω) (g ω)| ≤ max |f ω| |g ω| := abs_max_le_max_abs_abs
    _ ≤ |f ω| + |g ω| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    _ = |(|f ω| + |g ω|)| :=
      (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm

theorem memFinite_inf {p : Exponent Ω} {μ : Measure Ω}
    {f g : Ω →ₘ[μ] ℝ} (hf : p.MemFinite μ f) (hg : p.MemFinite μ g) :
    p.MemFinite μ (f ⊓ g) := by
  apply memFinite_mono_abs ?_ (memFinite_add (memFinite_abs hf) (memFinite_abs hg))
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (f ⊓ g), AEEqFun.coeFn_inf f g,
    AEEqFun.coeFn_abs (|f| + |g|), AEEqFun.coeFn_add |f| |g|,
    AEEqFun.coeFn_abs f, AEEqFun.coeFn_abs g] with
      ω habs hinf hrabs hadd hfabs hgabs
  rw [habs, hinf, hrabs, hadd, Pi.add_apply, hfabs, hgabs]
  calc
    |min (f ω) (g ω)| ≤ max |f ω| |g ω| := abs_min_le_max_abs_abs
    _ ≤ |f ω| + |g ω| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    _ = |(|f ω| + |g ω|)| :=
      (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm

noncomputable instance Space.instLattice (p : Exponent Ω) (μ : Measure Ω) :
    Lattice (p.Space μ) :=
  Subtype.lattice (fun _ _ hf hg ↦ memFinite_sup hf hg)
    (fun _ _ hf hg ↦ memFinite_inf hf hg)

@[simp]
theorem Space.coe_sup (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    ((f ⊔ g : p.Space μ) : Ω →ₘ[μ] ℝ) =
      (f : Ω →ₘ[μ] ℝ) ⊔ (g : Ω →ₘ[μ] ℝ) :=
  rfl

@[simp]
theorem Space.coe_inf (p : Exponent Ω) (μ : Measure Ω) (f g : p.Space μ) :
    ((f ⊓ g : p.Space μ) : Ω →ₘ[μ] ℝ) =
      (f : Ω →ₘ[μ] ℝ) ⊓ (g : Ω →ₘ[μ] ℝ) :=
  rfl

@[simp]
theorem Space.coe_abs (p : Exponent Ω) (μ : Measure Ω) (f : p.Space μ) :
    ((|f| : p.Space μ) : Ω →ₘ[μ] ℝ) = |(f : Ω →ₘ[μ] ℝ)| :=
  rfl

theorem admissibleScales_mono_abs (p : Exponent Ω) (μ : Measure Ω)
    {f g : p.Space μ} (hfg : |f| ≤ |g|) :
    p.admissibleScales μ g ⊆ p.admissibleScales μ f := by
  intro c hc
  change 0 < c ∧ p.modular μ (c⁻¹ • (g : Ω →ₘ[μ] ℝ)) ≤ 1 at hc
  change 0 < c ∧ p.modular μ (c⁻¹ • (f : Ω →ₘ[μ] ℝ)) ≤ 1
  refine ⟨hc.1, (p.modular_mono_abs μ ?_).trans hc.2⟩
  have hfg' : |(f : Ω →ₘ[μ] ℝ)| ≤ |(g : Ω →ₘ[μ] ℝ)| := hfg
  rw [← AEEqFun.coeFn_le]
  have hfgAE := AEEqFun.coeFn_le.mpr hfg'
  filter_upwards [hfgAE, AEEqFun.coeFn_abs (f : Ω →ₘ[μ] ℝ),
    AEEqFun.coeFn_abs (g : Ω →ₘ[μ] ℝ),
    AEEqFun.coeFn_abs (c⁻¹ • (f : Ω →ₘ[μ] ℝ)),
    AEEqFun.coeFn_abs (c⁻¹ • (g : Ω →ₘ[μ] ℝ)),
    AEEqFun.coeFn_smul c⁻¹ (f : Ω →ₘ[μ] ℝ),
    AEEqFun.coeFn_smul c⁻¹ (g : Ω →ₘ[μ] ℝ)] with
      ω hω hfabs hgabs hsfabs hsgabs hsf hsg
  rw [hsfabs, hsgabs, hsf, hsg, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
  simpa [hfabs, hgabs] using mul_le_mul_of_nonneg_left hω (abs_nonneg c⁻¹)

theorem luxemburgGauge_mono_abs (p : Exponent Ω) (μ : Measure Ω)
    {f g : p.Space μ} (hfg : |f| ≤ |g|) :
    p.luxemburgGauge μ f ≤ p.luxemburgGauge μ g := by
  apply le_csInf (p.admissibleScales_nonempty μ g)
  intro c hc
  apply csInf_le (p.admissibleScales_bddBelow μ f)
  exact p.admissibleScales_mono_abs μ hfg hc

noncomputable instance Space.instIsOrderedAddMonoid
    (p : Exponent Ω) (μ : Measure Ω) : IsOrderedAddMonoid (p.Space μ) where
  add_le_add_left := by
    intro f g hfg h
    change (f.1 + h.1 : Ω →ₘ[μ] ℝ) ≤ g.1 + h.1
    have hfg' : (f.1 : Ω →ₘ[μ] ℝ) ≤ g.1 := hfg
    rw [← AEEqFun.coeFn_le] at hfg' ⊢
    filter_upwards [hfg', AEEqFun.coeFn_add f.1 h.1,
      AEEqFun.coeFn_add g.1 h.1] with ω hω hfω hgω
    rw [hfω, hgω, Pi.add_apply, Pi.add_apply]
    exact add_le_add_left hω (h.1 ω)

noncomputable instance Space.instIsOrderedModule
    (p : Exponent Ω) (μ : Measure Ω) : IsOrderedModule ℝ (p.Space μ) where
  toPosSMulMono :=
    { smul_le_smul_of_nonneg_left := by
        intro c hc f g hfg
        change (c • f.1 : Ω →ₘ[μ] ℝ) ≤ c • g.1
        have hfg' : (f.1 : Ω →ₘ[μ] ℝ) ≤ g.1 := hfg
        rw [← AEEqFun.coeFn_le] at hfg' ⊢
        filter_upwards [hfg', AEEqFun.coeFn_smul c f.1,
          AEEqFun.coeFn_smul c g.1] with ω hω hfω hgω
        rw [hfω, hgω, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hω hc }
  toSMulPosMono :=
    { smul_le_smul_of_nonneg_right := by
        intro f hf c d hcd
        change (c • f.1 : Ω →ₘ[μ] ℝ) ≤ d • f.1
        have hf' : (0 : Ω →ₘ[μ] ℝ) ≤ f.1 := hf
        rw [← AEEqFun.coeFn_le] at hf' ⊢
        filter_upwards [hf', (AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)),
          AEEqFun.coeFn_smul c f.1, AEEqFun.coeFn_smul d f.1] with ω hω h0 hfω hgω
        rw [hfω, hgω, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcd (by simpa [h0] using hω) }

noncomputable instance Space.instHasSolidNorm
    (p : Exponent Ω) (μ : Measure Ω) : HasSolidNorm (p.Space μ) where
  solid := by
    intro f g hfg
    rw [Space.norm_eq_luxemburgGauge, Space.norm_eq_luxemburgGauge]
    exact p.luxemburgGauge_mono_abs μ hfg

end Exponent

end

end Nakano.Analysis
