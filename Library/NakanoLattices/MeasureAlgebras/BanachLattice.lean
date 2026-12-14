import NakanoLattices.MeasureAlgebras.ModularProperties

/-! Quantitative properties of the Luxemburg norm on the original Nakano lattice. -/

namespace NakanoLattices.BooleanNakanoData

open ConditionalKernelsNondividing Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

variable {K : CompactNakanoRange} (B : BooleanNakanoData K)

local notation "Θ[" f "]" => B.modular f B.exponent
local notation "E" => B.linearIsometryEquiv
local notation "P" => B.representedExponent
local notation "μ" => B.stoneMeasure
local notation "scalarRing" => intrinsicScalarCommRing μ B.eventIso B.eventIso_bot B.eventIso_top
local notation "scalarAlgebra" =>
  intrinsicScalarRealAlgebra μ B.eventIso B.eventIso_bot B.eventIso_top

private theorem spaceModular_rep (f : B.Space) : Θ[f.1] = (P).modular μ (E f).1 :=
  B.modular_rep f.1

private theorem space_smul_val (t : ℝ) (f : B.Space) :
    letI := scalarRing
    letI := scalarAlgebra
    (t • f : B.Space).1 = t • f.1 := by
  letI := scalarRing
  letI := scalarAlgebra
  let A : B.Scalar ≃ₐ[ℝ] (BooleanStonePoint B.Events →ₘ[μ] ℝ) :=
    (B.scalarIso).toEquiv.algEquiv ℝ
  apply (B.scalarIso).injective
  have h : B.scalarIso (t • f : B.Space).1 = t • B.scalarIso f.1 :=
    congrArg (fun u : (P).Space μ => u.1) (map_smul (E) t f)
  exact h.trans (map_smul A t f.1).symm

/-- Dividing a nonzero vector by its Luxemburg norm gives distribution modular one. -/
theorem modular_inv_norm_smul_eq_one (f : B.Space) (hf : f ≠ 0) :
    Θ[(‖f‖⁻¹ • f : B.Space).1] = 1 := by
  rw [B.spaceModular_rep, map_smul (E), ← (E).norm_map f]
  apply ConditionalKernelsNondividing.modular_inv_norm_smul_eq_one
  intro h
  apply hf
  apply (E).injective
  rwa [map_zero (E)]

theorem norm_le_one_iff_modular_le_one (f : B.Space) : ‖f‖ ≤ 1 ↔ Θ[f.1] ≤ 1 := by
  rw [B.spaceModular_rep, ← (E).norm_map f, Exponent.Space.norm_eq_luxemburgGauge]
  exact (P).luxemburgGauge_le_one_iff_modular_le_one μ (E f)

/-- The closed unit ball of the original Nakano lattice is its modular sublevel set. -/
theorem closedBall_eq_modular_le_one :
    Metric.closedBall (0 : B.Space) 1 = {f | Θ[f.1] ≤ 1} := by
  ext f
  exact mem_closedBall_zero_iff.trans (B.norm_le_one_iff_modular_le_one f)

/-- The exact norm–modular bounds at both endpoints of the compact exponent range. -/
theorem modular_norm_bounds (f : B.Space) :
    ENNReal.ofReal (min (‖f‖ ^ K.lower) (‖f‖ ^ K.upper)) ≤ Θ[f.1] ∧
      Θ[f.1] ≤ ENNReal.ofReal (max (‖f‖ ^ K.lower) (‖f‖ ^ K.upper)) := by
  by_cases hf : f = 0
  · subst f
    have h0 : Θ[(0 : B.Space).1] = 0 := by
      rw [B.spaceModular_rep, map_zero (E)]
      exact (P).modular_zero μ
    have hr : 0 < K.lower := zero_lt_one.trans_le (P).one_le_lower
    have hs : 0 < K.upper := hr.trans_le (P).lower_le_upper
    simp only [norm_zero, Real.zero_rpow hr.ne', Real.zero_rpow hs.ne',
      min_self, max_self, ENNReal.ofReal_zero, h0, le_refl, and_self]
  · have hn := norm_pos_iff.mpr hf
    let u : B.Space := ‖f‖⁻¹ • f
    have hu : Θ[u.1] = 1 := B.modular_inv_norm_smul_eq_one f hf
    have hscale : ‖f‖ • u = f := by
      change ‖f‖ • (‖f‖⁻¹ • f) = f
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h := B.modular_scaling u.1 hn
    rw [← B.space_smul_val, hscale, hu, mul_one, mul_one] at h
    exact h

/-- At a constant exponent the Luxemburg norm is the real `p₀`-th root
of the original modular, including at the zero vector. -/
theorem norm_eq_modular_rpow_of_const_exponent (f : B.Space) {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : B.exponent = intrinsicScalarConst μ B.eventIso B.eventIso_bot B.eventIso_top p₀) :
    ‖f‖ = Θ[f.1].toReal ^ (1 / p₀) := by
  let I : WeightedDefect.ExponentInterval := ⟨p₀, p₀, hp₀, le_rfl⟩
  have hconst : B.scalarIso B.exponent = AEEqFun.const _ p₀ := by
    rw [hp]
    exact intrinsicScalarConst_rep μ B.eventIso B.eventIso_bot B.eventIso_top p₀
  have hrep := B.exponent_rep
  rw [hconst] at hrep
  have hI : ∀ᵐ x ∂μ, P x ∈ Icc I.lower I.upper := by
    have hc : (AEEqFun.const _ p₀ : BooleanStonePoint B.Events →ₘ[μ] ℝ) =ᵐ[μ]
        fun _ => p₀ := AEEqFun.coeFn_const _ _
    filter_upwards [hrep, hc] with x hx hx₀
    change P x ∈ Icc p₀ p₀
    rw [← hx, hx₀]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hlow, hupp⟩ := modular_norm_endpoint_bounds I hI (E f)
  have hpow : Θ[f.1] = ENNReal.ofReal (‖f‖ ^ p₀) := by
    simp only [I, min_self, max_self, (E).norm_map f] at hlow hupp
    rw [B.spaceModular_rep, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) (zero_le_one.trans hp₀)]
    exact le_antisymm hupp hlow
  rw [hpow, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg f) _), one_div,
    Real.rpow_rpow_inv (norm_nonneg f) (zero_lt_one.trans_le hp₀).ne']

/-- Norm convergence to zero is equivalent to convergence of the original modulars to zero. -/
theorem tendsto_zero_iff_modular_tendsto_zero {ι : Type*} (f : ι → B.Space) (l : Filter ι) :
    Tendsto f l (𝓝 0) ↔ Tendsto (fun i => Θ[(f i).1]) l (𝓝 0) := by
  let I : WeightedDefect.ExponentInterval :=
    ⟨K.lower, K.upper, (P).one_le_lower, (P).lower_le_upper⟩
  have hI : ∀ᵐ x ∂μ, P x ∈ Icc I.lower I.upper :=
    ae_of_all μ fun x => ⟨(P).lower_le x, (P).le_upper x⟩
  rw [(E).isometry.tendsto_nhds_iff, map_zero (E)]
  simpa only [B.spaceModular_rep, Function.comp_apply] using
    ConditionalKernelsNondividing.tendsto_zero_iff_modular_tendsto_zero I hI (E ∘ f) l

end
end NakanoLattices.BooleanNakanoData
