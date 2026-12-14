import ConditionalKernelsNondividing.QuantifierFreeTermLimits
import Nakano.ContinuousLogic.StandardModel

/-! Norm continuity of modular tests on semantic norm balls follows
from the actual many-ball modular predicate and its normalization. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters}

theorem continuous_realModular_closedBall (hp : parameters.Compatible p) (R : BallRadius) :
    Continuous (fun z : ClosedBall (p.Space μ) R => p.realModular μ z.1) := by
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let Γ : Context (nakanoSignature parameters) 1 := fun _ => R
  let φ : Formula (nakanoSignature parameters) Γ :=
    .predicate (.modular R) (fun _ => .variable (.ofIndex 0))
  have htuple : Continuous (fun z : ClosedBall (p.Space μ) R =>
      (fun _ : Fin 1 => z : M.Assignment Γ)) := continuous_pi fun _ => continuous_id
  have h := (continuous_subtype_val.comp ((φ.realize_uniformContinuous M).continuous.comp htuple)).mul_const
    (modularBound parameters R : ℝ)
  have hB : (modularBound parameters R : ℝ) ≠ 0 := by
    exact_mod_cast (modularBound_pos parameters R).ne'
  have heq : (fun z : ClosedBall (p.Space μ) R =>
      ((φ.realize M (fun _ => z) : TruthValue) : ℝ) * (modularBound parameters R : ℝ)) =
        (fun z => p.realModular μ z.1) := by
    funext z
    change p.realModular μ z.1 / (modularBound parameters R : ℝ) *
      (modularBound parameters R : ℝ) = p.realModular μ z.1
    exact div_mul_cancel₀ _ hB
  change Continuous (fun z : ClosedBall (p.Space μ) R =>
    ((φ.realize M (fun _ => z) : TruthValue) : ℝ) * (modularBound parameters R : ℝ)) at h
  rw [heq] at h
  exact h

theorem tendsto_realModular_of_tendsto_of_norm_bounded
    (hp : parameters.Compatible p) (R : BallRadius) (f : ℕ → p.Space μ) (z : p.Space μ)
    (hf : ∀ n, ‖f n‖ ≤ ((R : ℕ) : ℝ)) (hz : ‖z‖ ≤ ((R : ℕ) : ℝ))
    (hlim : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun n => p.realModular μ (f n)) atTop (𝓝 (p.realModular μ z)) := by
  let F : ℕ → ClosedBall (p.Space μ) R := fun n => ⟨f n, hf n⟩
  let Z : ClosedBall (p.Space μ) R := ⟨z, hz⟩
  have hsub : Tendsto F atTop (𝓝 Z) := by
    apply tendsto_subtype_rng.mpr
    exact hlim
  have hc : Continuous (fun v : ClosedBall (p.Space μ) R => p.realModular μ v.1) :=
    continuous_realModular_closedBall (parameters := parameters) (p := p) (μ := μ) hp R
  have h : Tendsto (fun n => p.realModular μ (F n).1) atTop (𝓝 (p.realModular μ Z.1)) :=
    (hc.tendsto Z).comp hsub
  exact h

theorem tendsto_realModular_smul_of_tendsto_of_norm_bounded
    (hp : parameters.Compatible p) (R : BallRadius) (f : ℕ → p.Space μ) (z : p.Space μ)
    (hf : ∀ n, ‖f n‖ ≤ ((R : ℕ) : ℝ)) (hz : ‖z‖ ≤ ((R : ℕ) : ℝ))
    (hlim : Tendsto f atTop (𝓝 z)) (c : ℝ) :
    Tendsto (fun n => p.realModular μ (c • f n)) atTop (𝓝 (p.realModular μ (c • z))) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (|c| * ((R : ℕ) : ℝ))
  let S : BallRadius := ⟨k + 1, Nat.succ_pos k⟩
  have hscale (v : p.Space μ) (hv : ‖v‖ ≤ ((R : ℕ) : ℝ)) :
      ‖c • v‖ ≤ ((S : ℕ) : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg c)).trans
      (hk.trans (by exact_mod_cast Nat.le_succ k))
  exact tendsto_realModular_of_tendsto_of_norm_bounded hp S
    (fun n => c • f n) (c • z) (fun n => hscale (f n) (hf n)) (hscale z hz) (hlim.const_smul c)

/-- A convergent source sequence and its limit fit in a single positive
integral semantic ball, independently of any syntactic term radii. -/
theorem exists_ballRadius_bound_of_tendsto (f : ℕ → p.Space μ) (z : p.Space μ)
    (hlim : Tendsto f atTop (𝓝 z)) :
    ∃ R : BallRadius, (∀ n, ‖f n‖ ≤ ((R : ℕ) : ℝ)) ∧ ‖z‖ ≤ ((R : ℕ) : ℝ) := by
  obtain ⟨C, _, hC⟩ := cauchySeq_bdd hlim.cauchySeq
  obtain ⟨k, hk⟩ := exists_nat_ge (max (C + ‖f 0‖) ‖z‖)
  let R : BallRadius := ⟨k + 1, Nat.succ_pos k⟩
  have hkR : (k : ℝ) ≤ ((R : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  refine ⟨R, ?_, ((le_max_right _ _).trans hk).trans hkR⟩
  intro n
  calc
    ‖f n‖ = ‖(f n - f 0) + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f n - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ = dist (f n) (f 0) + ‖f 0‖ := by rw [dist_eq_norm]
    _ ≤ C + ‖f 0‖ := add_le_add (hC n 0).le le_rfl
    _ ≤ max (C + ‖f 0‖) ‖z‖ := le_max_left _ _
    _ ≤ (k : ℝ) := hk
    _ ≤ ((R : ℕ) : ℝ) := hkR

end ConditionalKernelsNondividing
