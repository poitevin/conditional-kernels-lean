import ConditionalKernelsNondividing.AtomicExponentApproximation
import ConditionalKernelsNondividing.FinitePowerProfiles

/-! Positive fresh approximants preserve the source modular mass and
unit-ball bound while converging on every positive scalar modular test. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped Topology

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{u}}

/-- Atomic approximation followed by exact finite profile realization
gives one sequence for all positive real scales. No target Cauchy
property or source atomlessness is assumed. -/
theorem exists_positive_fresh_modular_sequence_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hK : K.Nonempty)
    (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) (z : q.Space ν)
    (hsupport : ∀ᵐ y ∂(q.modularMeasure ν z : Measure Y), q y ∈ closure K) :
    ∃ v : ℕ → p.Space μ,
      (∀ n, 0 ≤ v n) ∧
      (∀ n, p.realModular μ (v n) = q.realModular ν z) ∧
      (∀ n, ‖v n‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ n j, |f j| ⊓ |v n| = 0) ∧
      (∀ c : ℝ, 0 < c → Tendsto (fun n => p.realModular μ (c • v n)) atTop
        (𝓝 (q.realModular ν (c • z)))) ∧
      Tendsto (fun n => ‖v n‖) atTop (𝓝 ‖z‖) := by
  have hbounded : K ⊆ Icc p.lower p.upper :=
    fun _ ht => essentialRange_mem_Icc hessential ht
  obtain ⟨m, t, α, ht, hα, hmass, hlim⟩ :=
    exists_finite_atomic_power_test_sequence z hK hbounded hsupport
  have hexists (n : ℕ) := exists_positive_atomic_powerProfile_disjoint_of_isSaturated
    hp D hμ hessential hsat hκ f (t n) (α n) (ht n) (hα n)
  choose v hv hprofile hdisj hmod hbound using hexists
  have htests (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n => p.realModular μ (c • v n)) atTop
        (𝓝 (q.realModular ν (c • z))) := by
    simpa only [hprofile, abs_of_pos hc] using hlim c hc
  refine ⟨v, hv, (fun n => (hmod n).trans (hmass n)), ?_, hdisj, htests, ?_⟩
  · intro n
    rw [hbound n, hmass n, ← q.norm_le_one_iff_realModular_le_one]
  · exact tendsto_norm_of_rat_scaled_modulars_tendsto
      (fun r hr => htests (r : ℝ) (by exact_mod_cast hr))

end ConditionalKernelsNondividing
