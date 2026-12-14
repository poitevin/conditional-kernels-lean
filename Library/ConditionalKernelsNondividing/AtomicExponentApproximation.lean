import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Nakano.Analysis.ModularLaplace
import Nakano.Analysis.FiniteDisjointSpan

/-! Finite atomic exponent laws approximate every bounded supported
observable law. The atoms stay in the allowed set, all masses are
nonnegative, and the total mass is exact at every stage. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrating a function of a simple observable amounts to summing
over its actual fibers. No regularity of the outer function is needed. -/
theorem integral_comp_simple_eq_fiber_sum (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (s : SimpleFunc Ω ℝ) (g : ℝ → ℝ) :
    (∫ ω, g (s ω) ∂ρ) =
      ∑ i : ↥s.range, ρ.real (s ⁻¹' {i.1}) * g i.1 := by
  classical
  let F (i : ↥s.range) : Ω → ℝ := (s ⁻¹' {i.1}).indicator (fun _ => g i.1)
  have hpoint (ω : Ω) : g (s ω) = ∑ i, F i ω := by
    let i₀ : ↥s.range := ⟨s ω, s.mem_range_self ω⟩
    rw [Finset.sum_eq_single i₀]
    · simp [F, i₀]
    · intro i _ hi
      apply Set.indicator_of_notMem
      intro h
      exact hi (Subtype.ext (show i.1 = s ω from h.symm))
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  simp_rw [hpoint]
  rw [integral_finset_sum _ (fun i _ =>
    (integrable_const (g i.1)).indicator (s.measurableSet_fiber i.1))]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [F, smul_eq_mul] using
    integral_indicator_const (μ := ρ) (g i.1) (s.measurableSet_fiber i.1)

/-- Every bounded observable supported in the closure of an allowed
nonempty set has finite atomic approximations to all exponential tests.
The allowed set need not be closed. -/
theorem exists_finite_atomic_exponential_test_sequence
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (X : Ω → ℝ) (hX : Measurable X)
    {K : Set ℝ} (hK : K.Nonempty) {a b : ℝ} (hbounded : K ⊆ Icc a b)
    (hsupport : ∀ᵐ ω ∂ρ, X ω ∈ closure K) :
    ∃ (m : ℕ → ℕ) (t α : ∀ n, Fin (m n) → ℝ),
      (∀ n i, t n i ∈ K) ∧ (∀ n i, 0 ≤ α n i) ∧
      (∀ n, ∑ i, α n i = ρ.real univ) ∧
      ∀ r : ℝ, Tendsto (fun n => ∑ i, α n i * Real.exp (r * t n i))
        atTop (𝓝 (∫ ω, Real.exp (r * X ω) ∂ρ)) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hK
  let s (n : ℕ) : SimpleFunc Ω ℝ := SimpleFunc.approxOn X hX K t₀ ht₀ n
  have hs (n : ℕ) (ω : Ω) : s n ω ∈ K := SimpleFunc.approxOn_mem hX ht₀ n ω
  let m (n : ℕ) : ℕ := Fintype.card ↥(s n).range
  let e (n : ℕ) : ↥(s n).range ≃ Fin (m n) := Fintype.equivFin _
  let t (n : ℕ) (i : Fin (m n)) : ℝ := ((e n).symm i).1
  let α (n : ℕ) (i : Fin (m n)) : ℝ := ρ.real (s n ⁻¹' {t n i})
  have hsum (n : ℕ) (g : ℝ → ℝ) :
      (∑ i, α n i * g (t n i)) = ∫ ω, g (s n ω) ∂ρ := by
    calc
      _ = ∑ i : ↥(s n).range, ρ.real (s n ⁻¹' {i.1}) * g i.1 :=
        (e n).symm.sum_comp (fun i => ρ.real (s n ⁻¹' {i.1}) * g i.1)
      _ = _ := (integral_comp_simple_eq_fiber_sum ρ (s n) g).symm
  refine ⟨m, t, α, ?_, ?_, ?_, ?_⟩
  · intro n i
    obtain ⟨ω, hω⟩ := SimpleFunc.mem_range.mp ((e n).symm i).2
    change ((e n).symm i).1 ∈ K
    rw [← hω]
    exact hs n ω
  · intro n i
    exact measureReal_nonneg
  · intro n
    simpa only [mul_one, integral_const, smul_eq_mul] using hsum n (fun _ => 1)
  · intro r
    let B : ℝ := max |a| |b|
    have hnorm (x : ℝ) (hx : x ∈ K) : |x| ≤ B := by
      have hx' := hbounded hx
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hx'.1)
      · exact hx'.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    have hbound (n : ℕ) : ∀ᵐ ω ∂ρ,
        ‖Real.exp (r * s n ω)‖ ≤ Real.exp (|r| * B) := by
      apply Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc
        r * s n ω ≤ |r * s n ω| := le_abs_self _
        _ = |r| * |s n ω| := abs_mul _ _
        _ ≤ |r| * B := mul_le_mul_of_nonneg_left (hnorm _ (hs n ω)) (abs_nonneg r)
    have hlim : ∀ᵐ ω ∂ρ, Tendsto (fun n => Real.exp (r * s n ω)) atTop
        (𝓝 (Real.exp (r * X ω))) := by
      filter_upwards [hsupport] with ω hω
      exact Real.continuous_exp.tendsto _ |>.comp
        ((SimpleFunc.tendsto_approxOn hX ht₀ hω).const_mul r)
    have heq (n : ℕ) : (∑ i, α n i * Real.exp (r * t n i)) =
        ∫ ω, Real.exp (r * s n ω) ∂ρ := hsum n (fun x => Real.exp (r * x))
    simpa only [heq] using tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (|r| * B))
      (fun n => ((s n).measurable.const_mul r).exp.aestronglyMeasurable)
      (integrable_const _) hbound hlim

/-- The finite atomic tests for a vector have its exact modular mass and
converge at every positive real scalar, on arbitrary ambient measures. -/
theorem exists_finite_atomic_power_test_sequence
    {p : Exponent Ω} {μ : Measure Ω} (z : p.Space μ)
    {K : Set ℝ} (hK : K.Nonempty) {a b : ℝ} (hbounded : K ⊆ Icc a b)
    (hsupport : ∀ᵐ ω ∂(p.modularMeasure μ z : Measure Ω), p ω ∈ closure K) :
    ∃ (m : ℕ → ℕ) (t α : ∀ n, Fin (m n) → ℝ),
      (∀ n i, t n i ∈ K) ∧ (∀ n i, 0 ≤ α n i) ∧
      (∀ n, ∑ i, α n i = p.realModular μ z) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun n => ∑ i, α n i * c ^ t n i)
        atTop (𝓝 (p.realModular μ (c • z))) := by
  obtain ⟨m, t, α, ht, hα, hmass, hlim⟩ :=
    exists_finite_atomic_exponential_test_sequence
      (p.modularMeasure μ z : Measure Ω) p p.measurable_toFun hK hbounded hsupport
  refine ⟨m, t, α, ht, hα, ?_, ?_⟩
  · intro n
    exact (hmass n).trans (p.modularMeasure_real_univ μ z)
  · intro c hc
    simpa only [Real.rpow_def_of_pos hc, p.integral_exp_mul_modularMeasure,
      Real.exp_log hc, Exponent.realModular] using hlim (Real.log c)

end ConditionalKernelsNondividing
