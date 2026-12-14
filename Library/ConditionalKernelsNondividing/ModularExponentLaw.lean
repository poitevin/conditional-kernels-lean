import ConditionalKernelsNondividing.ModularTests
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic
import Nakano.Analysis.ModularLaplace
import Nakano.Analysis.FiniteDisjointSpan

/-!
Modular curves determine the exponent law of individual vectors, without
an embedding between their Nakano spaces. Countably many positive rational
scales suffice. These results use neither QE nor stability.
-/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis ProbabilityTheory Set
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

private theorem integrableExpSet_exponent_eq_univ (p : Exponent Ω) (ρ : Measure Ω)
    [IsFiniteMeasure ρ] : integrableExpSet (p : Ω → ℝ) ρ = univ := by
  apply eq_univ_of_forall
  intro t
  change Integrable (fun ω => Real.exp (t * p ω)) ρ
  refine (integrable_const (Real.exp (|t| * p.upper))).mono'
    (p.measurable_toFun.const_mul t).exp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t * p ω ≤ |t * p ω| := le_abs_self _
    _ = |t| * p ω := by rw [abs_mul, abs_of_nonneg (p.nonneg ω)]
    _ ≤ |t| * p.upper := mul_le_mul_of_nonneg_left (p.le_upper ω) (abs_nonneg t)

/-- The scalar modular curve is continuous on the positive real scales.
The ambient measure need not be finite: the vector's modular measure is. -/
theorem continuousOn_realModular_smul_pos (f : p.Space μ) :
    ContinuousOn (fun c : ℝ => p.realModular μ (c • f)) (Ioi 0) := by
  have hmgf : Continuous (mgf (p : Ω → ℝ) (p.modularMeasure μ f : Measure Ω)) :=
    continuous_mgf fun t => by
      change t ∈ integrableExpSet (p : Ω → ℝ) (p.modularMeasure μ f : Measure Ω)
      rw [integrableExpSet_exponent_eq_univ]
      trivial
  have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
    fun c hc => (Real.continuousAt_log (ne_of_gt hc)).continuousWithinAt
  apply (hmgf.comp_continuousOn hlog).congr
  intro c hc
  symm
  change (∫ ω, Real.exp (Real.log c * p ω) ∂(p.modularMeasure μ f : Measure Ω)) = _
  rw [p.integral_exp_mul_modularMeasure, Real.exp_log hc]
  rfl

/-- Equality of positive scaled modulars determines the full exponent law
under the two finite modular measures, including zero mass. -/
theorem map_modularMeasure_exponent_eq_of_pos_smul_modular_eq
    {f : p.Space μ} {g : q.Space ν}
    (h : ∀ (c : ℝ), 0 < c →
      p.modular μ (c • f : p.Space μ).1 = q.modular ν (c • g : q.Space ν).1) :
    (p.modularMeasure μ f : Measure Ω).map p =
      (q.modularMeasure ν g : Measure Y).map q := by
  let ρ : Measure Ω := p.modularMeasure μ f
  let σ : Measure Y := q.modularMeasure ν g
  letI : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (p.modularMeasure μ f : Measure Ω))
  letI : IsFiniteMeasure σ := inferInstanceAs (IsFiniteMeasure (q.modularMeasure ν g : Measure Y))
  have hmod : p.modular μ f.1 = q.modular ν g.1 := by
    simpa only [one_smul] using h 1 zero_lt_one
  have hmass : ρ univ = σ univ :=
    (p.modularMeasure_univ μ f).trans (hmod.trans (q.modularMeasure_univ ν g).symm)
  have hzero : ρ = 0 ↔ σ = 0 :=
    ⟨fun h => Measure.measure_univ_eq_zero.mp (hmass.symm.trans (Measure.measure_univ_eq_zero.mpr h)),
      fun h => Measure.measure_univ_eq_zero.mp (hmass.trans (Measure.measure_univ_eq_zero.mpr h))⟩
  have hmgf : mgf (p : Ω → ℝ) ρ = mgf (q : Y → ℝ) σ := by
    funext t
    change (∫ ω, Real.exp (t * p ω) ∂(p.modularMeasure μ f : Measure Ω)) =
      ∫ y, Real.exp (t * q y) ∂(q.modularMeasure ν g : Measure Y)
    rw [p.integral_exp_mul_modularMeasure, q.integral_exp_mul_modularMeasure]
    exact congrArg ENNReal.toReal (h _ (Real.exp_pos t))
  have hcomplex : complexMGF (p : Ω → ℝ) ρ = complexMGF (q : Y → ℝ) σ := by
    funext z
    apply eqOn_complexMGF_of_mgf' hmgf hzero
    simp [integrableExpSet_exponent_eq_univ p ρ]
  exact Measure.ext_of_complexMGF_eq
    p.measurable_toFun.aemeasurable q.measurable_toFun.aemeasurable hcomplex

/-- The exponent law also recovers every positive scaled modular. -/
theorem pos_smul_modular_eq_of_map_modularMeasure_exponent_eq
    {f : p.Space μ} {g : q.Space ν}
    (h : (p.modularMeasure μ f : Measure Ω).map p =
      (q.modularMeasure ν g : Measure Y).map q) (c : ℝ) (hc : 0 < c) :
    p.modular μ (c • f : p.Space μ).1 = q.modular ν (c • g : q.Space ν).1 := by
  have htest := congrArg
    (fun ρ : Measure ℝ => ∫⁻ r, ENNReal.ofReal (Real.exp (Real.log c * r)) ∂ρ) h
  dsimp only at htest
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (Real.log c * r))) :=
    (measurable_id.const_mul _).exp.ennreal_ofReal
  rw [lintegral_map hm p.measurable_toFun, lintegral_map hm q.measurable_toFun,
    p.lintegral_exp_mul_modularMeasure, q.lintegral_exp_mul_modularMeasure,
    Real.exp_log hc] at htest
  exact htest

/-- The finite weighted exponent law is exactly the modular curve of a
vector; the base spaces and their exponent bounds may differ. -/
theorem map_modularMeasure_exponent_eq_iff_pos_smul_modular_eq
    {f : p.Space μ} {g : q.Space ν} :
    (p.modularMeasure μ f : Measure Ω).map p =
        (q.modularMeasure ν g : Measure Y).map q ↔
      ∀ (c : ℝ), 0 < c →
        p.modular μ (c • f : p.Space μ).1 = q.modular ν (c • g : q.Space ν).1 :=
  ⟨pos_smul_modular_eq_of_map_modularMeasure_exponent_eq,
    map_modularMeasure_exponent_eq_of_pos_smul_modular_eq⟩

/-- Positive rational scales suffice: continuity of the bounded-exponent
MGFs in the logarithmic scale extends these countably many modular tests
to every positive real scale. -/
theorem map_modularMeasure_exponent_eq_of_rat_smul_modular_eq
    {f : p.Space μ} {g : q.Space ν}
    (h : ∀ r : ℚ, 0 < r →
      p.modular μ ((r : ℝ) • f : p.Space μ).1 =
        q.modular ν ((r : ℝ) • g : q.Space ν).1) :
    (p.modularMeasure μ f : Measure Ω).map p =
      (q.modularMeasure ν g : Measure Y).map q := by
  have hp : Continuous (mgf (p : Ω → ℝ) (p.modularMeasure μ f : Measure Ω)) :=
    continuous_mgf fun t => by
      change t ∈ integrableExpSet (p : Ω → ℝ) (p.modularMeasure μ f : Measure Ω)
      rw [integrableExpSet_exponent_eq_univ]
      trivial
  have hq : Continuous (mgf (q : Y → ℝ) (q.modularMeasure ν g : Measure Y)) :=
    continuous_mgf fun t => by
      change t ∈ integrableExpSet (q : Y → ℝ) (q.modularMeasure ν g : Measure Y)
      rw [integrableExpSet_exponent_eq_univ]
      trivial
  have hlog : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
    fun c hc => (Real.continuousAt_log (ne_of_gt hc)).continuousWithinAt
  have hdense : Ioi (0 : ℝ) ⊆ closure (Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ)) := by
    intro c hc
    exact isOpen_Ioi.inter_closure ⟨hc, Rat.denseRange_cast c⟩
  have heq : EqOn
      (fun c => mgf (p : Ω → ℝ) (p.modularMeasure μ f : Measure Ω) (Real.log c))
      (fun c => mgf (q : Y → ℝ) (q.modularMeasure ν g : Measure Y) (Real.log c))
      (Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ)) := by
    rintro c ⟨hc, r, rfl⟩
    have hr : 0 < r := by exact_mod_cast (show (0 : ℝ) < (r : ℝ) from hc)
    change (∫ ω, Real.exp (Real.log (r : ℝ) * p ω) ∂(p.modularMeasure μ f : Measure Ω)) =
      ∫ y, Real.exp (Real.log (r : ℝ) * q y) ∂(q.modularMeasure ν g : Measure Y)
    rw [p.integral_exp_mul_modularMeasure, q.integral_exp_mul_modularMeasure,
      Real.exp_log hc]
    exact congrArg ENNReal.toReal (h r hr)
  have hall := heq.of_subset_closure (hp.comp_continuousOn hlog)
    (hq.comp_continuousOn hlog) inter_subset_left hdense
  apply map_modularMeasure_exponent_eq_of_pos_smul_modular_eq
  intro c hc
  have ht := hall hc
  change (∫ ω, Real.exp (Real.log c * p ω) ∂(p.modularMeasure μ f : Measure Ω)) =
    ∫ y, Real.exp (Real.log c * q y) ∂(q.modularMeasure ν g : Measure Y) at ht
  rw [p.integral_exp_mul_modularMeasure, q.integral_exp_mul_modularMeasure,
    Real.exp_log hc] at ht
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_of_lt (c • f : p.Space μ).property) (ne_of_lt (c • g : q.Space ν).property)).mp ht

/-- Equal finite weighted exponent laws give equal Luxemburg norms. -/
theorem norm_eq_of_map_modularMeasure_exponent_eq
    {f : p.Space μ} {g : q.Space ν}
    (h : (p.modularMeasure μ f : Measure Ω).map p =
      (q.modularMeasure ν g : Measure Y).map q) : ‖f‖ = ‖g‖ :=
  norm_eq_of_pos_smul_modular_eq (pos_smul_modular_eq_of_map_modularMeasure_exponent_eq h)

end ConditionalKernelsNondividing
