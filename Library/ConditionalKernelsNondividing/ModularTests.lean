import Nakano.Analysis.LuxemburgNorm

/-! Modular tests of homogeneous real functions and recovery of the norm. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis
open scoped ENNReal

noncomputable section

variable {n k : ℕ}

/-- The modular test associated to a real function of the tuple and the
parameters. The value is extended by zero below the Nakano exponent range. -/
def realizerModularTest (T : (Fin n → ℝ) × (Fin k → ℝ) → ℝ)
    (x : (Fin n → ℝ) × ℝ × (Fin k → ℝ)) : ℝ≥0∞ :=
  if 1 ≤ x.2.1 then ENNReal.ofReal |T (x.1, x.2.2)| ^ max 1 x.2.1 else 0

theorem realizerModularTest_apply (T : (Fin n → ℝ) × (Fin k → ℝ) → ℝ)
    (z : Fin n → ℝ) {q : ℝ} (hq : 1 ≤ q) (y : Fin k → ℝ) :
    realizerModularTest T (z, q, y) = ENNReal.ofReal |T (z, y)| ^ q := by
  simp [realizerModularTest, hq]

theorem measurable_realizerModularTest {T : (Fin n → ℝ) × (Fin k → ℝ) → ℝ}
    (hT : Measurable T) : Measurable (realizerModularTest T) := by
  have hq : Measurable (fun x : (Fin n → ℝ) × ℝ × (Fin k → ℝ) => x.2.1) :=
    measurable_fst.comp measurable_snd
  have hvalues : Measurable (fun x : (Fin n → ℝ) × ℝ × (Fin k → ℝ) => T (x.1, x.2.2)) :=
    hT.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact (variablePower_measurable (measurable_const.max hq) hvalues
    (fun _ => le_max_left _ _)).ite (measurableSet_le measurable_const hq) measurable_const

/-- Positive degree-one homogeneity of the realizer gives degree-`q`
homogeneity of its modular test. -/
theorem realizerModularTest_smul {T : (Fin n → ℝ) × (Fin k → ℝ) → ℝ}
    (hT : ∀ (z : Fin n → ℝ) (y : Fin k → ℝ) {t : ℝ},
      0 < t → T (t • z, t • y) = t * T (z, y))
    (z : Fin n → ℝ) (q : ℝ) (y : Fin k → ℝ) {t : ℝ} (ht : 0 < t) :
    realizerModularTest T (t • z, q, t • y) =
      ENNReal.ofReal t ^ q * realizerModularTest T (z, q, y) := by
  by_cases hq : 1 ≤ q
  · rw [realizerModularTest_apply _ _ hq, realizerModularTest_apply _ _ hq,
      hT _ _ ht, abs_mul, abs_of_pos ht, ENNReal.ofReal_mul ht.le,
      ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hq)]
  · simp [realizerModularTest, hq]

/-- Agreement of the modular at all positive scales determines the
Luxemburg norm. -/
theorem norm_eq_of_pos_smul_modular_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {f : p.Space μ} {g : q.Space ν}
    (h : ∀ (c : ℝ), 0 < c →
      p.modular μ (c • f : p.Space μ).1 = q.modular ν (c • g : q.Space ν).1) :
    ‖f‖ = ‖g‖ := by
  rw [Exponent.Space.norm_eq_luxemburgGauge, Exponent.Space.norm_eq_luxemburgGauge]
  apply congrArg sInf
  ext c
  change (0 < c ∧ p.modular μ (c⁻¹ • f.1) ≤ 1) ↔
    (0 < c ∧ q.modular ν (c⁻¹ • g.1) ≤ 1)
  by_cases hc : 0 < c
  · have heq : p.modular μ (c⁻¹ • f.1) = q.modular ν (c⁻¹ • g.1) :=
      h _ (inv_pos.mpr hc)
    rw [heq]
  · simp [hc]

end
end ConditionalKernelsNondividing
