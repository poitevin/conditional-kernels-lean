import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Finite signed simple approximations of measurable real functions,
with pointwise convergence and no increase in absolute value. -/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower simple approximations of the positive part, as real-valued
simple functions. The ENNReal approximation has only finite values. -/
def positiveSimpleApprox (f : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  (SimpleFunc.eapprox (fun ω => ENNReal.ofReal (f ω)) n).map ENNReal.toReal

theorem positiveSimpleApprox_nonneg (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ positiveSimpleApprox f n ω := ENNReal.toReal_nonneg

theorem positiveSimpleApprox_le (f : Ω → ℝ) (hf : Measurable f) (n : ℕ) (ω : Ω) :
    positiveSimpleApprox f n ω ≤ max (f ω) 0 := by
  have h : SimpleFunc.eapprox (fun ω => ENNReal.ofReal (f ω)) n ω ≤ ENNReal.ofReal (f ω) := by
    rw [← SimpleFunc.iSup_eapprox_apply hf.ennreal_ofReal ω]
    exact le_iSup (fun n => SimpleFunc.eapprox (fun ω => ENNReal.ofReal (f ω)) n ω) n
  exact ENNReal.toReal_mono (by simp) h

theorem tendsto_positiveSimpleApprox (f : Ω → ℝ) (hf : Measurable f) (ω : Ω) :
    Tendsto (fun n => positiveSimpleApprox f n ω) atTop (𝓝 (max (f ω) 0)) := by
  exact (ENNReal.tendsto_toReal (by simp : ENNReal.ofReal (f ω) ≠ ∞)).comp
    (SimpleFunc.tendsto_eapprox hf.ennreal_ofReal ω)

/-- Approximate positive and negative parts from below separately. -/
def signedSimpleApprox (f : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  positiveSimpleApprox f n - positiveSimpleApprox (-f) n

/-- The signed simple approximation preserves the exact absolute-value
bound, including at zeros and for negative input values. -/
theorem abs_signedSimpleApprox_le (f : Ω → ℝ) (hf : Measurable f) (n : ℕ) (ω : Ω) :
    |signedSimpleApprox f n ω| ≤ |f ω| := by
  change |positiveSimpleApprox f n ω - positiveSimpleApprox (-f) n ω| ≤ |f ω|
  have hpos := positiveSimpleApprox_le f hf n ω
  have hneg := positiveSimpleApprox_le (-f) hf.neg n ω
  by_cases h : 0 ≤ f ω
  · have hz : positiveSimpleApprox (-f) n ω = 0 := by
      apply le_antisymm _ (positiveSimpleApprox_nonneg _ _ _)
      simpa only [Pi.neg_apply, max_eq_right (neg_nonpos.mpr h)] using hneg
    rw [hz, sub_zero, abs_of_nonneg (positiveSimpleApprox_nonneg _ _ _), abs_of_nonneg h]
    simpa only [max_eq_left h] using hpos
  · have h' : f ω ≤ 0 := le_of_not_ge h
    have hz : positiveSimpleApprox f n ω = 0 := by
      apply le_antisymm _ (positiveSimpleApprox_nonneg _ _ _)
      simpa only [max_eq_right h'] using hpos
    rw [hz, zero_sub, abs_neg, abs_of_nonneg (positiveSimpleApprox_nonneg _ _ _),
      abs_of_nonpos h']
    simpa only [Pi.neg_apply, max_eq_left (neg_nonneg.mpr h')] using hneg

theorem tendsto_signedSimpleApprox (f : Ω → ℝ) (hf : Measurable f) (ω : Ω) :
    Tendsto (fun n => signedSimpleApprox f n ω) atTop (𝓝 (f ω)) := by
  have hid : max (f ω) 0 - max (-(f ω)) 0 = f ω := by
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  simpa only [signedSimpleApprox, SimpleFunc.sub_apply, Pi.neg_apply, hid] using
    (tendsto_positiveSimpleApprox f hf ω).sub (tendsto_positiveSimpleApprox (-f) hf.neg ω)

end
end ConditionalKernelsNondividing
