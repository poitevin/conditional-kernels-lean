import ConditionalKernelsNondividing.FairBitJointKernels
import NakanoLattices.MeasureAlgebras.BooleanNakanoData
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Prod

/-! Proposition 11.9. The atomic probability on the prescribed compact
set, two independent fair bits and a uniform coordinate. -/

namespace NakanoLattices.MetricImaginaries.BinaryProduct

open ConditionalKernelsNondividing MeasureTheory Set
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable (K : CompactNakanoRange)

local instance : Nonempty K.values := K.nonempty.to_subtype

/-- Index zero carries the first term of the series in the manuscript. -/
def q : ℕ → K.values := TopologicalSpace.denseSeq K.values

theorem dense_q : DenseRange (q K) := TopologicalSpace.denseRange_denseSeq _

def ρ : Measure K.values :=
  Measure.sum fun n : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (q K n)

theorem law_apply (U : Set K.values) (hU : MeasurableSet U) :
    ρ K U = ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * U.indicator (fun _ => 1) (q K n) := by
  rw [ρ, Measure.sum_apply _ hU]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU]
  rfl

instance law_probability : IsProbabilityMeasure (ρ K) where
  measure_univ := by
    rw [law_apply K univ MeasurableSet.univ]
    simp only [indicator_univ, mul_one, pow_succ, ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top

theorem positive_open {U : Set K.values} (ho : IsOpen U) (hne : U.Nonempty) : 0 < ρ K U := by
  obtain ⟨n, hn⟩ := (dense_q K).exists_mem_open ho hne
  rw [law_apply K U ho.measurableSet]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
  rw [indicator_of_mem hn, mul_one]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))

abbrev bit := fairBitMeasure

theorem bit_mass (i : Bool) : bit {i} = (2 : ℝ≥0∞)⁻¹ := by
  cases i <;> simp [bit, fairBitMeasure, div_eq_mul_inv]

/-- Grouping the first two coordinates makes the marginal on (q,i)
available directly for the ratio criterion. -/
abbrev Sample := (K.values × Bool) × (Bool × unitInterval)

def μ : Measure (Sample K) :=
  ((ρ K).prod bit).prod (bit.prod (volume : Measure unitInterval))

instance probability : IsProbabilityMeasure (μ K) := by unfold μ; infer_instance

def exponentCoord (x : Sample K) : K.values := x.1.1
def uniformCoord (x : Sample K) : unitInterval := x.2.2

theorem exponent_preserving : MeasurePreserving (exponentCoord K) (μ K) (ρ K) :=
  (measurePreserving_fst (μ := ρ K) (ν := bit)).comp measurePreserving_fst

theorem uniform_preserving :
    MeasurePreserving (uniformCoord K) (μ K) (volume : Measure unitInterval) :=
  (measurePreserving_snd (μ := bit) (ν := volume)).comp measurePreserving_snd

end
end NakanoLattices.MetricImaginaries.BinaryProduct
