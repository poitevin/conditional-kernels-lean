import Axioms2.ModularDerivative
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! The derivative measure of the exponential indicator profiles, and its
Radon–Nikodym exponent. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice
open scoped Topology ENNReal Function BigOperators

noncomputable section

section DominatedSetFunction

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
  (d : ∀ a : Set Ω, MeasurableSet a → ℝ) (c : ℝ)
  (hadd : ∀ ⦃a b : Set Ω⦄ (ha : MeasurableSet a) (hb : MeasurableSet b),
    Disjoint a b → d (a ∪ b) (ha.union hb) = d a ha + d b hb)
  (hnonneg : ∀ a ha, 0 ≤ d a ha)
  (hbound : ∀ a ha, d a ha ≤ c * ν.real a)

include hadd hnonneg hbound in
private theorem tendsto_sums_of_domination {f : ℕ → Set Ω}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, d (f i) (hf i)) atTop
      (𝓝 (d (⋃ i, f i) (MeasurableSet.iUnion hf))) := by
  let T := ⋃ i, f i
  let hT : MeasurableSet T := MeasurableSet.iUnion hf
  let A n := accumulate f n
  let hA (n : ℕ) : MeasurableSet (A n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k ≤ n) => hf k
  have dcongr {a b : Set Ω} (ha : MeasurableSet a) (hb : MeasurableSet b) (h : a = b) :
      d a ha = d b hb := by subst b; rfl
  have hsum (n : ℕ) : d (A n) (hA n) = ∑ i ∈ Finset.range (n + 1), d (f i) (hf i) := by
    induction n with
    | zero => rw [dcongr (hA 0) (hf 0) (accumulate_zero_nat f), Finset.sum_range_one]
    | succ n ih =>
      rw [dcongr (hA (n + 1)) ((hA n).union (hf (n + 1))) (accumulate_succ f n),
        hadd (hA n) (hf (n + 1)) (disjoint_accumulate hd (Nat.lt_succ_self n)),
        ih, Finset.sum_range_succ (n := n + 1)]
  let B n := T \ A n
  let hB (n : ℕ) : MeasurableSet (B n) := hT.diff (hA n)
  have hsub (n : ℕ) : A n ⊆ T := accumulate_subset_iUnion _
  have hdec (n : ℕ) : d T hT = d (A n) (hA n) + d (B n) (hB n) := by
    have he : A n ∪ B n = T := union_diff_cancel (hsub n)
    rw [← dcongr ((hA n).union (hB n)) hT he]
    exact hadd (hA n) (hB n) disjoint_sdiff_right
  have hlim : Tendsto (fun n => ν.real (A n)) atTop (𝓝 (ν.real T)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν T)).comp tendsto_measure_iUnion_accumulate
  have htail : Tendsto (fun n => ν.real (B n)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ν.real T)).sub hlim
    rw [sub_self] at h
    exact h.congr fun n => (measureReal_diff (hsub n) (hA n)).symm
  have htail' : Tendsto (fun n => d (B n) (hB n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => hnonneg _ _) (fun n => hbound _ _) (by simpa using htail.const_mul c)
  have hacc := (tendsto_const_nhds (x := d T hT)).sub htail'
  rw [sub_zero] at hacc
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hacc.congr fun n => ?_
  rw [← hsum, hdec n, add_sub_cancel_right]

end DominatedSetFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)
  {r s : ℝ} (Θ : ScalingModular E r s) (hE : DisjointSequencesAreNormNull E)
  (hr : 0 ≤ r) (hrs : r ≤ s)

local instance : MeasurableSpace R.carrier := R.measurable

local notation "ν" => indicatorMeasure R Θ.toIndicatorModular hE

/-- The right derivative attached to a measurable indicator. -/
def indicatorDerivative (a : Set R.carrier) (ha : MeasurableSet a) : ℝ :=
  exponentialProfileRightDeriv Θ (R.indicator ha)

omit [RealBanachLattice E] in
private theorem indicatorDerivative_zero : indicatorDerivative R Θ ∅ MeasurableSet.empty = 0 := by
  change exponentialProfileRightDeriv Θ (R.indicator _) = 0
  rw [show R.indicator (s := ∅) MeasurableSet.empty = 0 from
    (R.indicator_eq_zero_iff _).mpr (by simp), exponentialProfileRightDeriv_zero]

private theorem indicatorDerivative_add {a b : Set R.carrier} (ha : MeasurableSet a)
    (hb : MeasurableSet b) (hab : Disjoint a b) :
    indicatorDerivative R Θ (a ∪ b) (ha.union hb) =
      indicatorDerivative R Θ a ha + indicatorDerivative R Θ b hb := by
  have hx := R.indicator_nonneg ha
  have hy := R.indicator_nonneg hb
  have hd : |R.indicator ha| ⊓ |R.indicator hb| = 0 := by
    simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using R.indicator_inf_eq_zero ha hb hab
  simp only [indicatorDerivative, R.indicator_union ha hb hab,
    exponentialProfileRightDeriv_add Θ hx hy hd]

include hrs in
theorem indicatorDerivative_bounds {a : Set R.carrier} (ha : MeasurableSet a) :
    r * (ν).real a ≤ indicatorDerivative R Θ a ha ∧
      indicatorDerivative R Θ a ha ≤ s * (ν).real a := by
  rw [indicatorMeasure_real R Θ.toIndicatorModular hE ha]
  exact exponentialProfileRightDeriv_bounds Θ hrs (R.indicator_nonneg ha)

include hr hrs in
private theorem indicatorDerivative_nonneg (a : Set R.carrier) (ha : MeasurableSet a) :
    0 ≤ indicatorDerivative R Θ a ha := by
  exact (mul_nonneg hr (Θ.nonneg (R.indicator ha))).trans
    (exponentialProfileRightDeriv_bounds Θ hrs (R.indicator_nonneg ha)).1

/-- The finite derivative measure of the indicator profiles. -/
def indicatorDerivativeMeasure : Measure R.carrier :=
  measureOfRealSetFunction (indicatorDerivative R Θ) (indicatorDerivative_nonneg R Θ hr hrs)
    (indicatorDerivative_zero R Θ)
    (fun {f} hf hd => tendsto_sums_of_domination ν (indicatorDerivative R Θ) s
      (fun {a b} ha hb hab => indicatorDerivative_add R Θ (a := a) (b := b) ha hb hab)
      (indicatorDerivative_nonneg R Θ hr hrs)
      (fun _ ha => (indicatorDerivative_bounds R Θ hE hrs ha).2) (f := f) hf hd)

local notation "D" => indicatorDerivativeMeasure R Θ hE hr hrs

instance : IsFiniteMeasure D := by
  unfold indicatorDerivativeMeasure
  infer_instance

theorem indicatorDerivativeMeasure_apply {a : Set R.carrier} (ha : MeasurableSet a) :
    D a = ENNReal.ofReal (indicatorDerivative R Θ a ha) :=
  measureOfRealSetFunction_apply _ _ _ _ ha

theorem indicatorDerivativeMeasure_real {a : Set R.carrier} (ha : MeasurableSet a) :
    (D).real a = indicatorDerivative R Θ a ha := by
  rw [measureReal_def, indicatorDerivativeMeasure_apply R Θ hE hr hrs ha,
    ENNReal.toReal_ofReal (indicatorDerivative_nonneg R Θ hr hrs a ha)]

theorem indicatorDerivativeMeasure_bounds :
    ENNReal.ofReal r • ν ≤ D ∧ D ≤ ENNReal.ofReal s • ν := by
  constructor
  · apply Measure.le_iff.mpr
    intro a ha
    rw [Measure.smul_apply, smul_eq_mul, indicatorDerivativeMeasure_apply R Θ hE hr hrs ha,
      ← ENNReal.ofReal_toReal (measure_ne_top ν a), ← ENNReal.ofReal_mul hr]
    exact ENNReal.ofReal_le_ofReal (indicatorDerivative_bounds R Θ hE hrs ha).1
  · apply Measure.le_iff.mpr
    intro a ha
    rw [Measure.smul_apply, smul_eq_mul, indicatorDerivativeMeasure_apply R Θ hE hr hrs ha,
      ← ENNReal.ofReal_toReal (measure_ne_top ν a), ← ENNReal.ofReal_mul (hr.trans hrs)]
    exact ENNReal.ofReal_le_ofReal (indicatorDerivative_bounds R Θ hE hrs ha).2

theorem indicatorDerivativeMeasure_absolutelyContinuous : D ≪ ν :=
  Measure.absolutelyContinuous_of_le_smul (indicatorDerivativeMeasure_bounds R Θ hE hr hrs).2

/-- An everywhere interval-valued representative of the Radon–Nikodym exponent. -/
def indicatorExponent (ω : R.carrier) : ℝ :=
  max r (min s (((D).rnDeriv ν ω).toReal))

theorem measurable_indicatorExponent : Measurable (indicatorExponent R Θ hE hr hrs) :=
  measurable_const.max (measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal)

theorem indicatorExponent_mem (ω : R.carrier) :
    indicatorExponent R Θ hE hr hrs ω ∈ Icc r s :=
  ⟨le_max_left _ _, max_le hrs (min_le_left _ _)⟩

theorem indicatorExponent_ae_eq_rnDeriv :
    indicatorExponent R Θ hE hr hrs =ᵐ[ν] fun ω => ((D).rnDeriv ν ω).toReal := by
  have hInt : Integrable (fun ω => ((D).rnDeriv ν ω).toReal) ν := Measure.integrable_toReal_rnDeriv
  have heq (a : Set R.carrier) :
      ∫ ω in a, ((D).rnDeriv ν ω).toReal ∂ ν = (D).real a :=
    Measure.setIntegral_toReal_rnDeriv (indicatorDerivativeMeasure_absolutelyContinuous R Θ hE hr hrs) a
  have hl : ∀ᵐ ω ∂ ν, r ≤ ((D).rnDeriv ν ω).toReal := by
    apply ae_le_of_forall_setIntegral_le (integrable_const r) hInt
    intro a ha _
    rw [setIntegral_const, smul_eq_mul, mul_comm, heq, indicatorDerivativeMeasure_real R Θ hE hr hrs ha]
    exact (indicatorDerivative_bounds R Θ hE hrs ha).1
  have hu' : ∀ᵐ ω ∂ ν, ((D).rnDeriv ν ω).toReal ≤ s := by
    apply ae_le_of_forall_setIntegral_le hInt (integrable_const s)
    intro a ha _
    rw [setIntegral_const, smul_eq_mul, mul_comm, heq, indicatorDerivativeMeasure_real R Θ hE hr hrs ha]
    exact (indicatorDerivative_bounds R Θ hE hrs ha).2
  filter_upwards [hl, hu'] with ω hlo hhi
  simp [indicatorExponent, min_eq_right hhi, max_eq_right hlo]

theorem integral_indicatorExponent (a : Set R.carrier) :
    ∫ ω in a, indicatorExponent R Θ hE hr hrs ω ∂ ν = (D).real a := by
  rw [integral_congr_ae (ae_restrict_of_ae (indicatorExponent_ae_eq_rnDeriv R Θ hE hr hrs))]
  exact Measure.setIntegral_toReal_rnDeriv
    (indicatorDerivativeMeasure_absolutelyContinuous R Θ hE hr hrs) a

/-- For a nonnull set, the right derivative of the normalized logarithmic
profile is the average of the recovered exponent. -/
theorem indicator_logProfile_hasRightDeriv {a : Set R.carrier} (ha : MeasurableSet a)
    (hm : ν a ≠ 0) :
    HasDerivWithinAt
      (fun t => Real.log (exponentialProfile Θ (R.indicator ha) t) - Real.log ((ν).real a))
      ((∫ ω in a, indicatorExponent R Θ hE hr hrs ω ∂ ν) / (ν).real a) (Ioi 0) 0 := by
  have hval := indicatorMeasure_real R Θ.toIndicatorModular hE ha
  have hpos : 0 < (ν).real a := ENNReal.toReal_pos hm (measure_ne_top ν a)
  rw [integral_indicatorExponent R Θ hE hr hrs a, indicatorDerivativeMeasure_real R Θ hE hr hrs ha, hval]
  exact normalizedLogProfile_hasRightDeriv Θ (R.indicator_nonneg ha)
    (hval ▸ hpos.ne')

end
end Axioms2
