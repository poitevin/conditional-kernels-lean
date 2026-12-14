import Axioms2.BandRepresentation
import Mathlib.Data.Set.Accumulate
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The indicator measure in the principal-band representation. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice
open scoped Topology ENNReal Function BigOperators

noncomputable section

section RealSetFunction

variable {Ω : Type*} [MeasurableSpace Ω]
  (mass : ∀ s : Set Ω, MeasurableSet s → ℝ)
  (hnonneg : ∀ s hs, 0 ≤ mass s hs)
  (hzero : mass ∅ MeasurableSet.empty = 0)
  (hcountable : ∀ ⦃f : ℕ → Set Ω⦄ (hf : ∀ i, MeasurableSet (f i)),
    Pairwise (Disjoint on f) →
      Tendsto (fun n => ∑ i ∈ Finset.range n, mass (f i) (hf i)) atTop
        (𝓝 (mass (⋃ i, f i) (MeasurableSet.iUnion hf))))

/-- Construct a measure from a nonnegative real set function whose disjoint
partial sums converge to its value on the union. -/
def measureOfRealSetFunction : Measure Ω :=
  Measure.ofMeasurable (fun s hs => ENNReal.ofReal (mass s hs)) (by simp [hzero]) (by
    intro f hf hd
    have h := ENNReal.tendsto_ofReal (hcountable hf hd)
    have h' := ENNReal.tendsto_nat_tsum (fun i => ENNReal.ofReal (mass (f i) (hf i)))
    apply tendsto_nhds_unique _ h'
    refine h.congr fun n => ?_
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg (f i) (hf i)))

@[simp]
theorem measureOfRealSetFunction_apply {s : Set Ω} (hs : MeasurableSet s) :
    measureOfRealSetFunction mass hnonneg hzero hcountable s = ENNReal.ofReal (mass s hs) :=
  Measure.ofMeasurable_apply s hs

instance : IsFiniteMeasure (measureOfRealSetFunction mass hnonneg hzero hcountable) := by
  constructor
  rw [measureOfRealSetFunction_apply _ _ _ _ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

end RealSetFunction

section IndicatorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)
  {s t : Set R.carrier}

theorem BandRepresentation.map_le_iff {x y : E} : R.map x ≤ R.map y ↔ x ≤ y := by
  constructor
  · intro h
    apply sup_eq_right.mp
    apply R.injective
    rw [R.map.map_sup, sup_eq_right.mpr h]
  · intro h
    exact R.map.monotone h

omit [RealBanachLattice E] in
private theorem coeFn_indicatorLp (hs : @MeasurableSet _ R.measurable s) :
    R.indicatorLp hs =ᵐ[R.measure] s.indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

omit [RealBanachLattice E] in
theorem BandRepresentation.ae_map_indicator (hs : @MeasurableSet _ R.measurable s) :
    (R.map (R.indicator hs) : R.carrier → ℝ) =ᵐ[R.measure] s.indicator (fun _ => (1 : ℝ)) := by
  rw [R.map_indicator]
  exact coeFn_indicatorLp R hs

omit [RealBanachLattice E] in
theorem BandRepresentation.ae_map_finset_sum {ι : Type*} (t : Finset ι) (x : ι → E) :
    (R.map (∑ i ∈ t, x i) : R.carrier → ℝ) =ᵐ[R.measure]
      fun ω => ∑ i ∈ t, (R.map (x i) : R.carrier → ℝ) ω := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, R.map.map_zero] using Lp.coeFn_zero ℝ 1 R.measure
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi, R.map.map_add]
    filter_upwards [Lp.coeFn_add (R.map (x i)) (R.map (∑ j ∈ t, x j)), ih] with ω h₁ h₂
    rw [h₁, Pi.add_apply, h₂]

theorem BandRepresentation.indicator_nonneg (hs : @MeasurableSet _ R.measurable s) :
    0 ≤ R.indicator hs := by
  apply R.map_le_iff.mp
  rw [R.map.map_zero, R.map_indicator]
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [coeFn_indicatorLp R hs] with x hx
  change 0 ≤ (R.indicatorLp hs : R.carrier → ℝ) x
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

theorem BandRepresentation.indicator_mono (hs : @MeasurableSet _ R.measurable s)
    (ht : @MeasurableSet _ R.measurable t) (hst : s ⊆ t) :
    R.indicator hs ≤ R.indicator ht := by
  apply R.map_le_iff.mp
  rw [R.map_indicator, R.map_indicator]
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [coeFn_indicatorLp R hs, coeFn_indicatorLp R ht] with x hx hy
  change (R.indicatorLp hs : R.carrier → ℝ) x ≤ (R.indicatorLp ht : R.carrier → ℝ) x
  rw [hx, hy]
  by_cases hxs : x ∈ s
  · simp [hxs, hst hxs]
  · by_cases hxt : x ∈ t <;> simp [hxs, hxt]

omit [RealBanachLattice E] in
theorem BandRepresentation.indicator_union (hs : @MeasurableSet _ R.measurable s)
    (ht : @MeasurableSet _ R.measurable t) (hst : Disjoint s t) :
    R.indicator (hs.union ht) = R.indicator hs + R.indicator ht := by
  letI := R.measurable
  letI := R.finite
  apply R.injective
  rw [R.map.map_add, R.map_indicator, R.map_indicator, R.map_indicator]
  exact indicatorConstLp_disjoint_union hs ht (measure_ne_top R.measure s)
    (measure_ne_top R.measure t) hst 1

omit [RealBanachLattice E] in
theorem BandRepresentation.indicator_congr (hs : @MeasurableSet _ R.measurable s)
    (ht : @MeasurableSet _ R.measurable t) (he : s = t) : R.indicator hs = R.indicator ht := by
  subst t
  rfl

theorem BandRepresentation.indicator_inf_eq_zero (hs : @MeasurableSet _ R.measurable s)
    (ht : @MeasurableSet _ R.measurable t) (hst : Disjoint s t) :
    R.indicator hs ⊓ R.indicator ht = 0 := by
  letI := R.measurable
  apply R.injective
  rw [R.map.map_inf, R.map.map_zero, R.map_indicator, R.map_indicator]
  apply Lp.ext
  filter_upwards [Lp.coeFn_inf (R.indicatorLp hs) (R.indicatorLp ht),
    coeFn_indicatorLp R hs, coeFn_indicatorLp R ht, Lp.coeFn_zero ℝ 1 R.measure]
    with x hxy hx hy hz
  change (R.indicatorLp hs ⊓ R.indicatorLp ht : Lp ℝ 1 R.measure) x =
    (0 : Lp ℝ 1 R.measure) x
  rw [hxy, hz]
  change min ((R.indicatorLp hs : R.carrier → ℝ) x) ((R.indicatorLp ht : R.carrier → ℝ) x) = 0
  rw [hx, hy]
  by_cases hxs : x ∈ s
  · have hxt : x ∉ t := fun h => Set.disjoint_left.mp hst hxs h
    simp [hxs, hxt]
  · by_cases hxt : x ∈ t <;> simp [hxs, hxt]

theorem BandRepresentation.indicator_iUnion_isLUB
    {f : ℕ → Set R.carrier} (hf : ∀ n, @MeasurableSet _ R.measurable (f n)) :
    IsLUB (range fun n => R.indicator (hf n)) (R.indicator (MeasurableSet.iUnion hf)) := by
  letI := R.measurable
  constructor
  · rintro _ ⟨n, rfl⟩
    exact R.indicator_mono (hf n) _ (subset_iUnion f n)
  · intro x hx
    apply R.map_le_iff.mp
    rw [R.map_indicator]
    apply (Lp.coeFn_le _ _).mp
    have ha (n : ℕ) : ∀ᵐ y ∂ R.measure,
        (f n).indicator (fun _ => (1 : ℝ)) y ≤ (R.map x : R.carrier → ℝ) y := by
      have hn := R.map.monotone (hx ⟨n, rfl⟩)
      rw [R.map_indicator] at hn
      filter_upwards [(Lp.coeFn_le _ _).mpr hn, coeFn_indicatorLp R (hf n)] with y hy hfy
      exact hfy ▸ hy
    filter_upwards [ae_all_iff.mpr ha, coeFn_indicatorLp R (MeasurableSet.iUnion hf)]
      with y hy hyu
    change (R.indicatorLp (MeasurableSet.iUnion hf) : R.carrier → ℝ) y ≤
      (R.map x : R.carrier → ℝ) y
    rw [hyu]
    by_cases h : y ∈ ⋃ n, f n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h
      simpa only [indicator_of_mem h, indicator_of_mem hn] using hy n
    · have h0 : y ∉ f 0 := fun h0 => h (mem_iUnion.mpr ⟨0, h0⟩)
      simpa only [indicator_of_notMem h, indicator_of_notMem h0] using hy 0

theorem BandRepresentation.tendsto_indicator_iUnion (hE : DisjointSequencesAreNormNull E)
    {f : ℕ → Set R.carrier} (hf : ∀ n, @MeasurableSet _ R.measurable (f n))
    (hmono : Monotone f) :
    Tendsto (fun n => R.indicator (hf n)) atTop (𝓝 (R.indicator (MeasurableSet.iUnion hf))) := by
  have hm : Monotone (fun n => R.indicator (hf n)) :=
    fun i j hij => R.indicator_mono (hf i) (hf j) (hmono hij)
  have hlub := R.indicator_iUnion_isLUB hf
  obtain ⟨x, hx⟩ := tendsto_of_monotone_bddAbove hE hm
    ⟨_, fun n => hlub.1 ⟨n, rfl⟩⟩
  have heq := (isLUB_of_tendsto_atTop hm hx).unique hlub
  rwa [heq] at hx

end IndicatorAlgebra

section IndicatorMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)

local instance : MeasurableSpace R.carrier := R.measurable

/-- The properties of a modular used to construct the indicator measure. -/
structure IndicatorModular (E : Type*) [TopologicalSpace E] [AddGroup E] [Lattice E] where
  value : E → ℝ
  continuous : Continuous value
  nonneg : ∀ x, 0 ≤ value x
  eq_zero_iff : ∀ x, value x = 0 ↔ x = 0
  disjoint_add : ∀ ⦃x y : E⦄, |x| ⊓ |y| = 0 → value (x + y) = value x + value y

variable (Θ : IndicatorModular E) (hE : DisjointSequencesAreNormNull E)

include hE in
private theorem indicatorMass_tendsto_sums {f : ℕ → Set R.carrier}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, Θ.value (R.indicator (hf i))) atTop
      (𝓝 (Θ.value (R.indicator (MeasurableSet.iUnion hf)))) := by
  let H (n : ℕ) : MeasurableSet (accumulate f n) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun (_ : k ≤ n) => hf k
  have hunion : (⋃ n, accumulate f n) = ⋃ n, f n := Set.iUnion_accumulate
  have hacc := R.tendsto_indicator_iUnion hE H monotone_accumulate
  have ht : Tendsto (fun n => R.indicator (H n)) atTop
      (𝓝 (R.indicator (MeasurableSet.iUnion hf))) := by
    have heq := R.indicator_congr (MeasurableSet.iUnion H) (MeasurableSet.iUnion hf) hunion
    rwa [heq] at hacc
  have hpartial (n : ℕ) :
      Θ.value (R.indicator (H n)) = ∑ i ∈ Finset.range (n + 1), Θ.value (R.indicator (hf i)) := by
    induction n with
    | zero =>
      have h := R.indicator_congr (H 0) (hf 0) (accumulate_zero_nat f)
      rw [h, Finset.sum_range_one]
    | succ n ih =>
      have he := R.indicator_congr (H (n + 1)) ((H n).union (hf (n + 1))) (accumulate_succ f n)
      have hdis := disjoint_accumulate hd (Nat.lt_succ_self n)
      have hdabs : |R.indicator (H n)| ⊓ |R.indicator (hf (n + 1))| = 0 := by
        simpa only [abs_of_nonneg (R.indicator_nonneg (H n)),
          abs_of_nonneg (R.indicator_nonneg (hf (n + 1)))] using
          R.indicator_inf_eq_zero (H n) (hf (n + 1)) hdis
      rw [he, R.indicator_union (H n) (hf (n + 1)) hdis, Θ.disjoint_add hdabs,
        ih, Finset.sum_range_succ (n := n + 1)]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (Θ.continuous.continuousAt.tendsto.comp ht).congr hpartial

/-- The finite measure whose value on a measurable set is the modular of
its indicator. -/
def indicatorMeasure : Measure R.carrier :=
  measureOfRealSetFunction (fun _ hs => Θ.value (R.indicator hs)) (fun _ hs => Θ.nonneg _)
    ((Θ.eq_zero_iff _).mpr ((R.indicator_eq_zero_iff _).mpr (by simp)))
    (fun {f} hf hd => indicatorMass_tendsto_sums R Θ hE (f := f) hf hd)

instance : IsFiniteMeasure (indicatorMeasure R Θ hE) := by
  unfold indicatorMeasure
  infer_instance

theorem indicatorMeasure_apply {s : Set R.carrier} (hs : MeasurableSet s) :
    indicatorMeasure R Θ hE s = ENNReal.ofReal (Θ.value (R.indicator hs)) :=
  measureOfRealSetFunction_apply _ _ _ _ hs

theorem indicatorMeasure_real {s : Set R.carrier} (hs : MeasurableSet s) :
    (indicatorMeasure R Θ hE).real s = Θ.value (R.indicator hs) := by
  rw [measureReal_def, indicatorMeasure_apply R Θ hE hs,
    ENNReal.toReal_ofReal (Θ.nonneg _)]

theorem indicatorMeasure_apply_eq_zero_iff {s : Set R.carrier} (hs : MeasurableSet s) :
    indicatorMeasure R Θ hE s = 0 ↔ R.measure s = 0 := by
  rw [indicatorMeasure_apply R Θ hE hs, ENNReal.ofReal_eq_zero]
  have he : Θ.value (R.indicator hs) ≤ 0 ↔ Θ.value (R.indicator hs) = 0 :=
    ⟨fun h => le_antisymm h (Θ.nonneg _), fun h => h.le⟩
  exact he.trans ((Θ.eq_zero_iff _).trans (R.indicator_eq_zero_iff hs))

theorem indicatorMeasure_absolutelyContinuous :
    indicatorMeasure R Θ hE ≪ R.measure := by
  intro s hs
  exact (indicatorMeasure_apply_eq_zero_iff R Θ hE (R.complete.out s hs)).mpr hs

theorem absolutelyContinuous_indicatorMeasure :
    R.measure ≪ indicatorMeasure R Θ hE := by
  intro s hs
  let t := toMeasurable (indicatorMeasure R Θ hE) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have htz : indicatorMeasure R Θ hE t = 0 := (measure_toMeasurable s).trans hs
  exact measure_mono_null (subset_toMeasurable _ _)
    ((indicatorMeasure_apply_eq_zero_iff R Θ hE ht).mp htz)

end IndicatorMeasure

end
end Axioms2
