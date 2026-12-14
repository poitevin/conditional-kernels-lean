import Axioms2.IndicatorDerivativeMeasure
import Axioms2.IndicatorMoments
import Mathlib.Analysis.Convex.Jensen

/-! Semantic indicator defects and their behavior under finite refinement. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice
open Nakano.ContinuousLogic
open scoped ENNReal Function BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)
  {r s : ℝ} (Θ : ScalingModular E r s) (hE : DisjointSequencesAreNormNull E)

local instance indicatorDefectMeasurable : MeasurableSpace R.carrier := R.measurable

section ExponentialProfile

variable (T : ScalingModular E r s)

/-- The logarithm of a scaled modular, normalized at scale one. -/
def normalizedExponentialLogProfile (x : E) (t : ℝ) : ℝ :=
  Real.log (exponentialProfile T x t) - Real.log (T.value x)

/-- The symmetric logarithmic defect weighted by the modular at scale one. -/
def weightedExponentialLogDefect (x : E) (t : ℝ) : ℝ :=
  T.value x * (normalizedExponentialLogProfile T x t + normalizedExponentialLogProfile T x (-t))

omit [RealBanachLattice E] in
theorem exp_normalizedExponentialLogProfile_mul_mass (x : E) (t : ℝ) :
    T.value x * Real.exp (normalizedExponentialLogProfile T x t) =
      exponentialProfile T x t := by
  change T.value x * Real.exp (Real.log (exponentialProfile T x t) -
    Real.log (T.value x)) = exponentialProfile T x t
  by_cases hx : x = 0
  · have h₀ := (T.eq_zero_iff 0).mpr rfl
    simp [hx, h₀, exponentialProfile]
  · have hm : 0 < T.value x := lt_of_le_of_ne (T.nonneg x)
      (fun h => hx ((T.eq_zero_iff x).mp h.symm))
    have hn : 0 < T.value (Real.exp t • x) := lt_of_le_of_ne (T.nonneg _)
      (fun h => hx ((smul_eq_zero.mp ((T.eq_zero_iff _).mp h.symm)).resolve_left
        (Real.exp_pos t).ne'))
    rw [Real.exp_sub, exponentialProfile, Real.exp_log hn, Real.exp_log hm]
    field_simp

end ExponentialProfile

/-- The normalized logarithm of an indicator's exponential profile. -/
def indicatorLogProfile {a : Set R.carrier} (ha : MeasurableSet a) (t : ℝ) : ℝ :=
  Real.log (exponentialProfile Θ (R.indicator ha) t) - Real.log (Θ.value (R.indicator ha))

/-- The mass-weighted symmetric logarithmic defect. Its value on a null
set is zero. -/
def indicatorWeightedDefect {a : Set R.carrier} (ha : MeasurableSet a) (t : ℝ) : ℝ :=
  Θ.value (R.indicator ha) *
    (indicatorLogProfile R Θ ha t + indicatorLogProfile R Θ ha (-t))

omit [RealBanachLattice E] in
@[simp]
theorem indicatorLogProfile_zero {a : Set R.carrier} (ha : MeasurableSet a) :
    indicatorLogProfile R Θ ha 0 = 0 := by
  simp [indicatorLogProfile]

/-- The modular obtained by rescaling all its arguments by the same
positive exponential. The indicator measure construction applies at
every scale. -/
private def exponentialIndicatorModular (t : ℝ) : IndicatorModular E where
  value x := exponentialProfile Θ x t
  continuous := Θ.continuous.comp (continuous_const.smul continuous_id)
  nonneg x := Θ.nonneg (Real.exp t • x)
  eq_zero_iff x := (Θ.eq_zero_iff (Real.exp t • x)).trans
    (by simp [smul_eq_zero, (Real.exp_pos t).ne'])
  disjoint_add := fun _ _ hd => exponentialProfile_add Θ hd t

include hE in
/-- Additivity of the exponential profiles on finite measurable partitions. -/
theorem exponentialProfile_iUnion_fintype {ι : Type*} [Fintype ι]
    (b : ι → Set R.carrier) (hb : ∀ i, MeasurableSet (b i)) (hd : Pairwise (Disjoint on b))
    (t : ℝ) :
    exponentialProfile Θ (R.indicator (MeasurableSet.iUnion hb)) t =
      ∑ i, exponentialProfile Θ (R.indicator (hb i)) t := by
  let T := exponentialIndicatorModular Θ t
  let μ := indicatorMeasure R T hE
  have hadd := measureReal_iUnion_fintype (μ := μ) hd hb
  dsimp only [μ] at hadd
  rw [indicatorMeasure_real R T hE (MeasurableSet.iUnion hb)] at hadd
  simp_rw [indicatorMeasure_real R T hE (hb _)] at hadd
  exact hadd

omit [RealBanachLattice E] in
private theorem exp_indicatorLogProfile_mul_mass {a : Set R.carrier}
    (ha : MeasurableSet a) (t : ℝ) :
    Θ.value (R.indicator ha) * Real.exp (indicatorLogProfile R Θ ha t) =
      exponentialProfile Θ (R.indicator ha) t :=
  exp_normalizedExponentialLogProfile_mul_mass Θ (R.indicator ha) t

omit [RealBanachLattice E] in
/-- The raw nonnegative defect used by the compiled axiom bounds the
semantic logarithmic defect. The power window removes both ratio clamps. -/
theorem weightedExponentialLogDefect_le_semanticRaw (interval : WeightedDefect.ExponentInterval)
    (T : ScalingModular E interval.lower interval.upper)
    (x : E) (q : ℚ) (hq : 0 < q) :
    weightedExponentialLogDefect T x (Real.log (q : ℝ)) ≤
      WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale interval q hq)
        (T.value x) (T.value ((q : ℝ) • x))
        (T.value (((q⁻¹ : ℚ) : ℝ) • x)) := by
  let m := T.value x
  let f := T.value ((q : ℝ) • x)
  let b := T.value (((q⁻¹ : ℚ) : ℝ) • x)
  let w := WeightedDefect.Window.ofScale interval q hq
  change weightedExponentialLogDefect T x (Real.log (q : ℝ)) ≤ WeightedDefect.semanticRaw w m f b
  rcases (show 0 ≤ m from T.nonneg x).eq_or_lt with hm | hm
  · change m * _ ≤ WeightedDefect.semanticRaw w m f b
    simp [← hm]
  · have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
    have hqin : 0 < ((q⁻¹ : ℚ) : ℝ) := by exact_mod_cast inv_pos.mpr hq
    have hf : w.forwardLower * m ≤ f ∧ f ≤ w.forwardUpper * m :=
      T.power_window (q : ℝ) hqp x
    have hb : w.backwardLower * m ≤ b ∧ b ≤ w.backwardUpper * m :=
      T.power_window ((q⁻¹ : ℚ) : ℝ) hqin x
    have hfp : 0 < f := (mul_pos w.forwardLower_pos hm).trans_le hf.1
    have hbp : 0 < b := (mul_pos w.backwardLower_pos hm).trans_le hb.1
    rw [WeightedDefect.semanticRaw_eq_of_pos_of_ratio_mem w hm
      ((le_div_iff₀ hm).mpr hf.1) ((div_le_iff₀ hm).mpr hf.2)
      ((le_div_iff₀ hm).mpr hb.1) ((div_le_iff₀ hm).mpr hb.2)]
    have hlog : normalizedExponentialLogProfile T x (Real.log (q : ℝ)) +
        normalizedExponentialLogProfile T x (-Real.log (q : ℝ)) =
      Real.log ((f / m) * (b / m)) := by
      rw [Real.log_mul (div_ne_zero hfp.ne' hm.ne') (div_ne_zero hbp.ne' hm.ne'),
        Real.log_div hfp.ne' hm.ne', Real.log_div hbp.ne' hm.ne']
      simp only [normalizedExponentialLogProfile, exponentialProfile, Real.exp_neg, Real.exp_log hqp,
        Rat.cast_inv, m, f, b]
    unfold weightedExponentialLogDefect
    rw [hlog]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hm.le

omit [RealBanachLattice E] in
theorem indicatorWeightedDefect_le_semanticRaw (interval : WeightedDefect.ExponentInterval)
    (T : ScalingModular E interval.lower interval.upper)
    {a : Set R.carrier} (ha : MeasurableSet a) (q : ℚ) (hq : 0 < q) :
    indicatorWeightedDefect R T ha (Real.log (q : ℝ)) ≤
      WeightedDefect.semanticRaw (WeightedDefect.Window.ofScale interval q hq)
        (T.value (R.indicator ha)) (T.value ((q : ℝ) • R.indicator ha))
        (T.value (((q⁻¹ : ℚ) : ℝ) • R.indicator ha)) :=
  weightedExponentialLogDefect_le_semanticRaw interval T (R.indicator ha) q hq

omit [RealBanachLattice E] in
/-- Jensen's inequality for a finite family whose exponential profiles sum
to the profile of a whole vector. -/
theorem sum_weightedExponentialLogProfile_le {ι : Type*} [Fintype ι]
    (whole : E) (piece : ι → E)
    (hadd : ∀ t, (∑ i, exponentialProfile Θ (piece i) t) = exponentialProfile Θ whole t)
    (t : ℝ) :
    (∑ i, Θ.value (piece i) * normalizedExponentialLogProfile Θ (piece i) t) ≤
      Θ.value whole * normalizedExponentialLogProfile Θ whole t := by
  let m (i : ι) := Θ.value (piece i)
  let M := Θ.value whole
  let g (i : ι) := normalizedExponentialLogProfile Θ (piece i) t
  let G := normalizedExponentialLogProfile Θ whole t
  have hsum : ∑ i, m i = M := by simpa only [exponentialProfile_zero] using hadd 0
  have hsumExp : ∑ i, m i * Real.exp (g i) = M * Real.exp G := by
    simpa only [m, M, g, G, exp_normalizedExponentialLogProfile_mul_mass] using hadd t
  change (∑ i, m i * g i) ≤ M * G
  have hm (i : ι) : 0 ≤ m i := Θ.nonneg _
  have hm₀ : 0 ≤ M := Θ.nonneg _
  rcases hm₀.eq_or_lt with hzero | hpos
  · have hmi (i : ι) : m i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm j)).mp
        (hsum.trans hzero.symm) i (Finset.mem_univ _)
    simp [hmi, ← hzero]
  · let w (i : ι) := m i / M
    have hw : ∑ i, w i = 1 := by
      simp only [w, ← Finset.sum_div, hsum, div_self hpos.ne']
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := w) (p := fun i => Real.exp (g i))
      (fun i _ => div_nonneg (hm i) hpos.le) hw (fun i _ => Real.exp_pos (g i))
    simp only [smul_eq_mul, Real.log_exp] at hJ
    have hleft : (∑ i, w i * g i) = (∑ i, m i * g i) / M := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by unfold w; ring)
    have hright : (∑ i, w i * Real.exp (g i)) = Real.exp G := by
      calc
        _ = (∑ i, m i * Real.exp (g i)) / M := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun i _ => by unfold w; ring)
        _ = Real.exp G := by rw [hsumExp, mul_comm M, mul_div_cancel_right₀ _ hpos.ne']
    rw [hleft, hright, Real.log_exp] at hJ
    exact (div_le_iff₀' hpos).mp hJ

omit [RealBanachLattice E] in
theorem sum_weightedExponentialLogDefect_le {ι : Type*} [Fintype ι]
    (whole : E) (piece : ι → E)
    (hadd : ∀ t, (∑ i, exponentialProfile Θ (piece i) t) = exponentialProfile Θ whole t)
    (t : ℝ) :
    (∑ i, weightedExponentialLogDefect Θ (piece i) t) ≤
      weightedExponentialLogDefect Θ whole t := by
  simp only [weightedExponentialLogDefect, mul_add, Finset.sum_add_distrib]
  exact add_le_add (sum_weightedExponentialLogProfile_le Θ whole piece hadd t)
    (sum_weightedExponentialLogProfile_le Θ whole piece hadd (-t))

include hE

/-- Concavity of the logarithm gives the weighted comparison on a finite
partition. Null cells carry weight zero. -/
theorem sum_indicatorLogProfile_le {ι : Type*} [Fintype ι]
    (b : ι → Set R.carrier) (hb : ∀ i, MeasurableSet (b i)) (hd : Pairwise (Disjoint on b))
    (t : ℝ) :
    (∑ i, Θ.value (R.indicator (hb i)) * indicatorLogProfile R Θ (hb i) t) ≤
      Θ.value (R.indicator (MeasurableSet.iUnion hb)) *
        indicatorLogProfile R Θ (MeasurableSet.iUnion hb) t :=
  sum_weightedExponentialLogProfile_le Θ (R.indicator (MeasurableSet.iUnion hb))
    (fun i => R.indicator (hb i)) (fun t => (exponentialProfile_iUnion_fintype R Θ hE b hb hd t).symm) t

/-- Splitting a measurable set into finitely many cells cannot increase
the sum of the symmetric weighted defects. -/
theorem sum_indicatorWeightedDefect_le {ι : Type*} [Fintype ι]
    (b : ι → Set R.carrier) (hb : ∀ i, MeasurableSet (b i)) (hd : Pairwise (Disjoint on b))
    (t : ℝ) :
    (∑ i, indicatorWeightedDefect R Θ (hb i) t) ≤
      indicatorWeightedDefect R Θ (MeasurableSet.iUnion hb) t := by
  simp only [indicatorWeightedDefect, mul_add, Finset.sum_add_distrib]
  exact add_le_add (sum_indicatorLogProfile_le R Θ hE b hb hd t)
    (sum_indicatorLogProfile_le R Θ hE b hb hd (-t))

/-- Refinement by the intersections with a finite measurable partition of
the coordinate space decreases the total weighted defect. -/
theorem sum_indicatorWeightedDefect_refine {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → Set R.carrier) (hb : ∀ i, MeasurableSet (b i))
    (c : κ → Set R.carrier) (hc : ∀ j, MeasurableSet (c j)) (hd : Pairwise (Disjoint on c))
    (hcover : (⋃ j, c j) = univ) (t : ℝ) :
    (∑ i, ∑ j, indicatorWeightedDefect R Θ ((hb i).inter (hc j)) t) ≤
      ∑ i, indicatorWeightedDefect R Θ (hb i) t := by
  apply Finset.sum_le_sum
  intro i _
  let d j := b i ∩ c j
  let hmeas (j : κ) := (hb i).inter (hc j)
  have hdis : Pairwise (Disjoint on d) := fun j k hjk =>
    (hd hjk).mono inter_subset_right inter_subset_right
  have hi := sum_indicatorWeightedDefect_le R Θ hE d hmeas hdis t
  have he : (⋃ j, d j) = b i := by simp only [d, ← inter_iUnion, hcover, inter_univ]
  have hi' := R.indicator_congr (MeasurableSet.iUnion hmeas) (hb i) he
  simp only [indicatorWeightedDefect, indicatorLogProfile, hi'] at hi ⊢
  exact hi

local notation "ν" => indicatorMeasure R Θ.toIndicatorModular hE

/-- The moment estimate for one nonnull indicator. Its exponent is the
average of the recovered density, as supplied by the derivative identity. -/
theorem indicator_moment_error_of_log_convex (hr : 0 ≤ r) (hrs : r ≤ s)
    {a : Set R.carrier} (ha : MeasurableSet a) (hm : ν a ≠ 0)
    (hG : ConvexOn ℝ univ (indicatorLogProfile R Θ ha)) (t : ℝ) :
    let m := Θ.value (R.indicator ha)
    let q := (∫ ω in a, indicatorExponent R Θ hE hr hrs ω ∂ ν) / m
    let error := exponentialProfile Θ (R.indicator ha) t - m * Real.exp (t * q)
    0 ≤ error ∧ error ≤ Real.exp (s * |t|) * indicatorWeightedDefect R Θ ha t := by
  dsimp only
  have hm' : 0 < Θ.value (R.indicator ha) := by
    rw [← indicatorMeasure_real R Θ.toIndicatorModular hE ha]
    exact ENNReal.toReal_pos hm (measure_ne_top ν a)
  have hd := indicator_logProfile_hasRightDeriv R Θ hE hr hrs ha hm
  rw [indicatorMeasure_real R Θ.toIndicatorModular hE ha] at hd
  have hq := hd.derivWithin (uniqueDiffWithinAt_Ioi 0)
  change derivWithin (indicatorLogProfile R Θ ha) (Ioi 0) 0 =
    (∫ ω in a, indicatorExponent R Θ hE hr hrs ω ∂ ν) / Θ.value (R.indicator ha) at hq
  have hbound (b : ℝ) (hb : 0 ≤ b) (hbs : b ≤ s) :
      (Real.exp t) ^ b ≤ Real.exp (s * |t|) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm t, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left (le_abs_self t) hb).trans
      (mul_le_mul_of_nonneg_right hbs (abs_nonneg t))
  have hexp : exponentialProfile Θ (R.indicator ha) t ≤ Real.exp (s * |t|) * Θ.value (R.indicator ha) :=
    (Θ.power_window (Real.exp t) (Real.exp_pos t) (R.indicator ha)).2.trans
      (mul_le_mul_of_nonneg_right (max_le (hbound r hr hrs) (hbound s (hr.trans hrs) le_rfl)) hm'.le)
  have hwindow : indicatorLogProfile R Θ ha t ≤ s * |t| := by
    apply Real.exp_le_exp.mp
    apply (mul_le_mul_iff_left₀ hm').mp
    rw [mul_comm (Real.exp (indicatorLogProfile R Θ ha t)), exp_indicatorLogProfile_mul_mass]
    exact hexp
  have h := indicator_moment_error hG (indicatorLogProfile_zero R Θ ha)
    hm'.le hwindow
  simp only [hq, exp_indicatorLogProfile_mul_mass, ← mul_assoc, indicatorWeightedDefect] at h ⊢
  exact h

/-- Adding the cell estimates compares the profile of the union to the
partition sum of powers at the cell averages of the recovered exponent. -/
theorem indicator_partition_moment_error (hr : 0 ≤ r) (hrs : r ≤ s)
    {ι : Type*} [Fintype ι] (b : ι → Set R.carrier)
    (hb : ∀ i, MeasurableSet (b i)) (hd : Pairwise (Disjoint on b))
    (hG : ∀ i, ν (b i) ≠ 0 → ConvexOn ℝ univ (indicatorLogProfile R Θ (hb i))) (t : ℝ) :
    let approx i := Θ.value (R.indicator (hb i)) * Real.exp
      (t * ((∫ ω in b i, indicatorExponent R Θ hE hr hrs ω ∂ ν) / Θ.value (R.indicator (hb i))))
    let error := exponentialProfile Θ (R.indicator (MeasurableSet.iUnion hb)) t - ∑ i, approx i
    0 ≤ error ∧ error ≤ Real.exp (s * |t|) * ∑ i, indicatorWeightedDefect R Θ (hb i) t := by
  let approx i := Θ.value (R.indicator (hb i)) * Real.exp
    (t * ((∫ ω in b i, indicatorExponent R Θ hE hr hrs ω ∂ ν) / Θ.value (R.indicator (hb i))))
  have hcell (i : ι) :
      0 ≤ exponentialProfile Θ (R.indicator (hb i)) t - approx i ∧
        exponentialProfile Θ (R.indicator (hb i)) t - approx i ≤
          Real.exp (s * |t|) * indicatorWeightedDefect R Θ (hb i) t := by
    by_cases hm : ν (b i) = 0
    · have hmass : Θ.value (R.indicator (hb i)) = 0 := by
        rw [← indicatorMeasure_real R Θ.toIndicatorModular hE (hb i), measureReal_def, hm, ENNReal.toReal_zero]
      have hx := (Θ.eq_zero_iff _).mp hmass
      simp [approx, indicatorWeightedDefect, exponentialProfile, hx, (Θ.eq_zero_iff 0).mpr rfl]
    · exact indicator_moment_error_of_log_convex R Θ hE hr hrs (hb i) hm (hG i hm) t
  change 0 ≤ exponentialProfile Θ (R.indicator (MeasurableSet.iUnion hb)) t - ∑ i, approx i ∧
    exponentialProfile Θ (R.indicator (MeasurableSet.iUnion hb)) t - ∑ i, approx i ≤ _
  rw [exponentialProfile_iUnion_fintype R Θ hE b hb hd t, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact ⟨Finset.sum_nonneg fun i _ => (hcell i).1, Finset.sum_le_sum fun i _ => (hcell i).2⟩

end
end Axioms2
