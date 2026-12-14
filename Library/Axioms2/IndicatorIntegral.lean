import Axioms2.IndicatorDefect
import Mathlib.Order.Disjointed

/-! Compare the partition sums at cell-average exponents to the integrals
of the exponential of the recovered exponent. -/

namespace Axioms2

open Set Filter MeasureTheory GurarijBanachLattice
open scoped ENNReal Function BigOperators Topology

noncomputable section

section FiniteAverages

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exists_finite_measurable_partition_near {p : Ω → ℝ} (hp : Measurable p)
    {r s : ℝ} (hpK : ∀ ω, p ω ∈ Icc r s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (b : Fin n → Set Ω) (c : Fin n → ℝ), (∀ i, MeasurableSet (b i)) ∧
      Pairwise (Disjoint on b) ∧ (⋃ i, b i) = univ ∧
      ∀ i ω, ω ∈ b i → dist (p ω) (c i) < δ := by
  classical
  obtain ⟨centers, _, hfinite, hcover⟩ := (isCompact_Icc (a := r) (b := s)).finite_cover_balls hδ
  letI := hfinite.fintype
  let e := Fintype.equivFin centers
  let c (i : Fin (Fintype.card centers)) : ℝ := (e.symm i : centers)
  let a i := p ⁻¹' Metric.ball (c i) δ
  let b := disjointed a
  have ha (i : Fin (Fintype.card centers)) : MeasurableSet (a i) := hp Metric.isOpen_ball.measurableSet
  have hb (i : Fin (Fintype.card centers)) : MeasurableSet (b i) := by
    rw [show b i = a i ∩ ⋂ j < i, (a j)ᶜ from disjointed_eq_inter_compl a i]
    exact (ha i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (ha j).compl)
  have hunion : (⋃ i, b i) = univ := by
    rw [show (⋃ i, b i) = ⋃ i, a i from iUnion_disjointed]
    apply eq_univ_of_forall
    intro ω
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover (hpK ω))
    obtain ⟨hvc, hvδ⟩ := mem_iUnion.mp hv
    refine mem_iUnion.mpr ⟨e ⟨v, hvc⟩, ?_⟩
    simpa [a, c] using hvδ
  exact ⟨_, b, c, hb, disjoint_disjointed a, hunion,
    fun i ω hω => disjointed_subset a i hω⟩

variable {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem average_mem_Icc {p : Ω → ℝ} (hp : Integrable p μ)
    {a : Set Ω} (ha : MeasurableSet a) (hm : μ a ≠ 0) {l u : ℝ}
    (hb : ∀ ω ∈ a, p ω ∈ Icc l u) :
    (∫ ω in a, p ω ∂ μ) / μ.real a ∈ Icc l u := by
  have hm' : 0 < μ.real a := ENNReal.toReal_pos hm (measure_ne_top μ a)
  constructor
  · apply (le_div_iff₀ hm').mpr
    have h := setIntegral_mono_on (integrable_const l) hp.integrableOn ha (fun ω hω => (hb ω hω).1)
    rwa [setIntegral_const, smul_eq_mul, mul_comm (μ.real a)] at h
  · apply (div_le_iff₀ hm').mpr
    have h := setIntegral_mono_on hp.integrableOn (integrable_const u) ha (fun ω hω => (hb ω hω).2)
    rwa [setIntegral_const, smul_eq_mul, mul_comm (μ.real a)] at h

private theorem average_exp_error_le {p : Ω → ℝ} (hp : Integrable p μ)
    {a : Set Ω} (ha : MeasurableSet a) {r s t ε δ c : ℝ}
    (hpK : ∀ ω, p ω ∈ Icc r s) (hδ : 0 < δ)
    (hball : ∀ ω ∈ a, dist (p ω) c < δ)
    (hclose : ∀ x ∈ Icc r s, ∀ y ∈ Icc r s, dist x y < 3 * δ →
      dist (Real.exp (t * x)) (Real.exp (t * y)) < ε)
    (hf : Integrable (fun ω => Real.exp (t * p ω)) μ) :
    let q := (∫ ω in a, p ω ∂ μ) / μ.real a
    |μ.real a * Real.exp (t * q) - ∫ ω in a, Real.exp (t * p ω) ∂ μ| ≤ ε * μ.real a := by
  dsimp only
  by_cases hm : μ a = 0
  · have hm' : μ.real a = 0 := by simp [measureReal_def, hm]
    simp [hm', setIntegral_measure_zero (fun ω => Real.exp (t * p ω)) hm]
  let q := (∫ ω in a, p ω ∂ μ) / μ.real a
  let z := Real.exp (t * q)
  have hqK : q ∈ Icc r s := average_mem_Icc hp ha hm (fun ω _ => hpK ω)
  have hq : q ∈ Icc (c - δ) (c + δ) :=
    average_mem_Icc hp ha hm (by
      intro ω hω
      have h := hball ω hω
      rw [Real.dist_eq, abs_lt] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hqδ : dist q c ≤ δ := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hc (ω : Ω) (hω : ω ∈ a) : ‖z - Real.exp (t * p ω)‖ ≤ ε := by
    have hqq : dist q (p ω) < 3 * δ := by
      have hh := dist_triangle q c (p ω)
      have hω' := hball ω hω
      rw [dist_comm (p ω) c] at hω'
      linarith
    have h := hclose q hqK (p ω) (hpK ω) hqq
    rw [Real.dist_eq, ← Real.norm_eq_abs] at h
    exact h.le
  change |μ.real a * z - ∫ ω in a, Real.exp (t * p ω) ∂ μ| ≤ _
  rw [← Real.norm_eq_abs, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (integrable_const z) hf.integrableOn]
  have h := norm_integral_le_of_norm_le_const ((ae_restrict_mem (μ := μ) ha).mono hc)
  rwa [measureReal_restrict_apply_univ] at h

private theorem exp_mul_le_exp_abs_mul {s u t : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) :
    Real.exp (t * u) ≤ Real.exp (|t| * s) :=
  Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self t) hu).trans
    (mul_le_mul_of_nonneg_left hus (abs_nonneg t)))

/-- Exponential moments of a bounded nonnegative measurable exponent vary
continuously in the real log scale. -/
theorem continuous_setIntegral_exp_mul_of_mem_Icc {p : Ω → ℝ} (hp : Measurable p)
    {s : ℝ} (hs : 0 ≤ s) (hb : ∀ ω, p ω ∈ Icc 0 s) (a : Set Ω) :
    Continuous (fun t : ℝ => ∫ ω in a, Real.exp (t * p ω) ∂ μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (μ := μ.restrict a) (bound := fun _ => Real.exp ((|t| + 1) * s))
  · exact Eventually.of_forall fun q => ((measurable_const.mul hp).exp).aestronglyMeasurable
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one : t ∈ Metric.ball t 1)]
      with q hq
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply (exp_mul_le_exp_abs_mul (hb ω).1 (hb ω).2).trans
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hs
      rw [Metric.mem_ball, Real.dist_eq] at hq
      have h := abs_add_le (q - t) t
      rw [sub_add_cancel] at h
      linarith
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousAt

end FiniteAverages

section IndicatorMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [RealBanachLattice E] {u : E} (R : BandRepresentation E u)
  {r s : ℝ} (Θ : ScalingModular E r s) (hE : DisjointSequencesAreNormNull E)
  (hr : 0 ≤ r) (hrs : r ≤ s)

local instance indicatorIntegralMeasurable : MeasurableSpace R.carrier := R.measurable
local notation "ν" => indicatorMeasure R Θ.toIndicatorModular hE
local notation "p" => indicatorExponent R Θ hE hr hrs

/-- Small-defect partitions suffice for the indicator moment identity at
one log scale. Refinement by a finite cover of the exponent interval
compares the cell averages to the exponent itself in the integral. -/
theorem indicator_moment_of_small_defect
    (hG : ∀ {a : Set R.carrier} (ha : MeasurableSet a), ν a ≠ 0 →
      ConvexOn ℝ univ (indicatorLogProfile R Θ ha))
    {a : Set R.carrier} (ha : MeasurableSet a) (t : ℝ)
    (hsmall : ∀ η > 0, ∃ (m : ℕ) (b : Fin m → Set R.carrier) (hb : ∀ i, MeasurableSet (b i)),
      Pairwise (Disjoint on b) ∧ (⋃ i, b i) = a ∧
        (∑ i, indicatorWeightedDefect R Θ (hb i) t) < η) :
    exponentialProfile Θ (R.indicator ha) t = ∫ ω in a, Real.exp (t * p ω) ∂ ν := by
  let g (x : ℝ) := Real.exp (t * x)
  let f (ω : R.carrier) := g (p ω)
  have hp := measurable_indicatorExponent R Θ hE hr hrs
  have hpK := indicatorExponent_mem R Θ hE hr hrs
  have hp₀ (ω : R.carrier) : 0 ≤ p ω := hr.trans (hpK ω).1
  have hpi : Integrable p ν := (integrable_const s).mono' hp.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hp₀ ω)]; exact (hpK ω).2)
  have hfi : Integrable f ν := (integrable_const (Real.exp (|t| * s))).mono'
    ((measurable_const.mul hp).exp.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      change ‖Real.exp (t * p ω)‖ ≤ _
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_mul_le_exp_abs_mul (hp₀ ω) (hpK ω).2)
  have hg : UniformContinuousOn g (Icc r s) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  let C := Real.exp (s * |t|)
  let η := ε / (2 * C)
  let ε' := ε / (2 * ((ν).real a + 1))
  have hC : 0 < C := Real.exp_pos _
  have hη : 0 < η := div_pos hε (by positivity)
  have hμa : 0 ≤ (ν).real a := measureReal_nonneg
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg ε' hε'
  let δ := δ₀ / 3
  have hδ' : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨m, b, hb, hbd, hba, hbsmall⟩ := hsmall η hη
  obtain ⟨n, c, center, hc, hcd, hcover, hcδ⟩ :=
    exists_finite_measurable_partition_near hp hpK hδ'
  let d (j : Fin m × Fin n) := b j.1 ∩ c j.2
  let hd (j : Fin m × Fin n) : MeasurableSet (d j) := (hb j.1).inter (hc j.2)
  have hdd : Pairwise (Disjoint on d) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hne
    by_cases he : i = k
    · subst k
      exact (hcd (fun h : j = l => hne (by subst l; rfl))).mono inter_subset_right inter_subset_right
    · exact (hbd he).mono inter_subset_left inter_subset_left
  have hda : (⋃ j, d j) = a := by
    ext ω
    simp only [d, mem_iUnion, Prod.exists, mem_inter_iff]
    constructor
    · rintro ⟨i, j, hω, _⟩
      rw [← hba]
      exact mem_iUnion.mpr ⟨i, hω⟩
    · intro hω
      have hi : ω ∈ ⋃ i, b i := hba.symm ▸ hω
      have hj : ω ∈ ⋃ j, c j := hcover.symm ▸ mem_univ ω
      obtain ⟨i, hi⟩ := mem_iUnion.mp hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hj
      exact ⟨i, j, hi, hj⟩
  have hdsmall : (∑ j, indicatorWeightedDefect R Θ (hd j) t) < η := by
    rw [Fintype.sum_prod_type]
    exact (sum_indicatorWeightedDefect_refine R Θ hE b hb c hc hcd hcover t).trans_lt hbsmall
  let aTerm (j : Fin m × Fin n) :=
    (ν).real (d j) * g ((∫ ω in d j, p ω ∂ ν) / (ν).real (d j))
  have happrox := indicator_partition_moment_error R Θ hE hr hrs d hd hdd (fun j => hG (hd j)) t
  dsimp only at happrox
  simp_rw [← indicatorMeasure_real R Θ.toIndicatorModular hE (hd _)] at happrox
  have hhead := R.indicator_congr (MeasurableSet.iUnion hd) ha hda
  rw [hhead] at happrox
  change 0 ≤ exponentialProfile Θ (R.indicator ha) t - ∑ j, aTerm j ∧
    exponentialProfile Θ (R.indicator ha) t - ∑ j, aTerm j ≤ C * _ at happrox
  have hfirst : |exponentialProfile Θ (R.indicator ha) t - ∑ j, aTerm j| ≤ ε / 2 := by
    rw [abs_of_nonneg happrox.1]
    have heq : C * η = ε / 2 := by dsimp [η]; field_simp
    exact happrox.2.trans ((mul_le_mul_of_nonneg_left hdsmall.le hC.le).trans_eq heq)
  have herr (j : Fin m × Fin n) : |aTerm j - ∫ ω in d j, f ω ∂ ν| ≤ ε' * (ν).real (d j) := by
    exact average_exp_error_le hpi (hd j) hpK hδ'
      (fun _ hω => hcδ j.2 _ hω.2)
      (fun x hx y hy hxy => hδ x hx y hy (by dsimp [δ] at hxy; linarith)) hfi
  have hsum := integral_iUnion_fintype hd hdd (fun _ => hfi.integrableOn)
  rw [hda] at hsum
  have hmass := measureReal_iUnion_fintype (μ := ν) hdd hd
  rw [hda] at hmass
  have hsecond : |(∑ j, aTerm j) - ∫ ω in a, f ω ∂ ν| ≤ ε / 2 := by
    rw [hsum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |aTerm j - ∫ ω in d j, f ω ∂ ν| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => aTerm j - ∫ ω in d j, f ω ∂ ν)
      _ ≤ ∑ j, ε' * (ν).real (d j) := Finset.sum_le_sum fun j _ => herr j
      _ = ε' * (ν).real a := by rw [← Finset.mul_sum, ← hmass]
      _ ≤ ε / 2 := by
        dsimp [ε']
        have hden : 0 < 2 * ((ν).real a + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith
  change |exponentialProfile Θ (R.indicator ha) t - ∫ ω in a, f ω ∂ ν| ≤ ε
  have hh := abs_sub_le (exponentialProfile Θ (R.indicator ha) t) (∑ j, aTerm j) (∫ ω in a, f ω ∂ ν)
  linarith

end IndicatorMoment

end
end Axioms2
