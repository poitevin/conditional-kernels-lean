import ConditionalKernelsNondividing.ModularComponentSequences
import Nakano.Analysis.FiniteDisjointSpan

/-!
Positive rational scaled modulars detect convergence of Luxemburg norms.
Applied to the component test sequence, this supplies convergence of the
two scalar component norms without asserting convergence of the vectors.
No QE, stability or model-theoretic saturation is assumed.
-/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

/-- The real modular is strictly below one inside the open norm unit
ball. Convexity and the closed unit-ball criterion give the strictness. -/
theorem realModular_lt_one_of_norm_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    {f : p.Space μ} (hf : ‖f‖ < 1) : p.realModular μ f < 1 := by
  obtain ⟨t, hft, ht⟩ := exists_between hf
  have htpos : 0 < t := lt_of_le_of_lt (norm_nonneg f) hft
  let g : p.Space μ := t⁻¹ • f
  have hgnorm : ‖g‖ ≤ 1 := by
    change ‖(t⁻¹ : ℝ) • f‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    exact (inv_mul_le_one₀ htpos).2 hft.le
  have hgmod := (p.norm_le_one_iff_realModular_le_one μ g).mp hgnorm
  have hfg : t • g = f := by
    dsimp [g]
    rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
  have hconv := p.realModular_convex μ g 0 (a := t) (b := 1 - t)
    htpos.le (sub_nonneg.mpr ht.le) (by ring)
  have hzero : p.realModular μ (0 : p.Space μ) = 0 := by
    simp [Exponent.realModular, p.modular_zero μ]
  rw [smul_zero, add_zero, hfg, hzero, mul_zero, add_zero] at hconv
  exact (hconv.trans (by simpa using mul_le_mul_of_nonneg_left hgmod htpos.le)).trans_lt ht

/-- Convergence of the real modular at every positive rational scalar
forces convergence of the Luxemburg norms. The source and target spaces
and exponent bounds may differ, and the convergence filter is arbitrary. -/
theorem tendsto_norm_of_rat_scaled_modulars_tendsto
    {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {f : p.Space μ} {g : ι → q.Space ν} {l : Filter ι}
    (h : ∀ r : ℚ, 0 < r →
      Tendsto (fun i => q.realModular ν ((r : ℝ) • g i)) l
        (𝓝 (p.realModular μ ((r : ℝ) • f)))) :
    Tendsto (fun i => ‖g i‖) l (𝓝 ‖f‖) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun i => ha0.trans_le (norm_nonneg (g i))
    have ha0' : 0 ≤ a := le_of_not_gt ha0
    obtain ⟨d, had, hdf⟩ := exists_rat_btwn ha
    have hdpos : 0 < (d : ℝ) := ha0'.trans_lt had
    have hdposRat : 0 < d := by exact_mod_cast hdpos
    have hn : 1 < ‖((d⁻¹ : ℚ) : ℝ) • f‖ := by
      rw [norm_smul, Rat.cast_inv, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le)]
      exact (one_lt_inv_mul₀ hdpos).2 hdf
    have hm : 1 < p.realModular μ (((d⁻¹ : ℚ) : ℝ) • f) := by
      apply lt_of_not_ge
      intro hle
      exact hn.not_ge ((p.norm_le_one_iff_realModular_le_one μ _).mpr hle)
    filter_upwards [(h d⁻¹ (inv_pos.mpr hdposRat)).eventually_const_lt hm] with i hi
    have hn' : 1 < ‖((d⁻¹ : ℚ) : ℝ) • g i‖ := by
      apply lt_of_not_ge
      intro hle
      exact hi.not_ge ((q.norm_le_one_iff_realModular_le_one ν _).mp hle)
    rw [norm_smul, Rat.cast_inv, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le)] at hn'
    exact had.trans ((one_lt_inv_mul₀ hdpos).mp hn')
  · intro a ha
    obtain ⟨d, hfd, hda⟩ := exists_rat_btwn ha
    have hdpos : 0 < (d : ℝ) := (norm_nonneg f).trans_lt hfd
    have hdposRat : 0 < d := by exact_mod_cast hdpos
    have hn : ‖((d⁻¹ : ℚ) : ℝ) • f‖ < 1 := by
      rw [norm_smul, Rat.cast_inv, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le)]
      exact (inv_mul_lt_one₀ hdpos).2 hfd
    have hm := realModular_lt_one_of_norm_lt_one hn
    filter_upwards [(h d⁻¹ (inv_pos.mpr hdposRat)).eventually_lt_const hm] with i hi
    have hn' := (q.norm_le_one_iff_realModular_le_one ν _).mpr hi.le
    rw [norm_smul, Rat.cast_inv, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le)] at hn'
    exact ((inv_mul_le_one₀ hdpos).mp hn').trans_lt hda

/-- The rational component-test construction also approximates the
Luxemburg norms of both components. The target vectors themselves need
not converge, and exact component realization remains a separate step. -/
theorem exists_seq_indicatorPart_rat_scaled_modulars_and_norms_tendsto
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set Y, ∃ ht : ∀ k, MeasurableSet (t k),
      (∀ k, p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b (t k) (ht k)).1) ∧
      (∀ r : ℚ, 0 < r →
        Tendsto (fun k => q.realModular ν
          ((r : ℝ) • Exponent.Space.indicatorPart q b (t k) (ht k))) atTop
          (𝓝 (p.realModular μ ((r : ℝ) • Exponent.Space.indicatorPart p a s hs))) ∧
        Tendsto (fun k => q.realModular ν
          ((r : ℝ) • Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl)) atTop
          (𝓝 (p.realModular μ ((r : ℝ) • Exponent.Space.indicatorPart p a sᶜ hs.compl)))) ∧
      Tendsto (fun k => ‖Exponent.Space.indicatorPart q b (t k) (ht k)‖) atTop
        (𝓝 ‖Exponent.Space.indicatorPart p a s hs‖) ∧
      Tendsto (fun k => ‖Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl‖) atTop
        (𝓝 ‖Exponent.Space.indicatorPart p a sᶜ hs.compl‖) := by
  obtain ⟨t, ht, hmass, htest⟩ := exists_seq_indicatorPart_rat_scaled_modulars_tendsto
    hν a b hlaw hs
  exact ⟨t, ht, hmass, htest,
    tendsto_norm_of_rat_scaled_modulars_tendsto (fun r hr => (htest r hr).1),
    tendsto_norm_of_rat_scaled_modulars_tendsto (fun r hr => (htest r hr).2)⟩

end ConditionalKernelsNondividing
