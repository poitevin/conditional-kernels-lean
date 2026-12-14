import ConditionalKernelsNondividing.ModularComponentApproximation
import Mathlib.Data.Rat.Denumerable

/-!
One sequence of target decompositions matches countably many scaled
modular tests of a source decomposition in the limit. Each stage matches
the unscaled component modular exactly. This is approximate analytic
realization, not exact component realization in a saturated model.
-/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology

private theorem tendsto_of_tail_abs_error_lt_inv_succ
    {u : ℕ → ℝ} {v : ℝ} (i : ℕ)
    (h : ∀ k, i ≤ k → |v - u k| < 1 / ((k : ℝ) + 1)) :
    Tendsto u atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop i] with k hk
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (h k hk).le

/-- A single sequence of target components and their complements
approximates every test in a prescribed countable positive-scale family.
The source and target exponent bounds may differ, and the base measures
need not be finite or strictly localizable. -/
theorem exists_seq_indicatorPart_scaled_modulars_tendsto
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set Y, ∃ ht : ∀ k, MeasurableSet (t k),
      (∀ k, p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b (t k) (ht k)).1) ∧
      ∀ i,
        Tendsto (fun k =>
          (q.modular ν (c i • Exponent.Space.indicatorPart q b (t k) (ht k)).1).toReal)
          atTop (𝓝 (p.modular μ (c i • Exponent.Space.indicatorPart p a s hs).1).toReal) ∧
        Tendsto (fun k =>
          (q.modular ν (c i • Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl).1).toReal)
          atTop
          (𝓝 (p.modular μ (c i • Exponent.Space.indicatorPart p a sᶜ hs.compl).1).toReal) := by
  classical
  have hex (k : ℕ) := exists_indicatorPart_matching_finite_scaled_modulars_and_compl
    hν a b hlaw (fun i : Fin (k + 1) => c i) (fun i => hc i) hs
    (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  choose t ht hmass htest using hex
  refine ⟨t, ht, hmass, fun i => ⟨?_, ?_⟩⟩
  · apply tendsto_of_tail_abs_error_lt_inv_succ i
    intro k hk
    exact (htest k ⟨i, Nat.lt_succ_of_le hk⟩).1
  · apply tendsto_of_tail_abs_error_lt_inv_succ i
    intro k hk
    exact (htest k ⟨i, Nat.lt_succ_of_le hk⟩).2

/-- In particular, one sequence approximates all positive rational
scaled modulars of both components. These are the countably many tests
that determine their weighted exponent laws. -/
theorem exists_seq_indicatorPart_rat_scaled_modulars_tendsto
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set Y, ∃ ht : ∀ k, MeasurableSet (t k),
      (∀ k, p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b (t k) (ht k)).1) ∧
      ∀ r : ℚ, 0 < r →
        Tendsto (fun k =>
          (q.modular ν ((r : ℝ) • Exponent.Space.indicatorPart q b (t k) (ht k)).1).toReal)
          atTop (𝓝 (p.modular μ ((r : ℝ) • Exponent.Space.indicatorPart p a s hs).1).toReal) ∧
        Tendsto (fun k =>
          (q.modular ν ((r : ℝ) • Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl).1).toReal)
          atTop
          (𝓝 (p.modular μ ((r : ℝ) • Exponent.Space.indicatorPart p a sᶜ hs.compl).1).toReal) := by
  classical
  let c (i : ℕ) : ℝ :=
    if 0 < Denumerable.ofNat ℚ i then (Denumerable.ofNat ℚ i : ℝ) else 1
  have hc (i : ℕ) : 0 < c i := by
    dsimp [c]
    split_ifs with h
    · exact_mod_cast h
    · exact zero_lt_one
  obtain ⟨t, ht, hmass, htest⟩ := exists_seq_indicatorPart_scaled_modulars_tendsto
    hν a b hlaw c hc hs
  refine ⟨t, ht, hmass, fun r hr => ?_⟩
  have hcr : c ((Denumerable.eqv ℚ) r) = (r : ℝ) := by
    dsimp [c, Denumerable.eqv]
    rw [Denumerable.ofNat_encode, if_pos hr]
  simpa only [hcr] using htest ((Denumerable.eqv ℚ) r)

end ConditionalKernelsNondividing
