import ConditionalKernelsNondividing.ModularNormConvergence

/-!
Rational modular-test convergence passes to rational linear combinations
of finite disjoint families, and hence to their Luxemburg norms. These
are analytic comparison results without QE or stability assumptions.
-/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal Topology BigOperators

/-- Positive rational modular tests also control signed and zero
rational scales, because the modular is even and vanishes at zero. -/
theorem tendsto_realModular_rat_smul_of_pos
    {Ω Y κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {f : p.Space μ} {g : κ → q.Space ν} {l : Filter κ}
    (h : ∀ r : ℚ, 0 < r →
      Tendsto (fun k => q.realModular ν ((r : ℝ) • g k)) l
        (𝓝 (p.realModular μ ((r : ℝ) • f)))) (r : ℚ) :
    Tendsto (fun k => q.realModular ν ((r : ℝ) • g k)) l
      (𝓝 (p.realModular μ ((r : ℝ) • f))) := by
  by_cases hr : r = 0
  · subst r
    simpa [Exponent.realModular, p.modular_zero μ, q.modular_zero ν] using
      (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : κ => (0 : ℝ)) l (𝓝 0))
  have hfun : (fun k => q.realModular ν ((r : ℝ) • g k)) =
      fun k => q.realModular ν (((|r| : ℚ) : ℝ) • g k) := by
    funext k
    rw [Rat.cast_abs]
    exact q.realModular_smul_abs ν (g k) (r : ℝ)
  rw [hfun, p.realModular_smul_abs μ f (r : ℝ), ← Rat.cast_abs]
  exact h |r| (abs_pos.mpr hr)

/-- Coordinatewise rational modular-test convergence passes to every
rational linear combination of a finite pairwise-disjoint family. -/
theorem tendsto_realModular_rat_combination_of_disjoint
    {Ω Y ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype ι]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {f : ι → p.Space μ} {g : κ → ι → q.Space ν} {l : Filter κ}
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : ∀ k, Pairwise fun i j => |g k i| ⊓ |g k j| = 0)
    (h : ∀ j, ∀ r : ℚ, 0 < r →
      Tendsto (fun k => q.realModular ν ((r : ℝ) • g k j)) l
        (𝓝 (p.realModular μ ((r : ℝ) • f j)))) (c : ι → ℚ) :
    Tendsto (fun k => q.realModular ν (∑ j, (c j : ℝ) • g k j)) l
      (𝓝 (p.realModular μ (∑ j, (c j : ℝ) • f j))) := by
  classical
  have htarget (k : κ) : q.realModular ν (∑ j, (c j : ℝ) • g k j) =
      ∑ j, q.realModular ν ((c j : ℝ) • g k j) := by
    exact q.realModular_finset_smul_sum_of_pairwise ν (g k) (fun j => (c j : ℝ))
      (hg k) Finset.univ
  have hsource : p.realModular μ (∑ j, (c j : ℝ) • f j) =
      ∑ j, p.realModular μ ((c j : ℝ) • f j) := by
    exact p.realModular_finset_smul_sum_of_pairwise μ f (fun j => (c j : ℝ)) hf Finset.univ
  simp_rw [htarget, hsource]
  exact tendsto_finset_sum Finset.univ fun j _ =>
    tendsto_realModular_rat_smul_of_pos (h j) (c j)

/-- The norms of all rational combinations converge as well; apply the
norm criterion to each rationally rescaled combination. -/
theorem tendsto_norm_rat_combination_of_disjoint
    {Ω Y ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype ι]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {f : ι → p.Space μ} {g : κ → ι → q.Space ν} {l : Filter κ}
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : ∀ k, Pairwise fun i j => |g k i| ⊓ |g k j| = 0)
    (h : ∀ j, ∀ r : ℚ, 0 < r →
      Tendsto (fun k => q.realModular ν ((r : ℝ) • g k j)) l
        (𝓝 (p.realModular μ ((r : ℝ) • f j)))) (c : ι → ℚ) :
    Tendsto (fun k => ‖∑ j, (c j : ℝ) • g k j‖) l
      (𝓝 ‖∑ j, (c j : ℝ) • f j‖) := by
  apply tendsto_norm_of_rat_scaled_modulars_tendsto
  intro r _
  have htest := tendsto_realModular_rat_combination_of_disjoint hf hg h (fun j => r * c j)
  simpa only [Rat.cast_mul, mul_smul, Finset.smul_sum] using htest

/-- Complementary indicator parts are disjoint, including for signed
vectors. This lifts the existing a.e.-function identity to the space. -/
theorem indicatorPart_abs_inf_abs_compl_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    (f : p.Space μ) (s : Set Ω) (hs : MeasurableSet s) :
    |Exponent.Space.indicatorPart p f s hs| ⊓
      |Exponent.Space.indicatorPart p f sᶜ hs.compl| = 0 := by
  apply Subtype.ext
  exact aeIndicator_abs_inf_abs_compl s hs f.1

private theorem pairwise_abs_inf_pair
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    {u v : p.Space μ} (h : |u| ⊓ |v| = 0) :
    Pairwise fun i j : Fin 2 => |![u, v] i| ⊓ |![u, v] j| = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact (inf_comm _ _).trans h
  · exact (hij rfl).elim

/-- One sequence of target decompositions approximates the modular and
norm of every rational linear combination of the source components.
The sequence is common to all combinations; the unscaled component
modular remains exact at every stage. -/
theorem exists_seq_indicatorPart_rat_combinations_tendsto
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set Y, ∃ ht : ∀ k, MeasurableSet (t k),
      (∀ k, p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b (t k) (ht k)).1) ∧
      ∀ c : Fin 2 → ℚ,
        Tendsto (fun k => q.realModular ν
          ((c 0 : ℝ) • Exponent.Space.indicatorPart q b (t k) (ht k) +
            (c 1 : ℝ) • Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl)) atTop
          (𝓝 (p.realModular μ
            ((c 0 : ℝ) • Exponent.Space.indicatorPart p a s hs +
              (c 1 : ℝ) • Exponent.Space.indicatorPart p a sᶜ hs.compl))) ∧
        Tendsto (fun k =>
          ‖(c 0 : ℝ) • Exponent.Space.indicatorPart q b (t k) (ht k) +
            (c 1 : ℝ) • Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl‖) atTop
          (𝓝 ‖(c 0 : ℝ) • Exponent.Space.indicatorPart p a s hs +
            (c 1 : ℝ) • Exponent.Space.indicatorPart p a sᶜ hs.compl‖) := by
  classical
  obtain ⟨t, ht, hmass, htest⟩ := exists_seq_indicatorPart_rat_scaled_modulars_tendsto
    hν a b hlaw hs
  let f : Fin 2 → p.Space μ :=
    ![Exponent.Space.indicatorPart p a s hs, Exponent.Space.indicatorPart p a sᶜ hs.compl]
  let g (k : ℕ) : Fin 2 → q.Space ν :=
    ![Exponent.Space.indicatorPart q b (t k) (ht k),
      Exponent.Space.indicatorPart q b (t k)ᶜ (ht k).compl]
  have hf : Pairwise fun i j => |f i| ⊓ |f j| = 0 :=
    pairwise_abs_inf_pair (indicatorPart_abs_inf_abs_compl_eq_zero a s hs)
  have hg (k : ℕ) : Pairwise fun i j => |g k i| ⊓ |g k j| = 0 :=
    pairwise_abs_inf_pair (indicatorPart_abs_inf_abs_compl_eq_zero b (t k) (ht k))
  have hcoords (j : Fin 2) (r : ℚ) (hr : 0 < r) :
      Tendsto (fun k => q.realModular ν ((r : ℝ) • g k j)) atTop
        (𝓝 (p.realModular μ ((r : ℝ) • f j))) := by
    fin_cases j
    · exact (htest r hr).1
    · exact (htest r hr).2
  refine ⟨t, ht, hmass, fun c => ⟨?_, ?_⟩⟩
  · simpa only [f, g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      tendsto_realModular_rat_combination_of_disjoint hf hg hcoords c
  · simpa only [f, g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      tendsto_norm_rat_combination_of_disjoint hf hg hcoords c

end ConditionalKernelsNondividing
