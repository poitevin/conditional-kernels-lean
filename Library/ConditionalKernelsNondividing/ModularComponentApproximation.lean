import ConditionalKernelsNondividing.ModularComponentMatching
import Mathlib.MeasureTheory.Function.Floor

/-!
Simultaneous approximation of finitely many component tests in an atomless
equal-law target. Quantizing the test values reduces the problem to the
countable-cell matching theorem. This is an analytic step toward component
extension; no QE, stability or conditional atomlessness is assumed.
-/

namespace ConditionalKernelsNondividing

open Filter MeasureTheory Nakano.Analysis Set
open scoped ENNReal

private theorem abs_integral_sub_integral_le_of_uniform_error
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {f g : Ω → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    {δ : ℝ} (h : ∀ ω, |f ω - g ω| ≤ δ) :
    |(∫ ω, f ω ∂ρ) - ∫ ω, g ω ∂ρ| ≤ δ * ρ.real univ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall h)

/-- An atomless equal-law target can approximate all the restricted
integrals of a finite family of integrable measurable tests at once.
There is no regularity assumption on the observable space or its fibers.
The bound is twice the quantization mesh times the restricted mass. -/
theorem exists_measurable_restrict_integrals_approx
    {Ω Y B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace B]
    {ρ : Measure Ω} {σ : Measure Y} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hσ : IsAtomlessMeasure σ) {X : Ω → B} {Z : Y → B}
    (hX : Measurable X) (hZ : Measurable Z) (hlaw : ρ.map X = σ.map Z)
    {n : ℕ} (f : Fin n → B → ℝ) (hf : ∀ i, Measurable (f i))
    (hρ : ∀ i, Integrable (f i ∘ X) ρ) (hσf : ∀ i, Integrable (f i ∘ Z) σ)
    (s : Set Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Set Y, MeasurableSet t ∧ σ t = ρ s ∧ ∀ i,
      |(∫ ω in s, f i (X ω) ∂ρ) - ∫ y in t, f i (Z y) ∂σ| ≤
        2 * δ * ρ.real s := by
  classical
  let cell (x : B) (i : Fin n) : ℤ := ⌊f i x / δ⌋
  have hcell : Measurable cell := measurable_pi_lambda _ fun i => ((hf i).div_const δ).floor
  have hcoarse : ρ.map (cell ∘ X) = σ.map (cell ∘ Z) := by
    rw [← Measure.map_map hcell hX, ← Measure.map_map hcell hZ, hlaw]
  obtain ⟨t, ht, hmatch⟩ := exists_measurable_restrict_map_eq_of_countable hσ
    (hcell.comp hX) (hcell.comp hZ) hcoarse s
  have hmass : σ t = ρ s := by
    have h := congrArg (fun η : Measure (Fin n → ℤ) => η univ) hmatch
    simpa only [Measure.map_apply (hcell.comp hX) MeasurableSet.univ,
      Measure.map_apply (hcell.comp hZ) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ] using h.symm
  refine ⟨t, ht, hmass, fun i => ?_⟩
  let g (c : Fin n → ℤ) : ℝ := (c i : ℝ) * δ
  have hg : Measurable g := (measurable_of_countable (fun c : Fin n → ℤ => (c i : ℝ))).mul_const δ
  have herr (x : B) : |f i x - g (cell x)| ≤ δ := by
    dsimp [g, cell]
    rw [abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hδ)]
    exact (Int.sub_floor_div_mul_lt _ hδ).le
  have hnorm (x : B) : |g (cell x)| ≤ |f i x| + δ := by
    calc
      |g (cell x)| ≤ |f i x| + |f i x - g (cell x)| := by
        calc
          |g (cell x)| = |f i x + (g (cell x) - f i x)| := by congr 1; ring
          _ ≤ |f i x| + |g (cell x) - f i x| := abs_add_le _ _
          _ = |f i x| + |f i x - g (cell x)| := by rw [abs_sub_comm]
      _ ≤ |f i x| + δ := add_le_add_right (herr x) _
  have hgρ : Integrable (g ∘ cell ∘ X) ρ :=
    ((hρ i).norm.add (integrable_const δ)).mono'
      (hg.comp (hcell.comp hX)).aestronglyMeasurable
      (Eventually.of_forall fun ω => hnorm (X ω))
  have hgσ : Integrable (g ∘ cell ∘ Z) σ :=
    ((hσf i).norm.add (integrable_const δ)).mono'
      (hg.comp (hcell.comp hZ)).aestronglyMeasurable
      (Eventually.of_forall fun y => hnorm (Z y))
  have heq : (∫ ω in s, g (cell (X ω)) ∂ρ) = ∫ y in t, g (cell (Z y)) ∂σ := by
    calc
      _ = ∫ c, g c ∂((ρ.restrict s).map (cell ∘ X)) :=
        (integral_map (μ := ρ.restrict s) (hcell.comp hX).aemeasurable
          hg.aestronglyMeasurable).symm
      _ = ∫ c, g c ∂((σ.restrict t).map (cell ∘ Z)) := by rw [hmatch]
      _ = _ := integral_map (μ := σ.restrict t) (hcell.comp hZ).aemeasurable
        hg.aestronglyMeasurable
  have hleft := abs_integral_sub_integral_le_of_uniform_error (ρ := ρ.restrict s)
    (hρ i).restrict hgρ.restrict
    (fun ω => herr (X ω))
  have hright := abs_integral_sub_integral_le_of_uniform_error (ρ := σ.restrict t)
    (hσf i).restrict hgσ.restrict
    (fun y => herr (Z y))
  have hmassReal : (σ.restrict t).real univ = ρ.real s := by
    simp only [measureReal_def, Measure.restrict_apply_univ, hmass]
  rw [hmassReal] at hright
  simp only [measureReal_def, Measure.restrict_apply_univ] at hleft
  calc
    |(∫ ω in s, f i (X ω) ∂ρ) - ∫ y in t, f i (Z y) ∂σ| ≤
        |(∫ ω in s, f i (X ω) ∂ρ) - ∫ ω in s, g (cell (X ω)) ∂ρ| +
        |(∫ ω in s, g (cell (X ω)) ∂ρ) - ∫ y in t, f i (Z y) ∂σ| :=
      abs_sub_le _ _ _
    _ ≤ δ * ρ.real s + δ * ρ.real s := by
      apply add_le_add hleft
      rw [heq, abs_sub_comm]
      exact hright
    _ = 2 * δ * ρ.real s := by ring

/-- The finite restricted tests can be approximated to any prescribed
absolute accuracy, while the mass is matched exactly. -/
theorem exists_measurable_restrict_integrals_close
    {Ω Y B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace B]
    {ρ : Measure Ω} {σ : Measure Y} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hσ : IsAtomlessMeasure σ) {X : Ω → B} {Z : Y → B}
    (hX : Measurable X) (hZ : Measurable Z) (hlaw : ρ.map X = σ.map Z)
    {n : ℕ} (f : Fin n → B → ℝ) (hf : ∀ i, Measurable (f i))
    (hρ : ∀ i, Integrable (f i ∘ X) ρ) (hσf : ∀ i, Integrable (f i ∘ Z) σ)
    (s : Set Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set Y, MeasurableSet t ∧ σ t = ρ s ∧ ∀ i,
      |(∫ ω in s, f i (X ω) ∂ρ) - ∫ y in t, f i (Z y) ∂σ| < ε := by
  let δ := ε / (2 * ρ.real s + 1)
  have hden : 0 < 2 * ρ.real s + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hmul : δ * (2 * ρ.real s + 1) = ε := div_mul_cancel₀ ε hden.ne'
  have hbound : 2 * δ * ρ.real s < ε := by nlinarith
  obtain ⟨t, ht, hmass, htest⟩ := exists_measurable_restrict_integrals_approx
    hσ hX hZ hlaw f hf hρ hσf s hδ
  exact ⟨t, ht, hmass, fun i => (htest i).trans_lt hbound⟩

private theorem integrable_exp_mul_exponent
    {Ω : Type*} [MeasurableSpace Ω] (p : Exponent Ω)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (t : ℝ) :
    Integrable (fun ω => Real.exp (t * p ω)) ρ := by
  refine (integrable_const (Real.exp (|t| * p.upper))).mono'
    (p.measurable_toFun.const_mul t).exp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    t * p ω ≤ |t * p ω| := le_abs_self _
    _ = |t| * p ω := by rw [abs_mul, abs_of_nonneg (p.nonneg ω)]
    _ ≤ |t| * p.upper := mul_le_mul_of_nonneg_left (p.le_upper ω) (abs_nonneg t)

/-- Equal full observable laws make the complementary restriction error
exactly the same as the original restriction error. -/
theorem abs_restrict_integral_compl_sub_eq
    {Ω Y B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace B]
    {ρ : Measure Ω} {σ : Measure Y} {X : Ω → B} {Z : Y → B}
    (hX : Measurable X) (hZ : Measurable Z) (hlaw : ρ.map X = σ.map Z)
    (f : B → ℝ) (hf : Measurable f)
    (hρ : Integrable (f ∘ X) ρ) (hσ : Integrable (f ∘ Z) σ)
    {s : Set Ω} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    |(∫ ω in sᶜ, f (X ω) ∂ρ) - ∫ y in tᶜ, f (Z y) ∂σ| =
      |(∫ ω in s, f (X ω) ∂ρ) - ∫ y in t, f (Z y) ∂σ| := by
  have htotal : (∫ ω, f (X ω) ∂ρ) = ∫ y, f (Z y) ∂σ := by
    rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hZ.aemeasurable hf.aestronglyMeasurable, hlaw]
  rw [setIntegral_compl (f := fun ω => f (X ω)) hs hρ,
    setIntegral_compl (f := fun y => f (Z y)) ht hσ, htotal]
  have hdiff (u v w : ℝ) : (u - v) - (u - w) = -(v - w) := by ring
  rw [hdiff, abs_neg]

/-- The two complementary components have identical scaled-modular
errors. No atomlessness assumption is needed for this identity. -/
theorem abs_indicatorPart_compl_scaled_modular_sub_eq
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {s : Set Ω} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {c : ℝ} (hc : 0 < c) :
    |(p.modular μ (c • Exponent.Space.indicatorPart p a sᶜ hs.compl).1).toReal -
        (q.modular ν (c • Exponent.Space.indicatorPart q b tᶜ ht.compl).1).toReal| =
      |(p.modular μ (c • Exponent.Space.indicatorPart p a s hs).1).toReal -
        (q.modular ν (c • Exponent.Space.indicatorPart q b t ht).1).toReal| := by
  have h := abs_restrict_integral_compl_sub_eq p.measurable_toFun q.measurable_toFun
    hlaw (fun r => Real.exp (Real.log c * r)) (measurable_id.const_mul _).exp
    (integrable_exp_mul_exponent p _ (Real.log c))
    (integrable_exp_mul_exponent q _ (Real.log c)) hs ht
  rw [← modularMeasure_indicatorPart a hs.compl, ← modularMeasure_indicatorPart b ht.compl,
    ← modularMeasure_indicatorPart a hs, ← modularMeasure_indicatorPart b ht,
    p.integral_exp_mul_modularMeasure, q.integral_exp_mul_modularMeasure,
    p.integral_exp_mul_modularMeasure, q.integral_exp_mul_modularMeasure,
    Real.exp_log hc] at h
  exact h

/-- Exact matching of a component's modular also matches its
complement, provided the full weighted exponent laws agree. -/
theorem indicatorPart_compl_modular_eq_of_modular_eq
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {s : Set Ω} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hmass : p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
      q.modular ν (Exponent.Space.indicatorPart q b t ht).1) :
    p.modular μ (Exponent.Space.indicatorPart p a sᶜ hs.compl).1 =
      q.modular ν (Exponent.Space.indicatorPart q b tᶜ ht.compl).1 := by
  have h := abs_indicatorPart_compl_scaled_modular_sub_eq a b hlaw hs ht zero_lt_one
  simp only [one_smul, hmass, sub_self, abs_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff'
    (Exponent.Space.indicatorPart p a sᶜ hs.compl).property.ne
    (Exponent.Space.indicatorPart q b tᶜ ht.compl).property.ne).mp
      (sub_eq_zero.mp (abs_eq_zero.mp h))

/-- Every component of a vector can be matched in an atomless equal-law
target to arbitrary accuracy on any finite list of positive scaled
modulars. Its unscaled modular is matched exactly. This supplies finite
approximate component data without assuming QE, stability, or atomless
conditional exponent fibers. The base measures may be infinite. -/
theorem exists_indicatorPart_matching_finite_scaled_modulars
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    {s : Set Ω} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set Y, ∃ ht : MeasurableSet t,
      p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b t ht).1 ∧
      ∀ i, |(p.modular μ (c i • Exponent.Space.indicatorPart p a s hs).1).toReal -
        (q.modular ν (c i • Exponent.Space.indicatorPart q b t ht).1).toReal| < ε := by
  have htarget : IsAtomlessMeasure (q.modularMeasure ν b : Measure Y) :=
    Axioms2.withDensity_atomless_of_lintegral_ne_top hν
      (variablePower_measurable q.measurable_toFun b.1.measurable q.one_le) b.property.ne
  obtain ⟨t, ht, hmass, htest⟩ := exists_measurable_restrict_integrals_close htarget
    p.measurable_toFun q.measurable_toFun hlaw
    (fun i r => Real.exp (Real.log (c i) * r))
    (fun i => (measurable_id.const_mul _).exp)
    (fun i => integrable_exp_mul_exponent p _ (Real.log (c i)))
    (fun i => integrable_exp_mul_exponent q _ (Real.log (c i))) s hε
  refine ⟨t, ht, ?_, fun i => ?_⟩
  · rw [← p.modularMeasure_univ μ (Exponent.Space.indicatorPart p a s hs),
      ← q.modularMeasure_univ ν (Exponent.Space.indicatorPart q b t ht),
      modularMeasure_indicatorPart, modularMeasure_indicatorPart,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact hmass.symm
  · have h := htest i
    rw [← modularMeasure_indicatorPart a hs, ← modularMeasure_indicatorPart b ht,
      p.integral_exp_mul_modularMeasure, q.integral_exp_mul_modularMeasure,
      Real.exp_log (hc i)] at h
    exact h

/-- A single target decomposition approximates both source components
simultaneously on every requested positive scaled modular. -/
theorem exists_indicatorPart_matching_finite_scaled_modulars_and_compl
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (hν : IsAtomlessMeasure ν) (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    {s : Set Ω} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set Y, ∃ ht : MeasurableSet t,
      p.modular μ (Exponent.Space.indicatorPart p a s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b t ht).1 ∧
      ∀ i,
        |(p.modular μ (c i • Exponent.Space.indicatorPart p a s hs).1).toReal -
          (q.modular ν (c i • Exponent.Space.indicatorPart q b t ht).1).toReal| < ε ∧
        |(p.modular μ (c i • Exponent.Space.indicatorPart p a sᶜ hs.compl).1).toReal -
          (q.modular ν (c i • Exponent.Space.indicatorPart q b tᶜ ht.compl).1).toReal| < ε := by
  obtain ⟨t, ht, hmass, htest⟩ := exists_indicatorPart_matching_finite_scaled_modulars
    hν a b hlaw c hc hs hε
  refine ⟨t, ht, hmass, fun i => ⟨htest i, ?_⟩⟩
  rw [abs_indicatorPart_compl_scaled_modular_sub_eq a b hlaw hs ht (hc i)]
  exact htest i

end ConditionalKernelsNondividing
