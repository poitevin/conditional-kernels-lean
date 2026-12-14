import ConditionalKernelsNondividing.DisjointFormulaConvergence

/-!
A single sequence of actual bounded anchor/component assignments
approximates the entire source quantifier-free diagram. This is the
finite-diagram input for saturated component realization, not QE itself.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open scoped ENNReal Topology

noncomputable section

/-- The anchor and one of its components as an actual two-variable
assignment in the same original ball. -/
def anchorComponentAssignment
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    {parameters : LanguageParameters} {r : BallRadius}
    (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1)
    {s : Set Ω} (hs : MeasurableSet s) :
    Assignment (L := nakanoSignature parameters) (ClosedBall (p.Space μ))
      (fun _ : Fin 2 => r) := by
  have hpart : ‖Exponent.Space.indicatorPart p a.1 s hs‖ ≤ (r : ℕ) := by
    have h := Exponent.Space.norm_indicatorPart_abs_le p a.1 s hs
    rw [abs_of_nonneg ha] at h
    exact h.trans a.2
  exact ![a, ⟨Exponent.Space.indicatorPart p a.1 s hs, hpart⟩]

/-- The assignment has rational coefficient arrays `(1,1)` and `(1,0)`
relative to the two complementary components. -/
theorem anchorComponentAssignment_eq_components
    {Ω : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
    {parameters : LanguageParameters} {r : BallRadius}
    (a : ClosedBall (p.Space μ) r) (ha : 0 ≤ a.1)
    {s : Set Ω} (hs : MeasurableSet s) (i : Fin 2) :
    (anchorComponentAssignment (parameters := parameters) a ha hs i).1 =
      ((![1, 1] i : ℚ) : ℝ) • Exponent.Space.indicatorPart p a.1 s hs +
        ((![1, 0] i : ℚ) : ℝ) • Exponent.Space.indicatorPart p a.1 sᶜ hs.compl := by
  fin_cases i
  · simpa [anchorComponentAssignment] using
      (Exponent.Space.indicatorPart_add_compl p a.1 s hs).symm
  · simp [anchorComponentAssignment]

/-- In an atomless equal-law target, one sequence of actual component
assignments approximates every quantifier-free formula of the source
anchor/component pair. The original ball, syntax, and normalized atoms
are used; no QE, stability, homogeneity or saturation is assumed. -/
theorem exists_seq_anchorComponent_quantifierFree_tendsto
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    {parameters : LanguageParameters} {r : BallRadius}
    (hp : parameters.Compatible p) (hq : parameters.Compatible q)
    (hν : IsAtomlessMeasure ν)
    (a : ClosedBall (p.Space μ) r) (b : ClosedBall (q.Space ν) r)
    (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hlaw : (p.modularMeasure μ a.1 : Measure Ω).map p =
      (q.modularMeasure ν b.1 : Measure Y).map q)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∃ t : ℕ → Set Y, ∃ ht : ∀ k, MeasurableSet (t k),
      (∀ k, p.modular μ (Exponent.Space.indicatorPart p a.1 s hs).1 =
        q.modular ν (Exponent.Space.indicatorPart q b.1 (t k) (ht k)).1) ∧
      ∀ φ : Formula (nakanoSignature parameters) (fun _ : Fin 2 => r),
        φ.IsQuantifierFree →
        Tendsto (fun k => φ.realize
          (standardNakanoStructure parameters q ν hq).toPrestructure
          (anchorComponentAssignment b hb (ht k))) atTop
          (𝓝 (φ.realize (standardNakanoStructure parameters p μ hp).toPrestructure
            (anchorComponentAssignment a ha hs))) := by
  obtain ⟨t, ht, hmass, hcomb⟩ := exists_seq_indicatorPart_rat_combinations_tendsto
    hν a.1 b.1 hlaw hs
  refine ⟨t, ht, hmass, fun φ hφ => ?_⟩
  apply tendsto_quantifierFree_of_disjoint_rat_assignments hp hq
    (anchorComponentAssignment a ha hs)
    (fun k => anchorComponentAssignment b hb (ht k))
    (Exponent.Space.indicatorPart p a.1 s hs)
    (Exponent.Space.indicatorPart p a.1 sᶜ hs.compl)
    (fun k => Exponent.Space.indicatorPart q b.1 (t k) (ht k))
    (fun k => Exponent.Space.indicatorPart q b.1 (t k)ᶜ (ht k).compl)
    (show 0 ≤ Exponent.Space.indicatorPart p a.1 s hs from
      Exponent.Space.indicatorPart_nonneg p ha s hs)
    (show 0 ≤ Exponent.Space.indicatorPart p a.1 sᶜ hs.compl from
      Exponent.Space.indicatorPart_nonneg p ha sᶜ hs.compl)
    (indicatorPart_abs_inf_abs_compl_eq_zero a.1 s hs)
    (fun k => Exponent.Space.indicatorPart_nonneg q hb (t k) (ht k))
    (fun k => Exponent.Space.indicatorPart_nonneg q hb (t k)ᶜ (ht k).compl)
    (fun k => indicatorPart_abs_inf_abs_compl_eq_zero b.1 (t k) (ht k))
    ![1, 1] ![1, 0]
    (anchorComponentAssignment_eq_components a ha hs)
    (fun k => anchorComponentAssignment_eq_components b hb (ht k)) ?_ hφ
  intro c d
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using (hcomb ![c, d]).1

end
end ConditionalKernelsNondividing
