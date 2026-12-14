import ConditionalKernelsNondividing.FiniteDisjointAssignments

/-! Complement exponent laws and positive disjoint refinements by
independently chosen component events. -/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis Set
open scoped ENNReal BigOperators

/-- Matching a full vector law and one component law also matches the
complement law. This needs no positivity or atomlessness assumption. -/
theorem indicatorPart_compl_exponentLaw_eq_of_exponentLaw_eq
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
    (a : p.Space μ) (b : q.Space ν)
    (hlaw : (p.modularMeasure μ a : Measure Ω).map p =
      (q.modularMeasure ν b : Measure Y).map q)
    {s : Set Ω} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hpart : (p.modularMeasure μ (Exponent.Space.indicatorPart p a s hs) : Measure Ω).map p =
      (q.modularMeasure ν (Exponent.Space.indicatorPart q b t ht) : Measure Y).map q) :
    (p.modularMeasure μ (Exponent.Space.indicatorPart p a sᶜ hs.compl) : Measure Ω).map p =
      (q.modularMeasure ν (Exponent.Space.indicatorPart q b tᶜ ht.compl) : Measure Y).map q := by
  apply map_modularMeasure_exponent_eq_of_pos_smul_modular_eq
  intro c hc
  have h := abs_indicatorPart_compl_scaled_modular_sub_eq a b hlaw hs ht hc
  have heq := smul_modular_eq_of_exponentLaw_eq hpart c
  rw [heq, sub_self, abs_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff'
    (c • Exponent.Space.indicatorPart p a sᶜ hs.compl : p.Space μ).property.ne
    (c • Exponent.Space.indicatorPart q b tᶜ ht.compl : q.Space ν).property.ne).mp
      (sub_eq_zero.mp (abs_eq_zero.mp h))

variable {Ω ι : Type*} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Refine every generator into its chosen component and complement. -/
noncomputable def splitDisjointFamily (f : ι → p.Space μ)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (j : ι × Fin 2) : p.Space μ :=
  ![Exponent.Space.indicatorPart p (f j.1) (s j.1) (hs j.1),
    Exponent.Space.indicatorPart p (f j.1) (s j.1)ᶜ (hs j.1).compl] j.2

/-- Recombining the two refined coordinates recovers the original
generator, including a zero generator. -/
@[simp]
theorem splitDisjointFamily_add (f : ι → p.Space μ)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (i : ι) :
    splitDisjointFamily f s hs (i, 0) + splitDisjointFamily f s hs (i, 1) = f i :=
  Exponent.Space.indicatorPart_add_compl p (f i) (s i) (hs i)

/-- An unchanged coefficient on both halves gives the original finite
linear combination. This identifies the fixed base coordinates in a
finite component extension. -/
theorem sum_splitDisjointFamily [Fintype ι] (f : ι → p.Space μ)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (c : ι → ℝ) :
    (∑ j : ι × Fin 2, c j.1 • splitDisjointFamily f s hs j) = ∑ i, c i • f i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, ← smul_add, splitDisjointFamily_add]

theorem splitDisjointFamily_nonneg (f : ι → p.Space μ) (hf : ∀ i, 0 ≤ f i)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (j : ι × Fin 2) :
    0 ≤ splitDisjointFamily f s hs j := by
  rcases j with ⟨i, k⟩
  fin_cases k
  · exact Exponent.Space.indicatorPart_nonneg p (hf i) (s i) (hs i)
  · exact Exponent.Space.indicatorPart_nonneg p (hf i) (s i)ᶜ (hs i).compl

theorem splitDisjointFamily_le (f : ι → p.Space μ) (hf : ∀ i, 0 ≤ f i)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (j : ι × Fin 2) :
    splitDisjointFamily f s hs j ≤ f j.1 := by
  rcases j with ⟨i, k⟩
  fin_cases k
  · exact Exponent.Space.indicatorPart_le p (hf i) (s i) (hs i)
  · exact Exponent.Space.indicatorPart_le p (hf i) (s i)ᶜ (hs i).compl

/-- Independent event choices preserve positive disjointness of the
entire refined family. The index family need not be finite. -/
theorem splitDisjointFamily_pairwise (f : ι → p.Space μ) (hf : ∀ i, 0 ≤ f i)
    (hpair : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) :
    Pairwise fun i j => |splitDisjointFamily f s hs i| ⊓ |splitDisjointFamily f s hs j| = 0 := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  by_cases hij : i = j
  · subst j
    fin_cases a <;> fin_cases b
    · exact (hne rfl).elim
    · exact indicatorPart_abs_inf_abs_compl_eq_zero (f i) (s i) (hs i)
    · exact (inf_comm _ _).trans
        (indicatorPart_abs_inf_abs_compl_eq_zero (f i) (s i) (hs i))
    · exact (hne rfl).elim
  · have hle (k : ι × Fin 2) : |splitDisjointFamily f s hs k| ≤ |f k.1| := by
      rw [abs_of_nonneg (splitDisjointFamily_nonneg f hf s hs k), abs_of_nonneg (hf k.1)]
      exact splitDisjointFamily_le f hf s hs k
    apply le_antisymm
    · exact (inf_le_inf (hle (i, a)) (hle (j, b))).trans_eq (hpair hij)
    · exact le_inf (abs_nonneg _) (abs_nonneg _)

/-- Matching full and selected component laws gives matching laws on
both coordinates of every refined generator. -/
theorem splitDisjointFamily_exponentLaws_eq
    {Y : Type*} [MeasurableSpace Y] {q : Exponent Y} {ν : Measure Y}
    (f : ι → p.Space μ) (g : ι → q.Space ν)
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    (t : ι → Set Y) (ht : ∀ i, MeasurableSet (t i))
    (hlaw : ∀ i, (p.modularMeasure μ (f i) : Measure Ω).map p =
      (q.modularMeasure ν (g i) : Measure Y).map q)
    (hpart : ∀ i,
      (p.modularMeasure μ (Exponent.Space.indicatorPart p (f i) (s i) (hs i)) : Measure Ω).map p =
        (q.modularMeasure ν (Exponent.Space.indicatorPart q (g i) (t i) (ht i)) : Measure Y).map q)
    (j : ι × Fin 2) :
    (p.modularMeasure μ (splitDisjointFamily f s hs j) : Measure Ω).map p =
      (q.modularMeasure ν (splitDisjointFamily g t ht j) : Measure Y).map q := by
  rcases j with ⟨i, k⟩
  fin_cases k
  · exact hpart i
  · exact indicatorPart_compl_exponentLaw_eq_of_exponentLaw_eq
      (f i) (g i) (hlaw i) (hs i) (ht i) (hpart i)

end ConditionalKernelsNondividing
