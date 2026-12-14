import ConditionalKernelsNondividing.FormulaMetricQuotient

/-! The unordered-pair imaginary of a bounded real sort. -/

namespace ContinuousLogic.UnorderedPairImaginary

open scoped NNReal

noncomputable section

universe u v w x

variable {L : Signature.{u, v, w}}

abbrev pairContext (s : L.SortType) : Context L 2 := fun _ => s

variable (M : Prestructure.{u, v, w, x} L) (s : L.SortType)

/-- Exchange the two coordinates of a real pair. -/
def swap (a : M.Assignment (pairContext s)) : M.Assignment (pairContext s) :=
  fun i => a i.rev

@[simp]
theorem swap_swap (a : M.Assignment (pairContext s)) : swap M s (swap M s a) = a := by
  funext i
  change a i.rev.rev = a i
  rw [Fin.rev_rev]

private abbrev d (a b : M.Carrier s) : ℝ := normalizedDistance M s a b

private theorem d_nonneg (a b : M.Carrier s) : 0 ≤ d M s a b :=
  (normalizedDistance M s a b).2.1

private theorem d_self (a : M.Carrier s) : d M s a a = 0 := by
  simp [normalizedDistance_coe]

private theorem d_comm (a b : M.Carrier s) : d M s a b = d M s b a := by
  simp only [d, normalizedDistance_coe, nndist_comm]

private theorem d_triangle (a b c : M.Carrier s) :
    d M s a c ≤ d M s a b + d M s b c := by
  simp only [d, normalizedDistance_coe, NNReal.coe_div, coe_nndist]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle a b c) (NNReal.coe_nonneg _)

/-- The maximum of the two normalized distances in an ordered matching. -/
def orderedDistance (a b : M.Assignment (pairContext s)) : ℝ :=
  max (d M s (a 0) (b 0)) (d M s (a 1) (b 1))

private theorem orderedDistance_nonneg (a b : M.Assignment (pairContext s)) :
    0 ≤ orderedDistance M s a b :=
  (d_nonneg M s _ _).trans (le_max_left _ _)

private theorem orderedDistance_self (a : M.Assignment (pairContext s)) :
    orderedDistance M s a a = 0 := by
  simp only [orderedDistance, d_self, max_self]

private theorem orderedDistance_comm (a b : M.Assignment (pairContext s)) :
    orderedDistance M s a b = orderedDistance M s b a := by
  unfold orderedDistance
  rw [d_comm M s (a 0) (b 0), d_comm M s (a 1) (b 1)]

private theorem orderedDistance_triangle (a b c : M.Assignment (pairContext s)) :
    orderedDistance M s a c ≤ orderedDistance M s a b + orderedDistance M s b c := by
  apply max_le
  · exact (d_triangle M s _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (d_triangle M s _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem orderedDistance_swap_both (a b : M.Assignment (pairContext s)) :
    orderedDistance M s (swap M s a) (swap M s b) = orderedDistance M s a b :=
  max_comm _ _

private theorem orderedDistance_swap_right (a b : M.Assignment (pairContext s)) :
    orderedDistance M s a (swap M s b) = orderedDistance M s (swap M s a) b := by
  rw [← orderedDistance_swap_both M s (swap M s a) b, swap_swap]

/-- The distance between unordered pairs is the smaller matching cost. -/
def pairDistance (a b : M.Assignment (pairContext s)) : ℝ :=
  min (orderedDistance M s a b) (orderedDistance M s a (swap M s b))

theorem pairDistance_self (a : M.Assignment (pairContext s)) : pairDistance M s a a = 0 := by
  rw [pairDistance, orderedDistance_self, min_eq_left (orderedDistance_nonneg M s _ _)]

theorem pairDistance_comm (a b : M.Assignment (pairContext s)) :
    pairDistance M s a b = pairDistance M s b a := by
  unfold pairDistance
  rw [orderedDistance_comm M s a b, orderedDistance_swap_right M s a b,
    orderedDistance_comm M s (swap M s a) b]

@[simp]
theorem pairDistance_swap_left (a b : M.Assignment (pairContext s)) :
    pairDistance M s (swap M s a) b = pairDistance M s a b := by
  unfold pairDistance
  rw [← orderedDistance_swap_right M s a b, orderedDistance_swap_both M s a b, min_comm]

private theorem pairDistance_le_ordered_add (a b c : M.Assignment (pairContext s)) :
    pairDistance M s a c ≤ orderedDistance M s a b + pairDistance M s b c := by
  simp only [pairDistance]
  rcases le_total (orderedDistance M s b c) (orderedDistance M s b (swap M s c)) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (orderedDistance_triangle M s a b c)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (orderedDistance_triangle M s a b (swap M s c))

theorem pairDistance_triangle (a b c : M.Assignment (pairContext s)) :
    pairDistance M s a c ≤ pairDistance M s a b + pairDistance M s b c := by
  rcases le_total (orderedDistance M s a b) (orderedDistance M s a (swap M s b)) with h | h
  · exact (pairDistance_le_ordered_add M s a b c).trans_eq
      (congrArg (· + pairDistance M s b c) (min_eq_left h).symm)
  · have htriangle := pairDistance_le_ordered_add M s a (swap M s b) c
    rw [pairDistance_swap_left] at htriangle
    exact htriangle.trans_eq (congrArg (· + pairDistance M s b c) (min_eq_right h).symm)

private def distanceAtom (i j : Fin 2) : Formula L (Context.double (pairContext s)) :=
  .distance
    (.variable (Context.leftDoubleRenaming (.ofIndex i)))
    (.variable (Context.rightDoubleRenaming (.ofIndex j)))

private theorem realize_distanceAtom (i j : Fin 2) (a b : M.Assignment (pairContext s)) :
    (distanceAtom s i j).realize M (Context.doubleAssignment M (pairContext s) a b) =
      normalizedDistance M s (a i) (b j) := by
  simp only [distanceAtom, Formula.realize, Term.realize_variable]
  exact congrArg₂ (normalizedDistance M s)
    (Context.leftDoubleRenaming_lookup_doubleAssignment M (pairContext s) a b (.ofIndex i))
    (Context.rightDoubleRenaming_lookup_doubleAssignment M (pairContext s) a b (.ofIndex j))

/-- A parameter-free formula taking the minimum cost of the two matchings. -/
def distanceFormula : Formula L (Context.double (pairContext s)) :=
  .connective Connective.binaryMin
    ![.connective Connective.binaryMax ![distanceAtom s 0 0, distanceAtom s 1 1],
      .connective Connective.binaryMax ![distanceAtom s 0 1, distanceAtom s 1 0]]

/-- Treat the first pair in the distance formula as its parameter. -/
def distancePredicate : ParameterizedFormula L (Context.Variable (pairContext s)) (pairContext s) :=
  FormulaMetricQuotient.ofBinaryFormula (distanceFormula s)

theorem distanceValue_distancePredicate (a b : M.Assignment (pairContext s)) :
    (FormulaMetricQuotient.distanceValue M (distancePredicate s) a b : ℝ) =
      pairDistance M s a b := by
  rw [FormulaMetricQuotient.distanceValue, distancePredicate, FormulaMetricQuotient.value_ofBinaryFormula]
  simp only [distanceFormula, Formula.realize, Connective.binaryMin, Connective.binaryMax,
    Connective.ofContinuous, realize_distanceAtom, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem isPseudometric : FormulaMetricQuotient.IsPseudometric M (distancePredicate s) where
  zero a := by rw [distanceValue_distancePredicate, pairDistance_self]
  symm a b := by rw [distanceValue_distancePredicate, distanceValue_distancePredicate, pairDistance_comm]
  triangle a b c := by
    simp only [distanceValue_distancePredicate]
    exact pairDistance_triangle M s a b c

/-- The parameter in the unordered-pair sort represented by a real pair. -/
def code (a : M.Assignment (pairContext s)) :
    PredicateCanonicalParameterSpace (fun _ : ℕ => distancePredicate s) M :=
  (isPseudometric M s).parameterCode a

theorem dist_code (a b : M.Assignment (pairContext s)) :
    dist (code M s a) (code M s b) = pairDistance M s a b := by
  rw [code, code, (isPseudometric M s).dist_parameterCode]
  exact distanceValue_distancePredicate M s a b

/-- The completed unordered-pair quotient is the parameter sort of its distance formula. -/
def completedQuotientEquiv :
    (isPseudometric M s).CompletedQuotient ≃ᵢ
      PredicateCanonicalParameterSpace (fun _ : ℕ => distancePredicate s) M :=
  (isPseudometric M s).completedQuotientEquiv

variable (A : Structure.{u, v, w, x} L)

private theorem eq_of_d_eq_zero (a b : A.Carrier s)
    (h : d A.toPrestructure s a b = 0) : a = b := by
  apply A.eq_of_nndist_eq_zero
  have hvalue : normalizedDistance A.toPrestructure s a b =
      normalizedDistance A.toPrestructure s b b := by
    apply Subtype.ext
    exact h.trans (d_self A.toPrestructure s b).symm
  simpa only [nndist_self] using
    (normalizedDistance_eq_iff_nndist_eq A.toPrestructure A.toPrestructure s a b b b).mp hvalue

private theorem orderedDistance_eq_zero_iff (a b : A.Assignment (pairContext s)) :
    orderedDistance A.toPrestructure s a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hzero (i : Fin 2) : d A.toPrestructure s (a i) (b i) = 0 := by
      apply le_antisymm _ (d_nonneg A.toPrestructure s _ _)
      rw [← h]
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact funext fun i => eq_of_d_eq_zero s A _ _ (hzero i)
  · rintro rfl
    exact orderedDistance_self A.toPrestructure s a

/-- In a structure, two pairs have the same imaginary exactly when one is
the other or its transposition. -/
theorem code_eq_iff (a b : A.Assignment (pairContext s)) :
    code A.toPrestructure s a = code A.toPrestructure s b ↔
      a = b ∨ a = swap A.toPrestructure s b := by
  rw [← dist_eq_zero, dist_code]
  constructor
  · intro h
    rcases le_total (orderedDistance A.toPrestructure s a b)
        (orderedDistance A.toPrestructure s a (swap A.toPrestructure s b)) with hmatch | hmatch
    · rw [pairDistance, min_eq_left hmatch] at h
      exact Or.inl ((orderedDistance_eq_zero_iff s A a b).mp h)
    · rw [pairDistance, min_eq_right hmatch] at h
      exact Or.inr ((orderedDistance_eq_zero_iff s A a (swap A.toPrestructure s b)).mp h)
  · rintro (h | h)
    · rw [h, pairDistance_self]
    · rw [h, pairDistance_swap_left, pairDistance_self]

end

end ContinuousLogic.UnorderedPairImaginary
