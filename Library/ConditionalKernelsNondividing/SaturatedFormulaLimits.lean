import ContinuousLogic.Types.Realization

/-!
Saturation realizes simultaneous limits of parameterized formula values.
Positive reciprocal error bounds give exact finite-fragment witnesses;
all error bounds together force the prescribed values in one realization.
-/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter
open scoped Topology

universe u v w x y z

/-- A saturated structure realizes the simultaneous limit values of any
family of formulas over a small named base. The formula family has no
cardinal bound, and the convergence filter need only be nontrivial. -/
theorem exists_formulaValues_of_isSaturated_of_tendsto
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ)
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ s, Names s → M.Carrier s)
    (hNames : Cardinal.mk (Σ s, Names s) < κ)
    {n : ℕ} {Γ : Context L n} {ι : Type y} {J : Type z}
    {l : Filter J} [NeBot l]
    (formulas : ι → ParameterizedFormula L Names Γ) (values : ι → TruthValue)
    (tuples : J → M.Assignment Γ)
    (hlim : ∀ i, Tendsto (fun j => (formulas i).value M parameter (tuples j)) l
      (𝓝 (values i))) :
    ∃ tuple : M.Assignment Γ, ∀ i, (formulas i).value M parameter tuple = values i := by
  classical
  let condition (i : ι) (k : ℕ) := ((formulas i).distanceFrom (values i)).upperReciprocal k
  let partialType : TuplePartialType L Names Γ :=
    Set.range (fun ik : ι × ℕ => condition ik.1 ik.2)
  have heventually (i : ι) (k : ℕ) :
      ∀ᶠ j in l, (condition i k).SatisfiedBy M parameter (tuples j) := by
    have hdist : Tendsto (fun j => dist ((formulas i).value M parameter (tuples j))
        (values i)) l (𝓝 0) := by
      simpa only [dist_self] using (hlim i).dist (tendsto_const_nhds (x := values i))
    filter_upwards [hdist.eventually_lt_const
      (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)] with j hj
    change (((formulas i).distanceFrom (values i)).value M parameter (tuples j) : ℝ) ≤
      ((FormulaCondition.reciprocalThreshold k : ℚ) : ℝ)
    rw [ParameterizedFormula.distanceFrom_value, TruthValue.metricDistance_coe]
    simpa [FormulaCondition.reciprocalThreshold] using hj.le
  have hfinite : partialType.FinitelySatisfiableIn M parameter := by
    intro fragment hfragment
    have heach (c) (hc : c ∈ fragment) :
        ∀ᶠ j in l, c.SatisfiedBy M parameter (tuples j) := by
      obtain ⟨⟨i, k⟩, rfl⟩ := hfragment c hc
      exact heventually i k
    have hall : ∀ᶠ j in l, ∀ c ∈ fragment, c.SatisfiedBy M parameter (tuples j) :=
      (eventually_all_finset fragment).mpr heach
    obtain ⟨j, hj⟩ := hall.exists
    exact ⟨tuples j, hj⟩
  obtain ⟨tuple, htuple⟩ := hsat Names parameter hNames n Γ partialType hfinite
  refine ⟨tuple, fun i => ?_⟩
  have hexact := ParameterizedFormula.exact_satisfiedBy_of_forall_upperReciprocal
    ((formulas i).distanceFrom (values i)) M parameter tuple
    (fun k => htuple (condition i k) ⟨(i, k), rfl⟩)
  change (FormulaCondition.exact ((formulas i).distanceFrom (values i)).formula).SatisfiedBy
    M _ at hexact
  rw [FormulaCondition.exact_satisfiedBy_iff] at hexact
  change ((formulas i).distanceFrom (values i)).value M parameter tuple = trueValue at hexact
  rw [ParameterizedFormula.distanceFrom_value, TruthValue.metricDistance_eq_trueValue_iff] at hexact
  exact hexact

/-- The real-coordinate version derives the truth-value bounds from
the analytic limits, rather than requiring those bounds as input. -/
theorem exists_formulaRealValues_of_isSaturated_of_tendsto
    {L : Signature.{u, v, w}} {M : Prestructure.{u, v, w, x} L}
    {κ : Cardinal.{max u v w x}} (hsat : IsSaturated M κ)
    {Names : L.SortType → Type (max u v w x)}
    (parameter : ∀ s, Names s → M.Carrier s)
    (hNames : Cardinal.mk (Σ s, Names s) < κ)
    {n : ℕ} {Γ : Context L n} {ι : Type y} {J : Type z}
    {l : Filter J} [NeBot l]
    (formulas : ι → ParameterizedFormula L Names Γ) (values : ι → ℝ)
    (tuples : J → M.Assignment Γ)
    (hlim : ∀ i, Tendsto (fun j => ((formulas i).value M parameter (tuples j) : ℝ)) l
      (𝓝 (values i))) :
    ∃ tuple : M.Assignment Γ, ∀ i, ((formulas i).value M parameter tuple : ℝ) = values i := by
  have hmem (i : ι) : values i ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hlim i) (Eventually.of_forall fun j =>
      ((formulas i).value M parameter (tuples j)).property)
  let bounded (i : ι) : TruthValue := ⟨values i, hmem i⟩
  have hbounded (i : ι) : Tendsto (fun j => (formulas i).value M parameter (tuples j)) l
      (𝓝 (bounded i)) := tendsto_subtype_rng.mpr (hlim i)
  obtain ⟨tuple, htuple⟩ := exists_formulaValues_of_isSaturated_of_tendsto
    hsat parameter hNames formulas bounded tuples hbounded
  exact ⟨tuple, fun i => congrArg (fun x : TruthValue => (x : ℝ)) (htuple i)⟩

end ConditionalKernelsNondividing
