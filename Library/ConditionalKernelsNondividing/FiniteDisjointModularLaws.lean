import ConditionalKernelsNondividing.QuantifierFreeModularLaws

/-!
Coordinatewise weighted exponent laws determine modulars and norms of
all real linear combinations of finite disjoint Nakano families.
-/

namespace ConditionalKernelsNondividing

open MeasureTheory Nakano.Analysis
open scoped ENNReal BigOperators

variable {Ω Y ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}

/-- Equal weighted exponent laws determine the modular at every real
scalar, including negative and zero scalars. -/
theorem smul_modular_eq_of_exponentLaw_eq
    {f : p.Space μ} {g : q.Space ν}
    (hlaw : (p.modularMeasure μ f : Measure Ω).map p =
      (q.modularMeasure ν g : Measure Y).map q) (a : ℝ) :
    p.modular μ (a • f : p.Space μ).1 = q.modular ν (a • g : q.Space ν).1 := by
  by_cases ha : a = 0
  · simp [ha, p.modular_zero μ, q.modular_zero ν]
  change p.modular μ (a • f.1) = q.modular ν (a • g.1)
  rw [p.modular_smul_abs μ f a, q.modular_smul_abs ν g a]
  exact pos_smul_modular_eq_of_map_modularMeasure_exponent_eq hlaw |a| (abs_pos.mpr ha)

/-- The modular of every real combination of finite disjoint vectors is
determined coordinatewise by their weighted exponent laws. Positivity,
normalization and nonzero coordinates are unnecessary. -/
theorem modular_eq_of_finite_disjoint_exponentLaws [Fintype ι]
    {f : ι → p.Space μ} {g : ι → q.Space ν}
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q) (c : ι → ℝ) :
    p.modular μ (∑ j, c j • f j : p.Space μ).1 =
      q.modular ν (∑ j, c j • g j : q.Space ν).1 := by
  classical
  have hreal : p.realModular μ (∑ j, c j • f j) =
      q.realModular ν (∑ j, c j • g j) := by
    rw [p.realModular_finset_smul_sum_of_pairwise μ f c hf Finset.univ,
      q.realModular_finset_smul_sum_of_pairwise ν g c hg Finset.univ]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ENNReal.toReal (smul_modular_eq_of_exponentLaw_eq (hlaw j) (c j))
  exact (ENNReal.toReal_eq_toReal_iff'
    (∑ j, c j • f j : p.Space μ).property.ne
    (∑ j, c j • g j : q.Space ν).property.ne).mp hreal

/-- All real combinations also have the same Luxemburg norms. -/
theorem norm_eq_of_finite_disjoint_exponentLaws [Fintype ι]
    {f : ι → p.Space μ} {g : ι → q.Space ν}
    (hf : Pairwise fun i j => |f i| ⊓ |f j| = 0)
    (hg : Pairwise fun i j => |g i| ⊓ |g j| = 0)
    (hlaw : ∀ j, (p.modularMeasure μ (f j) : Measure Ω).map p =
      (q.modularMeasure ν (g j) : Measure Y).map q) (c : ι → ℝ) :
    ‖∑ j, c j • f j‖ = ‖∑ j, c j • g j‖ := by
  apply norm_eq_of_pos_smul_modular_eq
  intro a _
  simpa only [mul_smul, Finset.smul_sum] using
    modular_eq_of_finite_disjoint_exponentLaws hf hg hlaw (fun j => a * c j)

end ConditionalKernelsNondividing
