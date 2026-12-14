import ConditionalKernelsNondividing.ModularExponentLaw
import ConditionalKernelsNondividing.SaturatedPowerProfiles

/-! Exact rational power profiles determine all real scalar modulars.
Essential exponents are in the original exponent bounds, including at
the endpoint one. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}

/-- Every essential exponent belongs to the original closed exponent interval. -/
theorem essentialRange_mem_Icc {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t : ℝ} (ht : t ∈ K) : t ∈ Icc p.lower p.upper := by
  constructor
  · by_contra h
    have hlt : t < p.lower := lt_of_not_ge h
    obtain ⟨s, _, hs, hrange⟩ := p.exists_positive_measure_exponent_between μ
      hessential ht (sub_lt_self t zero_lt_one) hlt
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hs.ne'
    exact (not_lt_of_ge (p.lower_le ω)) (hrange ω hω).2
  · by_contra h
    have hlt : p.upper < t := lt_of_not_ge h
    obtain ⟨s, _, hs, hrange⟩ := p.exists_positive_measure_exponent_between μ
      hessential ht hlt (lt_add_one t)
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hs.ne'
    exact (not_lt_of_ge (p.le_upper ω)) (hrange ω hω).1

/-- The positive rational tests of the actual language fix the entire
positive real scalar modular curve. -/
theorem pos_real_powerProfile_of_rat {v : p.Space μ} {t : ℝ}
    (h : ∀ q : ℚ, 0 < q → p.realModular μ ((q : ℝ) • v) = (q : ℝ) ^ t) :
    ∀ c : ℝ, 0 < c → p.realModular μ (c • v) = c ^ t := by
  have hdense : Ioi (0 : ℝ) ⊆ closure (Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ)) := by
    intro c hc
    exact isOpen_Ioi.inter_closure ⟨hc, Rat.denseRange_cast c⟩
  have heq : EqOn (fun c : ℝ => p.realModular μ (c • v)) (fun c => c ^ t)
      (Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ)) := by
    rintro c ⟨hc, q, rfl⟩
    exact h q (by exact_mod_cast (show (0 : ℝ) < (q : ℝ) from hc))
  have hpow : ContinuousOn (fun c : ℝ => c ^ t) (Ioi 0) :=
    fun c hc => (Real.continuousAt_rpow_const c t (Or.inl (ne_of_gt hc))).continuousWithinAt
  exact fun c hc => heq.of_subset_closure (continuousOn_realModular_smul_pos v)
    hpow inter_subset_left hdense hc

/-- Signed and zero scales are included when the exponent is nonzero. -/
theorem real_powerProfile_of_rat {v : p.Space μ} {t : ℝ} (ht : t ≠ 0)
    (h : ∀ q : ℚ, 0 < q → p.realModular μ ((q : ℝ) • v) = (q : ℝ) ^ t) :
    ∀ c : ℝ, p.realModular μ (c • v) = |c| ^ t := by
  intro c
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul, abs_zero, Real.zero_rpow ht]
    exact congrArg ENNReal.toReal (Exponent.Space.modular_zero p μ)
  · rw [p.realModular_smul_abs]
    exact pos_real_powerProfile_of_rat h |c| (abs_pos.mpr hc)

/-- Exact profile units orthogonal to a finite named family, now at every
real scale. The finite-family saturation still uses just one cover name. -/
theorem exists_unit_real_powerProfile_disjoint_of_isSaturated
    {ι : Type*} [Fintype ι] {parameters : LanguageParameters} {κ : Cardinal.{u}}
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t : ℝ} (ht : t ∈ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) :
    ∃ v : p.Space μ, 0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ c : ℝ, p.realModular μ (c • v) = |c| ^ t) ∧
      ∀ i, |f i| ⊓ |v| = 0 := by
  obtain ⟨v, hv, hnorm, hmod, hrat, hdisj⟩ :=
    exists_unit_rat_powerProfile_disjoint_of_isSaturated hp D hμ hessential ht hsat hκ f
  have htpos : 0 < t := zero_lt_one.trans_le
    (p.one_le_lower.trans (essentialRange_mem_Icc hessential ht).1)
  exact ⟨v, hv, hnorm, hmod, real_powerProfile_of_rat htpos.ne' hrat, hdisj⟩

end ConditionalKernelsNondividing
