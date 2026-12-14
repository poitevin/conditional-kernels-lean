import ConditionalKernelsNondividing.ModularDominatedConvergence
import ConditionalKernelsNondividing.NormModularContinuity
import ConditionalKernelsNondividing.AnchorNormalization
import Axioms2.OrderContinuityCriterion

/-! Order completeness and modular continuity of the ORIGINAL Nakano
lattice on ANY measure space. These are analytic source facts and assume
no modelhood, localization, finite measure or essential exponent range. -/

namespace ConditionalKernelsNondividing

open Filter GurarijBanachLattice MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open scoped ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (p : Exponent Ω) (μ : Measure Ω)

local instance nativeOrderRealBanachLattice : RealBanachLattice (p.Space μ) where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- Every original order-bounded disjoint positive sequence is norm null. -/
theorem native_disjointSequences_normNull : Axioms2.DisjointSequencesAreNormNull (p.Space μ) := by
  intro x u hx hu hdisjoint
  have hu0 : 0 ≤ u := (hx 0).trans (hu 0)
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, |(x n).1 ω| ≤ |u.1 ω| := by
    have hdom : |(x n).1| ≤ |u.1| := by
      change |x n| ≤ |u|
      rw [abs_of_nonneg (hx n), abs_of_nonneg hu0]
      exact hu n
    filter_upwards [AEEqFun.coeFn_le.mpr hdom, AEEqFun.coeFn_abs (x n).1,
      AEEqFun.coeFn_abs u.1] with ω hω hxn hun
    simpa only [hxn, hun] using hω
  have hpair : ∀ᵐ ω ∂μ, ∀ i j : ℕ, i ≠ j → (x i).1 ω = 0 ∨ (x j).1 ω = 0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i ≠ j
    · have hd : LatticeDisjoint (x i) (x j) := by
        change |x i| ⊓ |x j| = 0
        simpa only [abs_of_nonneg (hx i), abs_of_nonneg (hx j)] using hdisjoint hij
      exact (latticeDisjoint_iff_ae_eq_zero_or.mp hd).mono fun _ hω _ => hω
    · exact Eventually.of_forall fun _ h => (hij h).elim
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (x n).1 ω) atTop (𝓝 0) := by
    filter_upwards [hpair] with ω hω
    by_cases hz : ∃ n, (x n).1 ω ≠ 0
    · obtain ⟨n, hn⟩ := hz
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with m hm
      exact ((hω n m (ne_of_lt hm)).resolve_left hn).symm
    · push Not at hz
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simpa only [norm_zero] using
    (tendsto_zero_of_ae_tendsto_zero_of_dominated x u hbound hlim).norm

/-- Dedekind-complete order on the SAME original native vector lattice. -/
abbrev nativeConditionallyCompleteLattice : ConditionallyCompleteLattice (p.Space μ) :=
  Axioms2.conditionallyCompleteLatticeOfDisjointSequences (native_disjointSequences_normNull p μ)

/-- Continuity of the ORIGINAL modular on its entire native space. An
auxiliary sufficiently large language bound is constructed internally. -/
theorem native_continuous_realModular : Continuous (p.realModular μ) := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt
    (ENNReal.rpow_ne_top_of_nonneg
      (zero_le_one.trans (p.one_le_lower.trans p.lower_le_upper)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  let parameters : LanguageParameters := ⟨max 2 n, le_max_left _ _⟩
  have hp : parameters.Compatible p := hn.le.trans (by exact_mod_cast le_max_right 2 n)
  apply continuous_iff_seqContinuous.mpr
  intro f z hlim
  obtain ⟨R, hf, hz⟩ := exists_ballRadius_bound_of_tendsto f z hlim
  exact tendsto_realModular_of_tendsto_of_norm_bounded hp R f z hf hz hlim

end
end ConditionalKernelsNondividing
