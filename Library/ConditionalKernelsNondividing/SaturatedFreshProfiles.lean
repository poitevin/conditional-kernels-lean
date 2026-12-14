import ConditionalKernelsNondividing.FreshProfileSequences

/-! Exact positive copies of arbitrary modular-weighted exponent laws
in a saturated target, orthogonal to finite named families. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic Set
open BanachLatticeTheory.ClosedBallModel (scalarRadius)
open scoped BigOperators Topology

universe u v

variable {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
  {p : Exponent Ω} {q : Exponent Y} {μ : Measure Ω} {ν : Measure Y}
  {parameters : LanguageParameters} {κ : Cardinal.{u}}

/-- The source law is supported in the closure of target essential
exponents. The exact positive copy stays in the original unit ball. -/
theorem exists_positive_matching_exponentLaw_disjoint_cover_of_isSaturated
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hK : K.Nonempty)
    (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) {R : BallRadius} (g : ClosedBall (p.Space μ) R)
    (z : ClosedBall (q.Space ν) 1)
    (hsupport : ∀ᵐ y ∂(q.modularMeasure ν z.1 : Measure Y), q y ∈ closure K) :
    ∃ w : ClosedBall (p.Space μ) 1, 0 ≤ w.1 ∧ ‖w.1‖ = ‖z.1‖ ∧
      (p.modularMeasure μ w.1 : Measure Ω).map p =
        (q.modularMeasure ν z.1 : Measure Y).map q ∧
      |g.1| ⊓ |w.1| = 0 := by
  obtain ⟨v, hv, _, hbound, hover, htests, hnorm⟩ :=
    exists_positive_fresh_modular_sequence_of_isSaturated hp D hμ hK hessential hsat hκ
      (fun _ : Fin 1 => g.1) z.1 hsupport
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let Γ : Context (nakanoSignature parameters) 1 := fun _ => R
  let base : M.Assignment Γ := fun _ => g
  let objects (k : ℕ) : ClosedBall (p.Space μ) 1 :=
    ⟨v k, by simpa using (hbound k).mpr (by simpa using z.property)⟩
  let assignment (k : ℕ) : M.Assignment (powerProfileContext R) := Fin.cons (objects k) base
  let values (test : PowerProfileTest) : ℝ := match test with
    | .norm => ‖z.1‖
    | .positivity => 0
    | .overlap => 0
    | .modular r _ => q.realModular ν ((r : ℝ) • z.1) /
        (modularBound parameters (scalarRadius r 1) : ℝ)
  have hraw (test : PowerProfileTest) : Tendsto (fun k =>
      ((unitPowerProfileFormula parameters R test).realize M (assignment k) : ℝ)) atTop
        (𝓝 (values test)) := by
    cases test with
    | norm =>
        have hpoint (k : ℕ) : ((unitPowerProfileFormula parameters R .norm).realize
            M (assignment k) : ℝ) = ‖v k‖ :=
          unitPowerProfileFormula_norm_value hp (assignment k)
        simpa only [hpoint, values] using hnorm
    | positivity =>
        have hpoint (k : ℕ) : ((unitPowerProfileFormula parameters R .positivity).realize
            M (assignment k) : ℝ) = 0 :=
          congrArg (fun x : TruthValue => (x : ℝ))
            ((unitPowerProfileFormula_positivity_eq_trueValue_iff hp (assignment k)).mpr (hv k))
        simpa only [hpoint, values] using (tendsto_const_nhds (x := (0 : ℝ)) :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | overlap =>
        have hpoint (k : ℕ) : ((unitPowerProfileFormula parameters R .overlap).realize
            M (assignment k) : ℝ) = 0 := by
          rw [unitPowerProfileFormula_overlap_value hp (assignment k)]
          change ‖|g.1| ⊓ |v k|‖ / (((R + R : BallRadius) : ℕ) : ℝ) = 0
          rw [hover k 0, norm_zero, zero_div]
        simpa only [hpoint, values] using (tendsto_const_nhds (x := (0 : ℝ)) :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | modular r hr =>
        simpa only [unitPowerProfileFormula_modular_value, assignment, Fin.cons_zero,
          objects, values] using
          (htests (r : ℝ) (by exact_mod_cast hr)).div_const
            (modularBound parameters (scalarRadius r 1) : ℝ)
  let Names := fixedTupleNames.{0, 0, 0, u} Γ
  let parameter : ∀ s, Names s → M.Carrier s := fixedTupleParameter base
  have hNames : Cardinal.mk (Σ s, Names s) < κ := by
    simpa only [Names, mk_fixedTupleNames, Nat.cast_one] using hκ
  let formulas (test : PowerProfileTest) :
      ParameterizedFormula (nakanoSignature parameters) Names (fun _ : Fin 1 => (1 : BallRadius)) :=
    formulaOverFixedTail Γ (1 : BallRadius) (unitPowerProfileFormula parameters R test)
  let tuples (k : ℕ) : M.Assignment (fun _ : Fin 1 => (1 : BallRadius)) := fun _ => objects k
  have hvalues (test : PowerProfileTest) : Tendsto (fun k =>
      ((formulas test).value M parameter (tuples k) : ℝ)) atTop (𝓝 (values test)) := by
    simpa only [formulas, parameter, tuples, formulaOverFixedTail_value, assignment] using hraw test
  obtain ⟨tuple, htuple⟩ := exists_formulaRealValues_of_isSaturated_of_tendsto
    hsat parameter hNames formulas values tuples hvalues
  let w : ClosedBall (p.Space μ) 1 := tuple 0
  have hexact (test : PowerProfileTest) :
      ((unitPowerProfileFormula parameters R test).realize M (Fin.cons w base) : ℝ) = values test := by
    simpa only [formulas, parameter, formulaOverFixedTail_value, w] using htuple test
  have hwpos : 0 ≤ w.1 := by
    apply (unitPowerProfileFormula_positivity_eq_trueValue_iff hp (Fin.cons w base)).mp
    exact Subtype.ext (hexact .positivity)
  have hwnorm : ‖w.1‖ = ‖z.1‖ :=
    (unitPowerProfileFormula_norm_value hp
      (Fin.cons w base : M.Assignment (powerProfileContext R))).symm.trans (hexact .norm)
  have hwoverlap : |g.1| ⊓ |w.1| = 0 := by
    have h := hexact .overlap
    change ‖|g.1| ⊓ |w.1|‖ / (((R + R : BallRadius) : ℕ) : ℝ) = 0 at h
    have hden : (((R + R : BallRadius) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (R + R).pos.ne'
    exact norm_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden)
  refine ⟨w, hwpos, hwnorm, ?_, hwoverlap⟩
  apply map_modularMeasure_exponent_eq_of_rat_smul_modular_eq
  intro r hr
  have h := hexact (.modular r hr)
  change p.realModular μ ((r : ℝ) • w.1) / (modularBound parameters (scalarRadius r 1) : ℝ) =
    q.realModular ν ((r : ℝ) • z.1) / (modularBound parameters (scalarRadius r 1) : ℝ) at h
  have hden : (modularBound parameters (scalarRadius r 1) : ℝ) ≠ 0 := by
    exact_mod_cast (modularBound_pos parameters (scalarRadius r 1)).ne'
  exact (ENNReal.toReal_eq_toReal_iff'
    ((r : ℝ) • w.1 : p.Space μ).property.ne
    ((r : ℝ) • z.1 : q.Space ν).property.ne).mp ((div_left_inj' hden).mp h)

/-- A positive exact copy of the source law can be chosen orthogonal
to every member of an arbitrary finite named family. -/
theorem exists_positive_matching_exponentLaw_disjoint_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ}
    (hessential : p.HasEssentialRange μ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) (z : ClosedBall (q.Space ν) 1)
    (hsupport : ∀ᵐ y ∂(q.modularMeasure ν z.1 : Measure Y), q y ∈ closure K) :
    ∃ w : ClosedBall (p.Space μ) 1, 0 ≤ w.1 ∧ ‖w.1‖ = ‖z.1‖ ∧
      (p.modularMeasure μ w.1 : Measure Ω).map p =
        (q.modularMeasure ν z.1 : Measure Y).map q ∧
      ∀ i, |f i| ⊓ |w.1| = 0 := by
  by_cases hK : K.Nonempty
  ·
    let g : p.Space μ := ∑ i, |f i|
    have hg : 0 ≤ g := Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
    obtain ⟨n, hn⟩ := exists_nat_ge ‖g‖
    let R : BallRadius := ⟨n + 1, Nat.succ_pos n⟩
    have hbound : ‖g‖ ≤ ((R : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
    obtain ⟨w, hw, hnorm, hlaw, hdisj⟩ :=
      exists_positive_matching_exponentLaw_disjoint_cover_of_isSaturated hp D hμ hK hessential
        hsat hκ (⟨g, hbound⟩ : ClosedBall (p.Space μ) R) z hsupport
    refine ⟨w, hw, hnorm, hlaw, fun i => ?_⟩
    have hle : |f i| ≤ |g| := by
      rw [abs_of_nonneg hg]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
    apply le_antisymm
    · exact (inf_le_inf_right |w.1| hle).trans_eq hdisj
    · exact le_inf (abs_nonneg _) (abs_nonneg _)
  · have hempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    have hfalse : ∀ᵐ y ∂(q.modularMeasure ν z.1 : Measure Y), False := by
      simpa only [hempty, closure_empty, mem_empty_iff_false] using hsupport
    have hzero : (q.modularMeasure ν z.1 : Measure Y) = 0 :=
      ae_eq_bot.mp (eventually_false_iff_eq_bot.mp hfalse)
    have hmass := q.modularMeasure_univ ν z.1
    rw [hzero] at hmass
    have hz : z.1 = 0 := Subtype.ext ((q.modular_eq_zero_iff ν z.1.1).mp hmass.symm)
    let w : ClosedBall (p.Space μ) 1 := ⟨0, by simp⟩
    refine ⟨w, le_rfl, ?_, ?_, ?_⟩
    · simp only [w, hz, norm_zero]
    · apply map_modularMeasure_exponent_eq_of_rat_smul_modular_eq
      intro r _
      simp only [w, hz, smul_zero]
      exact (p.modular_zero μ).trans (q.modular_zero ν).symm
    · intro i
      change |f i| ⊓ |(0 : p.Space μ)| = 0
      rw [abs_zero]
      exact inf_eq_right.mpr (abs_nonneg _)

end ConditionalKernelsNondividing
