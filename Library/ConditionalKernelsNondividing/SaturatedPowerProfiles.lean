import ConditionalKernelsNondividing.DisjointProfileSequences
import ConditionalKernelsNondividing.PowerProfileFormulas
import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits

/-! Saturation realizes exact constant-exponent unit profiles
orthogonal to any finite named family, using one covering parameter. -/

namespace ConditionalKernelsNondividing

open ContinuousLogic Filter MeasureTheory Nakano.Analysis Nakano.ContinuousLogic
open BanachLatticeTheory.ClosedBallModel (scalarRadius)
open scoped BigOperators Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {p : Exponent Ω} {μ : Measure Ω}
  {parameters : LanguageParameters} {κ : Cardinal.{u}}

theorem exists_unit_rat_powerProfile_disjoint_cover_of_isSaturated
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t : ℝ} (ht : t ∈ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) {R : BallRadius} (g : ClosedBall (p.Space μ) R) :
    ∃ v : p.Space μ, 0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ q : ℚ, 0 < q → p.realModular μ ((q : ℝ) • v) = (q : ℝ) ^ t) ∧
      |g.1| ⊓ |v| = 0 := by
  obtain ⟨v, hv, hnorm, _, htests, hover⟩ :=
    exists_seq_unit_rat_powerProfile_disjointness_tendsto D hμ hessential ht (fun _ : Fin 1 => g.1)
  let M := (standardNakanoStructure parameters p μ hp).toPrestructure
  let Γ : Context (nakanoSignature parameters) 1 := fun _ => R
  let base : M.Assignment Γ := fun _ => g
  let objects (k : ℕ) : ClosedBall (p.Space μ) 1 := ⟨v k, by simpa using (hnorm k).le⟩
  let assignment (k : ℕ) : M.Assignment (powerProfileContext R) := Fin.cons (objects k) base
  let values (test : PowerProfileTest) : ℝ := match test with
    | .norm => 1
    | .positivity => 0
    | .overlap => 0
    | .modular q _ => (q : ℝ) ^ t / (modularBound parameters (scalarRadius q 1) : ℝ)
  have hraw (test : PowerProfileTest) : Tendsto (fun k =>
      ((unitPowerProfileFormula parameters R test).realize M (assignment k) : ℝ)) atTop
        (𝓝 (values test)) := by
    cases test with
    | norm =>
        have hpoint (k : ℕ) : ((unitPowerProfileFormula parameters R .norm).realize
            M (assignment k) : ℝ) = 1 :=
          (unitPowerProfileFormula_norm_value hp (assignment k)).trans (hnorm k)
        simpa only [hpoint, values] using (tendsto_const_nhds (x := (1 : ℝ)) :
            Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    | positivity =>
        have hz (k : ℕ) : ((unitPowerProfileFormula parameters R .positivity).realize
            M (assignment k) : ℝ) = 0 := by
          exact congrArg (fun x : TruthValue => (x : ℝ))
            ((unitPowerProfileFormula_positivity_eq_trueValue_iff hp (assignment k)).mpr (hv k))
        simpa only [hz, values] using (tendsto_const_nhds (x := (0 : ℝ)) :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | overlap =>
        simpa only [unitPowerProfileFormula_overlap_value, assignment, Fin.cons_zero,
          Fin.cons_succ, objects, base, values, zero_div] using
          (hover 0).div_const (((R + R : BallRadius) : ℕ) : ℝ)
    | modular q hq =>
        simpa only [unitPowerProfileFormula_modular_value, assignment, Fin.cons_zero,
          objects, values] using
          (htests q hq).div_const (modularBound parameters (scalarRadius q 1) : ℝ)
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
  have hwnorm : ‖w.1‖ = 1 := by
    exact (unitPowerProfileFormula_norm_value hp
      (Fin.cons w base : M.Assignment (powerProfileContext R))).symm.trans (hexact .norm)
  have hwoverlap : |g.1| ⊓ |w.1| = 0 := by
    have h := hexact .overlap
    change ‖|g.1| ⊓ |w.1|‖ / (((R + R : BallRadius) : ℕ) : ℝ) = 0 at h
    have hden : (((R + R : BallRadius) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (R + R).pos.ne'
    exact norm_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hden)
  refine ⟨w.1, hwpos, hwnorm, modular_eq_one_of_norm_eq_one w.1 hwnorm, ?_, hwoverlap⟩
  intro q hq
  have h := hexact (.modular q hq)
  change p.realModular μ ((q : ℝ) • w.1) / (modularBound parameters (scalarRadius q 1) : ℝ) =
    (q : ℝ) ^ t / (modularBound parameters (scalarRadius q 1) : ℝ) at h
  have hden : (modularBound parameters (scalarRadius q 1) : ℝ) ≠ 0 := by
    exact_mod_cast (modularBound_pos parameters (scalarRadius q 1)).ne'
  exact (div_left_inj' hden).mp h

/-- A single covering name suffices for exact orthogonality to an
arbitrary finite family. No formula-family cardinal bound is needed. -/
theorem exists_unit_rat_powerProfile_disjoint_of_isSaturated
    {ι : Type*} [Fintype ι]
    (hp : parameters.Compatible p) (D : Axioms2.StrictLocalization μ)
    (hμ : IsAtomlessMeasure μ) {K : Set ℝ} (hessential : p.HasEssentialRange μ K)
    {t : ℝ} (ht : t ∈ K)
    (hsat : IsSaturated (standardNakanoStructure parameters p μ hp).toPrestructure κ)
    (hκ : 1 < κ) (f : ι → p.Space μ) :
    ∃ v : p.Space μ, 0 ≤ v ∧ ‖v‖ = 1 ∧ p.modular μ v.1 = 1 ∧
      (∀ q : ℚ, 0 < q → p.realModular μ ((q : ℝ) • v) = (q : ℝ) ^ t) ∧
      ∀ i, |f i| ⊓ |v| = 0 := by
  let g : p.Space μ := ∑ i, |f i|
  have hg : 0 ≤ g := Finset.sum_nonneg (fun i _ => abs_nonneg (f i))
  obtain ⟨n, hn⟩ := exists_nat_ge ‖g‖
  let R : BallRadius := ⟨n + 1, Nat.succ_pos n⟩
  have hbound : ‖g‖ ≤ ((R : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
  obtain ⟨v, hv, hnorm, hmod, htests, hdisj⟩ :=
    exists_unit_rat_powerProfile_disjoint_cover_of_isSaturated hp D hμ hessential ht hsat hκ
      (⟨g, hbound⟩ : ClosedBall (p.Space μ) R)
  refine ⟨v, hv, hnorm, hmod, htests, fun i => ?_⟩
  have hle : |f i| ≤ |g| := by
    rw [abs_of_nonneg hg]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
  apply le_antisymm
  · exact (inf_le_inf_right |v| hle).trans_eq hdisj
  · exact le_inf (abs_nonneg _) (abs_nonneg _)

end ConditionalKernelsNondividing
