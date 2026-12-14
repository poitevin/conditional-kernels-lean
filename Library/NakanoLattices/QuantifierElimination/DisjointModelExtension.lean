import ConditionalKernelsNondividing.SaturatedFiniteTupleLimits
import NakanoLattices.QuantifierElimination.DisjointModelFamilyComparison
import NakanoLattices.QuantifierElimination.DisjointSourceApproximation
import NakanoLattices.QuantifierElimination.FreshFiniteLaw

/-! One-vector extension over disjoint parameters in the original compact-range models. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [RealBanachLattice E]
  {m : ℕ} {d : Fin m → ℕ}

/-- Enumerate the components followed by the two disjoint parts off the parameter bands. -/
private def componentFamily (a : ∀ i, Fin (d i) → E) (p n : E) :
    Sum (Σ i, Fin (d i)) (Fin 2) → E :=
  Sum.elim (fun j => a j.1 j.2) ![p, n]

private theorem componentDecomposition_pairwise {u : E} {n : ℕ} {a : Fin n → E}
    (h : BanachLatticeFormula.IsPositiveDisjointDecomposition u a) :
    Pairwise fun i j => LatticeDisjoint (a i) (a j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · simpa only [LatticeDisjoint, abs_of_nonneg (h.2.1 i).2.1, abs_of_nonneg (h.2.1 j).2.1]
      using h.2.2 i j hlt
  · apply LatticeDisjoint.symm
    simpa only [LatticeDisjoint, abs_of_nonneg (h.2.1 i).2.1, abs_of_nonneg (h.2.1 j).2.1]
      using h.2.2 j i hlt

omit [NormedSpace ℝ E] [RealBanachLattice E] in
private theorem componentFamily_nonneg {u : Fin m → E} (a : ∀ i, Fin (d i) → E)
    (ha : ∀ i, BanachLatticeFormula.IsPositiveDisjointDecomposition (u i) (a i))
    {p n : E} (hp : 0 ≤ p) (hn : 0 ≤ n) (i : Sum (Σ i, Fin (d i)) (Fin 2)) :
    0 ≤ componentFamily a p n i := by
  cases i with
  | inl i => exact ((ha i.1).2.1 i.2).2.1
  | inr i => fin_cases i <;> assumption

private theorem componentFamily_pairwise {u : Fin m → E} (a : ∀ i, Fin (d i) → E)
    (ha : ∀ i, BanachLatticeFormula.IsPositiveDisjointDecomposition (u i) (a i))
    (hu : Pairwise fun i j => LatticeDisjoint (u i) (u j))
    {p n : E} (hpn : LatticeDisjoint p n)
    (hup : ∀ i, LatticeDisjoint (u i) p) (hun : ∀ i, LatticeDisjoint (u i) n) :
    Pairwise fun i j => LatticeDisjoint (componentFamily a p n i) (componentFamily a p n j) := by
  have hle (i : Fin m) (j : Fin (d i)) : |a i j| ≤ |u i| := by
    obtain ⟨hu, hp, hle, _⟩ := (ha i).2.1 j
    simpa only [abs_of_nonneg hu, abs_of_nonneg hp] using hle
  have hpieces : Pairwise fun (i j : Σ i, Fin (d i)) => LatticeDisjoint (a i.1 i.2) (a j.1 j.2) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hij
    by_cases hik : i = k
    · subst k
      exact componentDecomposition_pairwise (ha i) (fun h => hij (by cases h; rfl))
    · exact ((hu hik).of_abs_le_left (hle i j)).of_abs_le_right (hle k l)
  have hoff (i : Σ i, Fin (d i)) (j : Fin 2) : LatticeDisjoint (a i.1 i.2) (![p, n] j) := by
    fin_cases j
    · exact (hup i.1).of_abs_le_left (hle i.1 i.2)
    · exact (hun i.1).of_abs_le_left (hle i.1 i.2)
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hpieces (fun h => hij (congrArg Sum.inl h))
    | inr j => exact hoff i j
  | inr i =>
    cases j with
    | inl j => exact (hoff j i).symm
    | inr j =>
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hpn
      · exact hpn.symm
      · exact (hij rfl).elim

private def objectCoefficients (c : ∀ i, Fin (d i) → ℝ) :
    Sum (Σ i, Fin (d i)) (Fin 2) → ℝ :=
  Sum.elim (fun j => c j.1 j.2) ![1, -1]

private def parameterCoefficients (i : Fin m) : Sum (Σ i, Fin (d i)) (Fin 2) → ℝ :=
  Sum.elim (fun j => if j.1 = i then 1 else 0) (fun _ => 0)

omit [Lattice E] [RealBanachLattice E] in
private theorem sum_objectCoefficients
    (c : ∀ i, Fin (d i) → ℝ) (a : ∀ i, Fin (d i) → E) (p n : E) :
    (∑ j, objectCoefficients c j • componentFamily a p n j) =
      (∑ i, ∑ j, c i j • a i j) + (p - n) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, objectCoefficients, componentFamily,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_smul, one_smul, sub_eq_add_neg]

omit [Lattice E] [RealBanachLattice E] in
private theorem sum_parameterCoefficients
    (a : ∀ i, Fin (d i) → E) (p n : E) (i : Fin m) :
    (∑ j, parameterCoefficients (d := d) i j • componentFamily a p n j) = ∑ j, a i j := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [parameterCoefficients, componentFamily, Sum.elim_inl, Sum.elim_inr,
    zero_smul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

end Pieces

section Models

universe v w

variable {K : CompactNakanoRange} {L : LanguageParameters}
  {S : Structure.{0, 0, 0, w} (nakanoSignature L)}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  [∀ n, CompleteSpace (S.Carrier n)] [∀ n, CompleteSpace (M.Carrier n)]
  (hS : Theory.Models (reconstructionTheory L K.enclosingInterval) S.toPrestructure)
  (hSC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K)) S.toPrestructure)
  (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)

local notation "hR" => atomlessCompactModel_reconstruction hT
local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hS)
local notation "Y" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hR)
local notation "PS" => (modelReconstructedModularStructure hS).toPrestructure
local notation "PT" => (modelReconstructedModularStructure hR).toPrestructure
local notation "Θ" => (fun x => ENNReal.ofReal (modelModular hS x))
local notation "Ψ" => (fun y => ENNReal.ofReal (modelModular hR y))

local instance disjointExtensionSourceLattice : RealBanachLattice X where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance disjointExtensionTargetLattice : RealBanachLattice Y where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

include hSC in
/-- Copy the rounded source tuples into the target with exact agreement on
quantifier-free formulas. Both object sequences lie in the same prescribed ball. -/
theorem exists_atomlessCompactModel_disjoint_target_approximants
    (CS : PrincipalBandCover X) (CT : PrincipalBandCover Y)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    {m : ℕ} {ρ : Context (nakanoSignature L) m} {r : BallRadius}
    (a : ∀ i, ClosedBall X (ρ i)) (b : ∀ i, ClosedBall Y (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hda : Pairwise fun i j => LatticeDisjoint (a i).1 (a j).1)
    (hdb : Pairwise fun i j => LatticeDisjoint (b i).1 (b j).1)
    (hlaw : ∀ i, modelOrderProductCompactLaw hS CS (a i).1 = modelOrderProductCompactLaw hR CT (b i).1)
    (x : ClosedBall X r) :
    ∃ (source : ℕ → ClosedBall X r) (target : ℕ → ClosedBall Y r),
      Tendsto source atTop (𝓝 x) ∧
      ∀ j, ∀ φ : Formula (nakanoSignature L) (Context.cons r ρ), φ.IsQuantifierFree →
        @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PT φ
          (Fin.cons (target j) b : (PT).Assignment (Context.cons r ρ)) =
          @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PS φ
            (Fin.cons (source j) a : (PS).Assignment (Context.cons r ρ)) := by
  classical
  letI : RealBanachLattice Y :=
    { toCompleteSpace := inferInstance
      toIsOrderedAddMonoid := inferInstance
      toIsOrderedModule := inferInstance
      toHasSolidNorm := inferInstance }
  have hTC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      M.toPrestructure := fun condition hc => hT condition (Or.inl (Or.inl (Or.inr hc)))
  obtain ⟨d, A, c, z, hz, hA, hdom, hlim⟩ :=
    exists_model_signedRatio_source_approximation hS (fun i => (a i).1) ha hda x.1
  let source (j : ℕ) : ClosedBall X r :=
    ⟨(∑ i, ∑ l, c j i l • A j i l) + z, (norm_le_norm_of_abs_le_abs (hdom j)).trans x.2⟩
  have hsource : Tendsto source atTop (𝓝 x) := tendsto_subtype_rng.mpr hlim
  have hcomponents (j : ℕ) (i : Fin m) :
      ∃ B : Fin (d j i) → ClosedBall Y (ρ i),
        BanachLatticeFormula.IsPositiveDisjointDecomposition (b i).1 (fun l => (B l).1) ∧
        ∀ l, modelOrderProductCompactLaw hS CS (A j i l) = modelOrderProductCompactLaw hR CT (B l).1 := by
    obtain ⟨B, hB, hcopy⟩ := exists_atomlessCompactModel_copy_decomposition
      hT hS hSC CS CT hsat hκ (a i).1 (b i) (hb i) (hlaw i)
      (A j i) (hA j i).1 (fun l => ((hA j i).2.1 l).2.1) (componentDecomposition_pairwise (hA j i))
    exact ⟨B, hB, fun l => (hcopy l).symm⟩
  choose B hB hBlaw using hcomponents
  let h : Y := ∑ i, (b i).1
  have hh : 0 ≤ h := Finset.sum_nonneg fun i _ => hb i
  letI : IsFiniteMeasure (modelOrderProductCompactLaw hS CS z⁺) :=
    modelOrderProductCompactLaw_finite hS CS z⁺
  obtain ⟨p, hp, hpmeet, hplaw⟩ := exists_atomlessCompactModel_fresh_finite_law
    hT CT hsat hκ h hh (modelOrderProductCompactLaw hS CS z⁺)
  letI : IsFiniteMeasure (modelOrderProductCompactLaw hS CS z⁻) :=
    modelOrderProductCompactLaw_finite hS CS z⁻
  obtain ⟨n, hn, hnmeet, hnlaw⟩ := exists_atomlessCompactModel_fresh_finite_law
    hT CT hsat hκ (h + p) (add_nonneg hh hp) (modelOrderProductCompactLaw hS CS z⁻)
  have hpdis : LatticeDisjoint p h := by
    simpa only [LatticeDisjoint, abs_of_nonneg hp, abs_of_nonneg hh] using hpmeet
  have hndis : LatticeDisjoint n (h + p) := by
    simpa only [LatticeDisjoint, abs_of_nonneg hn, abs_of_nonneg (add_nonneg hh hp)] using hnmeet
  have hpn : LatticeDisjoint p n :=
    (hndis.of_abs_le_right (by
      rw [abs_of_nonneg hp, abs_of_nonneg (add_nonneg hh hp)]
      exact le_add_of_nonneg_left hh)).symm
  have hbh (i : Fin m) : (b i).1 ≤ h :=
    Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ i)
  have hbp (i : Fin m) : LatticeDisjoint (b i).1 p :=
    (hpdis.of_abs_le_right (by
      rw [abs_of_nonneg (hb i), abs_of_nonneg hh]
      exact hbh i)).symm
  have hbn (i : Fin m) : LatticeDisjoint (b i).1 n :=
    (hndis.of_abs_le_right (by
      rw [abs_of_nonneg (hb i), abs_of_nonneg (add_nonneg hh hp)]
      exact (hbh i).trans (le_add_of_nonneg_right hp))).symm
  have hcopy (j : ℕ) : ∃ y : ClosedBall Y r,
      ∀ φ : Formula (nakanoSignature L) (Context.cons r ρ), φ.IsQuantifierFree →
        @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PT φ
          (Fin.cons y b : (PT).Assignment (Context.cons r ρ)) =
          @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PS φ
            (Fin.cons (source j) a : (PS).Assignment (Context.cons r ρ)) := by
    let AJ := A j
    let BJ (i : Fin m) (l : Fin (d j i)) := (B j i l).1
    let F := componentFamily AJ z⁺ z⁻
    let G := componentFamily BJ p n
    have hFpos (i) : 0 ≤ F i :=
      componentFamily_nonneg AJ (hA j) (posPart_nonneg z) (negPart_nonneg z) i
    have hGpos (i) : 0 ≤ G i := componentFamily_nonneg BJ (hB j) hp hn i
    have hF : Pairwise fun i k => LatticeDisjoint (F i) (F k) :=
      componentFamily_pairwise AJ (hA j) hda (LatticeDisjoint.posPart_negPart z)
        (fun i => (hz i).symm.of_abs_le_right (LatticeDisjoint.abs_posPart_le z))
        (fun i => (hz i).symm.of_abs_le_right (LatticeDisjoint.abs_negPart_le z))
    have hG : Pairwise fun i k => LatticeDisjoint (G i) (G k) :=
      componentFamily_pairwise BJ (hB j) hdb hpn hbp hbn
    have hFG (i) : modelOrderProductCompactLaw hS CS (F i) = modelOrderProductCompactLaw hR CT (G i) := by
      cases i with
      | inl i => exact hBlaw j i.1 i.2
      | inr i =>
        fin_cases i
        · exact hplaw.symm
        · exact hnlaw.symm
    have hmod (c : Sum (Σ i, Fin (d j i)) (Fin 2) → ℝ) :
        Θ (∑ i, c i • F i) = Ψ (∑ i, c i • G i) :=
      congrArg ENNReal.ofReal (modelModular_sum_smul_eq_of_matching_compact_laws
        hS hR CS CT hSC hTC F G hFpos hGpos hF hG hFG c)
    let c₀ := objectCoefficients (c j)
    have heq : (source j).1 = ∑ i, c₀ i • F i := by
      rw [sum_objectCoefficients (c j) AJ z⁺ z⁻, posPart_sub_negPart]
    let y₀ : Y := ∑ i, c₀ i • G i
    have hnorm : ‖(source j).1‖ = ‖y₀‖ := by
      rw [heq]
      exact norm_sum_smul_eq_of_modular_eq F G Θ Ψ
        (modelReconstructedModular_unitBall hS) (modelReconstructedModular_unitBall hR) hmod c₀
    let y : ClosedBall Y r := ⟨y₀, hnorm ▸ (source j).2⟩
    let ca : Fin (m + 1) → Sum (Σ i, Fin (d j i)) (Fin 2) → ℝ :=
      Fin.cons c₀ (fun i => parameterCoefficients i)
    let as : (PS).Assignment (Context.cons r ρ) := Fin.cons (source j) a
    let bs : (PT).Assignment (Context.cons r ρ) := Fin.cons y b
    have has (i : Fin (m + 1)) : (as i).1 = ∑ l, ca i l • F l := by
      refine Fin.cases heq (fun i => ?_) i
      change (a i).1 = ∑ l, parameterCoefficients i l • componentFamily AJ z⁺ z⁻ l
      exact (hA j i).1.trans (sum_parameterCoefficients AJ z⁺ z⁻ i).symm
    have hbs (i : Fin (m + 1)) : (bs i).1 = ∑ l, ca i l • G l := by
      refine Fin.cases rfl (fun i => ?_) i
      change (b i).1 = ∑ l, parameterCoefficients i l • componentFamily BJ p n l
      exact (hB j i).1.trans (sum_parameterCoefficients BJ p n i).symm
    refine ⟨y, ?_⟩
    exact modularLatticeStructure_quantifierFree_eq_of_disjointFamilies
      Θ (modelModular_reconstructedBall_bound hS) (modelModular_reconstructedBall_diff hS)
      Ψ (modelModular_reconstructedBall_bound hR) (modelModular_reconstructedBall_diff hR)
      (modelReconstructedModular_unitBall hS) (modelReconstructedModular_unitBall hR)
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
      F G hFpos hGpos hF hG hmod as bs ca has hbs
  choose target htarget using hcopy
  exact ⟨source, target, hsource, htarget⟩

include hSC in
/-- One-vector extension over a disjoint nonnegative tuple on the reconstructed
balls of the original models. The named parameters and object radius stay fixed. -/
theorem exists_atomlessCompactModel_extension_over_disjoint_balls
    (CS : PrincipalBandCover X) (CT : PrincipalBandCover Y)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    {m : ℕ} (hm : (m : Cardinal.{v}) < κ)
    {ρ : Context (nakanoSignature L) m} {r : BallRadius}
    (a : ∀ i, ClosedBall X (ρ i)) (b : ∀ i, ClosedBall Y (ρ i))
    (ha : ∀ i, 0 ≤ (a i).1) (hb : ∀ i, 0 ≤ (b i).1)
    (hda : Pairwise fun i j => LatticeDisjoint (a i).1 (a j).1)
    (hdb : Pairwise fun i j => LatticeDisjoint (b i).1 (b j).1)
    (hlaw : ∀ i, modelOrderProductCompactLaw hS CS (a i).1 = modelOrderProductCompactLaw hR CT (b i).1)
    (x : ClosedBall X r) :
    ∃ y : ClosedBall Y r, ∀ φ : Formula (nakanoSignature L) (Context.cons r ρ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PT φ
          (Fin.cons y b : (PT).Assignment (Context.cons r ρ)) =
        @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PS φ
          (Fin.cons x a : (PS).Assignment (Context.cons r ρ)) := by
  obtain ⟨source, target, hsource, htarget⟩ :=
    exists_atomlessCompactModel_disjoint_target_approximants hS hSC hT CS CT hsat hκ
      a b ha hb hda hdb hlaw x
  exact exists_fixedTuple_quantifierFree_of_source_tendsto (M := PS) (N := PT)
    (Γ := ρ) (l := atTop) (hsat.of_isomorphism (modelReconstructedModularIsomorphism hR)) hm
    r a x b source hsource target htarget

include hSC in
/-- One-vector extension in the original model sorts, assuming matching laws
on the norm reconstructions of the disjoint nonnegative named tuples. -/
theorem exists_atomlessCompactModel_extension_over_disjoint_parameters
    (CS : PrincipalBandCover X) (CT : PrincipalBandCover Y)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : 1 < κ)
    {m : ℕ} (hm : (m : Cardinal.{v}) < κ)
    {ρ : Context (nakanoSignature L) m} {r : BallRadius}
    (a : S.toPrestructure.Assignment ρ) (b : M.toPrestructure.Assignment ρ)
    (x : S.Carrier r) :
    let f (i : Fin m) := (modelReconstructedModularIsomorphism hS (ρ i) (a i)).1
    let g (i : Fin m) := (modelReconstructedModularIsomorphism hR (ρ i) (b i)).1
    (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) →
    (Pairwise fun i j => LatticeDisjoint (f i) (f j)) →
    (Pairwise fun i j => LatticeDisjoint (g i) (g j)) →
    (∀ i, modelOrderProductCompactLaw hS CS (f i) = modelOrderProductCompactLaw hR CT (g i)) →
    ∃ y : M.Carrier r, ∀ φ : Formula (nakanoSignature L) (Context.cons r ρ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) M.toPrestructure φ
        (Fin.cons y b : M.toPrestructure.Assignment (Context.cons r ρ)) =
        @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) S.toPrestructure φ
          (Fin.cons x a : S.toPrestructure.Assignment (Context.cons r ρ)) := by
  intro f₀ g₀ ha hb hda hdb hlaw
  let f := modelReconstructedModularIsomorphism hS
  let g := modelReconstructedModularIsomorphism hR
  obtain ⟨y, hy⟩ := exists_atomlessCompactModel_extension_over_disjoint_balls hS hSC hT CS CT
    hsat hκ hm (f.toEmbedding.mapAssignment a) (g.toEmbedding.mapAssignment b)
    ha hb hda hdb hlaw (f r x)
  obtain ⟨y₀, rfl⟩ := (g.bijective r).surjective y
  refine ⟨y₀, fun φ hφ => ?_⟩
  rw [Formula.realize_isomorphism g, Formula.realize_isomorphism f,
    Embedding.mapAssignment_cons, Embedding.mapAssignment_cons]
  exact hy φ hφ

end Models

end
end NakanoLattices
