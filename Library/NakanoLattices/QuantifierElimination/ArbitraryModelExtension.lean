import ConditionalKernelsNondividing.MovingBaseFormulaLimits
import ConditionalKernelsNondividing.StandardNakanoMorphism
import NakanoLattices.QuantifierElimination.DisjointModelExtension
import NakanoLattices.QuantifierElimination.GeneratedSublatticeApproximation
import NakanoLattices.Signatures.OriginalGeneratedSublattices

/-! One-vector extension over arbitrary finite tuples in the original models. -/

namespace NakanoLattices

open Axioms2 ConditionalKernelsNondividing ContinuousLogic Filter GurarijBanachLattice MeasureTheory
  Nakano.ContinuousLogic Nakano.ContinuousLogic.NakanoTheory BanachLatticeTheory
open scoped ENNReal Topology

noncomputable section

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Transport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ConditionallyCompleteLattice E] [RealBanachLattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [RealBanachLattice F]

/-- A disjoint approximation and its image under a lattice isometry stay in
the original parameter balls, with the same error bound on each side. -/
private theorem exists_paired_disjointApproximation
    (horder : DisjointSequencesAreNormNull E) (D : ClosedBanachSublattice E)
    (J : LatticeLinearIsometry D.Space F) {m : ℕ} {ρ : Fin m → BallRadius}
    (a : ∀ i, ClosedBall E (ρ i)) (b : ∀ i, ClosedBall F (ρ i))
    (ha : ∀ i, (a i).1 ∈ D) (hJ : ∀ i, J ⟨(a i).1, ha i⟩ = (b i).1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (u : Fin n → D.Space) (c : Fin m → Fin n → ℝ)
      (a' : ∀ i, ClosedBall E (ρ i)) (b' : ∀ i, ClosedBall F (ρ i)),
      (∀ i, 0 ≤ (u i).1) ∧ (∀ i, 0 ≤ J (u i)) ∧
      (Pairwise fun i j => LatticeDisjoint (u i).1 (u j).1) ∧
      (Pairwise fun i j => LatticeDisjoint (J (u i)) (J (u j))) ∧
      (∀ i, (a' i).1 = ∑ j, c i j • (u j).1) ∧
      (∀ i, (b' i).1 = ∑ j, c i j • J (u j)) ∧
      (∀ i, ‖(a' i).1 - (a i).1‖ ≤ δ) ∧ (∀ i, ‖(b' i).1 - (b i).1‖ ≤ δ) := by
  letI := D.spaceRealBanachLattice
  obtain ⟨n, f, c, hf, hpos, hdis, _, hbound⟩ :=
    exists_closedSublattice_disjointApproximation horder D (fun i => (a i).1) ha hδ
  let u (j : Fin n) : D.Space := ⟨f j, hf j⟩
  let w (i : Fin m) : D.Space := ∑ j, c i j • u j
  have hw (i : Fin m) : (w i).1 = ∑ j, c i j • (u j).1 := by
    simp only [w, Submodule.coe_sum, Submodule.coe_smul]
  have hnorm (i : Fin m) : ‖w i‖ ≤ (ρ i : ℕ) := by
    change ‖(w i).1‖ ≤ _
    rw [hw i]
    exact (norm_le_norm_of_abs_le_abs (hbound i).1).trans (a i).2
  have herr (i : Fin m) : ‖(w i).1 - (a i).1‖ ≤ δ := by
    rw [hw i]
    exact (hbound i).2
  let a' (i : Fin m) : ClosedBall E (ρ i) := ⟨(w i).1, hnorm i⟩
  let b' (i : Fin m) : ClosedBall F (ρ i) :=
    ⟨J (w i), (J.norm_map (w i)).le.trans (hnorm i)⟩
  refine ⟨n, u, c, a', b', hpos, ?_, hdis, ?_, hw, ?_, herr, ?_⟩
  · intro i
    have he := J.map_latticeAbs (u i)
    rw [abs_of_nonneg (show 0 ≤ u i from hpos i)] at he
    rw [he]
    exact abs_nonneg _
  · intro i j hij
    have h : |u i| ⊓ |u j| = 0 := Subtype.ext (hdis hij)
    change |J (u i)| ⊓ |J (u j)| = 0
    rw [← J.map_latticeAbs, ← J.map_latticeAbs, ← J.map_inf, h, J.map_zero]
  · intro i
    change J.toLinearIsometry (∑ j, c i j • u j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => J.map_smul _ _
  · intro i
    change ‖J (w i) - (b i).1‖ ≤ δ
    rw [← hJ i, ← J.map_sub, J.norm_map]
    exact herr i

end Transport

private theorem tendsto_ballTuple_of_dyadicError {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {ρ : Fin m → BallRadius} (a : ∀ i, ClosedBall E (ρ i))
    (a' : ℕ → ∀ i, ClosedBall E (ρ i))
    (herr : ∀ j i, ‖(a' j i).1 - (a i).1‖ ≤ 1 / (2 : ℝ) ^ j) :
    Tendsto a' atTop (𝓝 a) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) tendsto_dyadicMesh
  simpa only [Subtype.dist_eq, dist_eq_norm] using herr j i

section Models

universe v w

variable {K : CompactNakanoRange} {L : LanguageParameters}
  {S : Structure.{0, 0, 0, w} (nakanoSignature L)}
  {M : Structure.{0, 0, 0, v} (nakanoSignature L)}
  [∀ n, CompleteSpace (S.Carrier n)] [∀ n, CompleteSpace (M.Carrier n)]
  (hS : Theory.Models (reconstructionTheory L K.enclosingInterval) S.toPrestructure)
  (hM : Theory.Models (reconstructionTheory L K.enclosingInterval) M.toPrestructure)

local notation "X" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hS)
local notation "Y" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hM)
local notation "PS" => (modelReconstructedModularStructure hS).toPrestructure
local notation "PM" => (modelReconstructedModularStructure hM).toPrestructure
local notation "Θ" => (fun x => ENNReal.ofReal (modelModular hS x))
local notation "Ψ" => (fun y => ENNReal.ofReal (modelModular hM y))
local notation "G[" a "]" => ClosedBanachSublattice.generated (Set.range (fun i => Subtype.val (a i)))

local instance arbitraryExtensionSourceLattice : RealBanachLattice X where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

local instance arbitraryExtensionTargetLattice : RealBanachLattice Y where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

/-- The Chapter 2 generated-sublattice isometry on the norm reconstructions
of the original complete models. -/
theorem modelReconstructed_exists_generatedSublatticeIsometry
    {m : ℕ} {ρ : Context (nakanoSignature L) m}
    (a : ∀ i, ClosedBall X (ρ i)) (b : ∀ i, ClosedBall Y (ρ i))
    (hbase : ∀ φ : Formula (nakanoSignature L) ρ, φ.IsQuantifierFree →
      φ.realize PM b = φ.realize PS a) :
    ∃ J : LatticeLinearIsometry (G[a]).Space (G[b]).Space,
      (∀ i : Fin m,
        (J ⟨(a i).1, ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩⟩).1 = (b i).1) ∧
      Function.Surjective J ∧
      ∀ x : (G[a]).Space, modelModular hS x.1 = modelModular hM (J x).1 := by
  have hterm {r : BallRadius} (t : Term (nakanoSignature L) ρ r) :=
    (modularLatticeStructure_quantifierFree_eq_iff_term_modular_eq Θ Ψ
      (modelModular_reconstructedBall_bound hS) (modelModular_reconstructedBall_bound hM)
      (modelModular_reconstructedBall_diff hS) (modelModular_reconstructedBall_diff hM)
      (modelReconstructedModular_unitBall hS) (modelReconstructedModular_unitBall hM)
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top) a b).mp hbase t
  obtain ⟨J, ⟨hJ, hsurj, hmod⟩, _⟩ :=
    modularLatticeStructure_existsUnique_generatedSublatticeIsometry Θ Ψ
      (modelModular_reconstructedBall_bound hS) (modelModular_reconstructedBall_bound hM)
      (modelModular_reconstructedBall_diff hS) (modelModular_reconstructedBall_diff hM)
      a b (modelReconstructedModular_unitBall hS) (modelReconstructedModular_unitBall hM)
      (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top) hterm
  refine ⟨J, hJ, hsurj, fun x => ?_⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (modelModular_nonneg hS _) (modelModular_nonneg hM _)).mp
    (hmod x)

/-- Dyadic scalings of a vector's modular determine the law on the common
compact set, on the original product of principal-band algebras. -/
theorem modelOrderProductCompactLaw_eq_of_dyadicModular_eq
    (hSC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K)) S.toPrestructure)
    (hMC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K)) M.toPrestructure)
    (CS : PrincipalBandCover X) (CM : PrincipalBandCover Y) (x : X) (y : Y)
    (hxy : ∀ j : ℕ, modelModular hS ((2 : ℝ) ^ j • x) = modelModular hM ((2 : ℝ) ^ j • y)) :
    modelOrderProductCompactLaw hS CS x = modelOrderProductCompactLaw hM CM y := by
  letI : CompactSpace K.values := isCompact_iff_compactSpace.mp K.compact
  apply measure_eq_of_dyadicMoments_eq
  intro j
  simp_rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← modelOrderProductCompactLaw_scaling hS CS hSC x (t := (2 : ℝ) ^ j) (by positivity),
    ← modelOrderProductCompactLaw_scaling hM CM hMC y (t := (2 : ℝ) ^ j) (by positivity), hxy j]

/-- Keep the new object fixed and replace the disjoint generators by shared
real combinations in the prescribed parameter balls. -/
private theorem modelReconstructed_quantifierFree_eq_over_real_combinations
    {m n : ℕ} {ρ : Context (nakanoSignature L) m} {Γ : Context (nakanoSignature L) n}
    {r : BallRadius} (x : ClosedBall X r) (y : ClosedBall Y r)
    (f : ∀ i, ClosedBall X (ρ i)) (g : ∀ i, ClosedBall Y (ρ i))
    (hbase : ∀ φ : Formula (nakanoSignature L) (Context.cons r ρ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PM φ
        (Fin.cons y g : (PM).Assignment (Context.cons r ρ)) =
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r ρ) PS φ
        (Fin.cons x f : (PS).Assignment (Context.cons r ρ)))
    (a : ∀ i, ClosedBall X (Γ i)) (b : ∀ i, ClosedBall Y (Γ i))
    (c : Fin n → Fin m → ℝ)
    (ha : ∀ i, (a i).1 = ∑ j, c i j • (f j).1)
    (hb : ∀ i, (b i).1 = ∑ j, c i j • (g j).1) :
    ∀ φ : Formula (nakanoSignature L) (Context.cons r Γ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (n + 1) (Context.cons r Γ) PM φ
        (Fin.cons y b : (PM).Assignment (Context.cons r Γ)) =
      @Formula.realize (nakanoSignature L) (n + 1) (Context.cons r Γ) PS φ
        (Fin.cons x a : (PS).Assignment (Context.cons r Γ)) := by
  exact modularLatticeStructure_quantifierFree_eq_over_real_combinations
    (ΘE := Θ) (ΘF := Ψ) (ρ := ρ) (Δ := Γ)
    (modelModular_reconstructedBall_bound hS) (modelModular_reconstructedBall_bound hM)
    (modelModular_reconstructedBall_diff hS) (modelModular_reconstructedBall_diff hM)
    (modelReconstructedModular_unitBall hS) (modelReconstructedModular_unitBall hM)
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    x y f g hbase a b c ha hb

section AtomlessTarget

variable (hSC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
  S.toPrestructure)
  (hT : Theory.Models (atomlessCompactRangeTheory L K) M.toPrestructure)

local notation "hR" => atomlessCompactModel_reconstruction hT
local notation "Z" => ClosedBallModel.CompletedSeparatedDirectedPoint (modelReduct hR)
local notation "PT" => (modelReconstructedModularStructure hR).toPrestructure

local instance arbitraryExtensionAtomlessLattice : RealBanachLattice Z where
  toCompleteSpace := inferInstance
  toIsOrderedAddMonoid := inferInstance
  toIsOrderedModule := inferInstance
  toHasSolidNorm := inferInstance

include hSC in
/-- One-vector extension on the original lattices' reconstructed balls over
an arbitrary finite base. Both moving bases remain in their original sorts. -/
theorem exists_atomlessCompactModel_extension_over_arbitrary_balls
    (CS : PrincipalBandCover X) (CT : PrincipalBandCover Z)
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ)
    {m : ℕ} {Γ : Context (nakanoSignature L) m} {r : BallRadius}
    (a : ∀ i, ClosedBall X (Γ i)) (b : ∀ i, ClosedBall Z (Γ i))
    (hbase : ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize PT b = φ.realize PS a) (x : ClosedBall X r) :
    ∃ y : ClosedBall Z r, ∀ φ : Formula (nakanoSignature L) (Context.cons r Γ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r Γ) PT φ
        (Fin.cons y b : (PT).Assignment (Context.cons r Γ)) =
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r Γ) PS φ
        (Fin.cons x a : (PS).Assignment (Context.cons r Γ)) := by
  classical
  letI : ConditionallyCompleteLattice X := modelConditionallyCompleteLattice hS
  have hTC : Theory.Models (compactContainmentTheory L (CompactContainmentPolynomials.choose K))
      M.toPrestructure := fun condition hc => hT condition (Or.inl (Or.inl (Or.inr hc)))
  have hfinite (n : ℕ) : (n : Cardinal.{v}) < κ :=
    (Cardinal.natCast_lt_aleph0 (n := n)).trans_le hκ
  have hone : 1 < κ := by simpa only [Nat.cast_one] using hfinite 1
  obtain ⟨J, hJ, _, hmod⟩ := modelReconstructed_exists_generatedSublatticeIsometry hS hR a b hbase
  let D := G[a]
  let I : LatticeLinearIsometry D.Space Z := (G[b]).inclusion.comp J
  have hmem (i : Fin m) : (a i).1 ∈ D :=
    ClosedBanachSublattice.subset_generated _ ⟨i, rfl⟩
  have hmap (i : Fin m) : I ⟨(a i).1, hmem i⟩ = (b i).1 := hJ i
  have hmodI (z : D.Space) : modelModular hS z.1 = modelModular hR (I z) := hmod z
  have hc (j : ℕ) :
      ∃ (source : (PS).Assignment Γ) (target : (PT).Assignment Γ) (y : ClosedBall Z r),
        (∀ i, ‖(source i).1 - (a i).1‖ ≤ 1 / (2 : ℝ) ^ j) ∧
        (∀ i, ‖(target i).1 - (b i).1‖ ≤ 1 / (2 : ℝ) ^ j) ∧
        ∀ φ : Formula (nakanoSignature L) (Context.cons r Γ), φ.IsQuantifierFree →
          @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r Γ) PT φ
            (Fin.cons y target : (PT).Assignment (Context.cons r Γ)) =
          @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r Γ) PS φ
            (Fin.cons x source : (PS).Assignment (Context.cons r Γ)) := by
    obtain ⟨n, u, c, source, target, hf, hg, hdf, hdg, ha, hb, hsource, htarget⟩ :=
      exists_paired_disjointApproximation (model_disjointSequences_normNull hS)
        D I a b hmem hmap (δ := 1 / (2 : ℝ) ^ j) (by positivity)
    have hradius (i : Fin n) : ∃ R : BallRadius, ‖(u i).1‖ ≤ ((R : ℕ) : ℝ) :=
      exists_ballRadius_ge _
    choose ρ hρ using hradius
    let f (i : Fin n) : ClosedBall X (ρ i) := ⟨(u i).1, hρ i⟩
    let g (i : Fin n) : ClosedBall Z (ρ i) := ⟨I (u i), (I.norm_map (u i)).le.trans (hρ i)⟩
    have hlaw (i : Fin n) :
        modelOrderProductCompactLaw hS CS (f i).1 = modelOrderProductCompactLaw hR CT (g i).1 := by
      apply modelOrderProductCompactLaw_eq_of_dyadicModular_eq hS hR hSC hTC CS CT
      intro k
      simpa only [f, g, Submodule.coe_smul, I.map_smul] using hmodI ((2 : ℝ) ^ k • u i)
    obtain ⟨y, hy⟩ := exists_atomlessCompactModel_extension_over_disjoint_balls hS hSC hT CS CT
      hsat hone (hfinite n) (ρ := ρ) f g hf hg hdf hdg hlaw x
    refine ⟨source, target, y, hsource, htarget, ?_⟩
    exact modelReconstructed_quantifierFree_eq_over_real_combinations hS hR x y f g hy
      source target c ha hb
  choose source target y hsource htarget hcopy using hc
  exact exists_fixedTuple_quantifierFree_of_movingBase_tendsto (M := PS) (N := PT)
    (Γ := Γ) (l := atTop) (hsat.of_isomorphism (modelReconstructedModularIsomorphism hR))
    (hfinite m) r a x b source (tendsto_ballTuple_of_dyadicError a source hsource)
    target (tendsto_ballTuple_of_dyadicError b target htarget) y hcopy

include hS hSC hT in
/-- Chapter 4's extension over arbitrary finite tuples, formulated on the
original model sorts. The witness uses exactly the specified object ball. -/
theorem exists_atomlessCompactModel_extension_over_arbitrary_parameters
    {κ : Cardinal.{v}} (hsat : IsSaturated M.toPrestructure κ) (hκ : Cardinal.aleph0 ≤ κ)
    {m : ℕ} {Γ : Context (nakanoSignature L) m} {r : BallRadius}
    (a : S.toPrestructure.Assignment Γ) (b : M.toPrestructure.Assignment Γ)
    (hbase : ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize M.toPrestructure b = φ.realize S.toPrestructure a) (x : S.Carrier r) :
    ∃ y : M.Carrier r, ∀ φ : Formula (nakanoSignature L) (Context.cons r Γ), φ.IsQuantifierFree →
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r Γ) M.toPrestructure φ
        (Fin.cons y b : M.toPrestructure.Assignment (Context.cons r Γ)) =
      @Formula.realize (nakanoSignature L) (m + 1) (Context.cons r Γ) S.toPrestructure φ
        (Fin.cons x a : S.toPrestructure.Assignment (Context.cons r Γ)) := by
  let f := modelReconstructedModularIsomorphism hS
  let g := modelReconstructedModularIsomorphism hR
  have hball : ∀ φ : Formula (nakanoSignature L) Γ, φ.IsQuantifierFree →
      φ.realize PT (g.toEmbedding.mapAssignment b) = φ.realize PS (f.toEmbedding.mapAssignment a) := by
    intro φ hφ
    rw [← Formula.realize_isomorphism g, ← Formula.realize_isomorphism f]
    exact hbase φ hφ
  obtain ⟨y, hy⟩ := exists_atomlessCompactModel_extension_over_arbitrary_balls hS hSC hT
    (maximalPrincipalBandCover X) (maximalPrincipalBandCover Z)
    hsat hκ (f.toEmbedding.mapAssignment a) (g.toEmbedding.mapAssignment b) hball (f r x)
  obtain ⟨y₀, rfl⟩ := (g.bijective r).surjective y
  refine ⟨y₀, fun φ hφ => ?_⟩
  rw [Formula.realize_isomorphism g, Formula.realize_isomorphism f,
    Embedding.mapAssignment_cons, Embedding.mapAssignment_cons]
  exact hy φ hφ

end AtomlessTarget
end Models

end
end NakanoLattices
